// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// USB 2.0 11.24.2.13/11.5.3 PORT_INDICATOR on the configured hub (no port
// indicators: wHubCharacteristics D7 = 0). Accepted SetPortFeature uses the SVT
// set_port_feature transfer sequence; requests that may STALL use SVT transfers.
// - SetPortFeature(PORT_INDICATOR) with selector 4-FFh: Request Error (11.24.2.13).
// - ClearPortFeature(PORT_INDICATOR) ignores the selector (Dec 2000 errata,
//   11.24.2.2): accepted for any selector; wPortStatus bit 12 = 0 after it.
// - SetPortFeature(PORT_INDICATOR) selector 0 (automatic): accepted, bit 12 = 0.
// - Selectors 1-3 (manual) on a hub without indicators are not defined: logged.
// - Port state is unchanged by indicator requests.
class usb_hub_port_indicator_host_seq extends usb_hub_port_reset_host_seq;
  `uvm_object_utils(usb_hub_port_indicator_host_seq)

  localparam bit [15:0] PORT_INDICATOR = 16'd22;
  localparam int unsigned INDICATOR = 12;
  localparam byte unsigned INVALID_SELECTORS[3] = '{8'h04, 8'h80, 8'hff};
  localparam byte unsigned CLEAR_SELECTORS[4] = '{8'h00, 8'h01, 8'h03, 8'hff};

  function new(string name = "usb_hub_port_indicator_host_seq");
    super.new(name);
  endfunction

  // Port request (recipient Other); stalled = 1 on a Request Error. An outcome other
  // than ACCEPT or STALL is a failure, so !stalled means the request completed.
  task port_request(bit [7:0] request_code, bit [15:0] value, bit [15:0] index, output bit stalled);
    usb_unsupported_request_host_seq request;
    request = usb_unsupported_request_host_seq::type_id::create("port_request");
    request.control_endpoint = control_endpoint;
    request.device_address = topology.device_address;
    request.control_transfer_timeout = topology.control_transfer_timeout;
    request.request_direction = svt_usb_types::HOST_TO_DEVICE;
    request.request_type = svt_usb_types::CLASS;
    request.request_recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(5'b00011);
    request.unsupported_request = request_code;
    request.request_value = value;
    request.request_index = index;
    request.payload_byte_count = 0;
    request.expect_stall_only = 1'b0;
    request.start(m_sequencer, this);
    stalled = request.stalled;
    if (!stalled && !request.accepted) begin
      failures++;
      `uvm_error("USB_HUB_PORT_INDICATOR", $sformatf("Port request %02h (wValue %04h wIndex %04h) neither completed nor STALLed",
        request_code, value, index))
    end
  endtask

  // SVT SetPortFeature(PORT_INDICATOR) with the selector in wIndex[15:8]; returns 1 when accepted.
  task set_indicator(byte unsigned selector, int unsigned port, output bit accepted);
    svt_usb_device_framework_set_port_feature_transfer_sequence request;
    request = svt_usb_device_framework_set_port_feature_transfer_sequence::type_id::create("set_port_indicator");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == PORT_INDICATOR;
          setup_data_w_index == {selector, 8'(port)};
        }) begin
      `uvm_fatal("USB_HUB_PORT_INDICATOR", "Cannot randomize VIP SetPortFeature(PORT_INDICATOR)")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    // The SVT sequence publishes its status under clear_feature_xfer_status.
    if (!svt_config_int_db#(bit)::get(null, "", "clear_feature_xfer_status", accepted)) begin
      accepted = 1'b0;
    end
  endtask

  task check(bit pass, string label);
    checks++;
    if (!pass) begin
      failures++;
      `uvm_error("USB_HUB_PORT_INDICATOR", label)
    end else begin
      `uvm_info("USB_HUB_PORT_INDICATOR", label, UVM_LOW)
    end
  endtask

  virtual task body();
    bit [15:0] enabled_status;
    bit accepted;
    bit stalled;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0]) begin
      `uvm_fatal("USB_HUB_PORT_INDICATOR", "Port indicator checks require the hub topology with DEV0 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    enabled_status = 16'(1 << CONNECTION) | 16'(1 << ENABLE) | 16'h0100 |
                     (topology.speed == USB_SPEED_HIGH ? 16'(1 << HIGH_SPEED) : 16'h0000);

    expect_port(1, 16'hffff, enabled_status, 16'hffff, 16'h0000, "Before indicator requests");

    set_indicator(8'h00, 1, accepted);
    check(accepted, $sformatf("SetPortFeature(PORT_INDICATOR, automatic) port 1 %s", accepted ? "accepted" : "STALLed (expected accepted)"));
    expect_port(1, 16'hffff, enabled_status, 16'hffff, 16'h0000, "After SetPortFeature(PORT_INDICATOR, automatic)");

    foreach (INVALID_SELECTORS[i]) begin
      port_request(8'd3, PORT_INDICATOR, {INVALID_SELECTORS[i], 8'h01}, stalled);
      check(stalled, $sformatf("SetPortFeature(PORT_INDICATOR, selector %02hh) port 1 %s", INVALID_SELECTORS[i], stalled ? "STALL as expected" : "accepted (expected STALL)"));
    end
    port_request(8'd3, PORT_INDICATOR, 16'h0402, stalled);
    check(stalled, $sformatf("SetPortFeature(PORT_INDICATOR, selector 04h) port 2 %s", stalled ? "STALL as expected" : "accepted (expected STALL)"));

    for (byte unsigned selector = 1; selector <= 3; selector++) begin
      port_request(8'd3, PORT_INDICATOR, {selector, 8'h01}, stalled);
      read_port(1);
      `uvm_info("USB_HUB_PORT_INDICATOR", $sformatf("Observation: SetPortFeature(PORT_INDICATOR, manual %0d) port 1 %s; wPortStatus=%04h (bit 12 = %0b)",
        selector, stalled ? "STALL" : "accepted", port_status, port_status[INDICATOR]), UVM_LOW)
    end

    foreach (CLEAR_SELECTORS[i]) begin
      port_request(8'd1, PORT_INDICATOR, {CLEAR_SELECTORS[i], 8'h01}, stalled);
      check(!stalled, $sformatf("ClearPortFeature(PORT_INDICATOR, selector %02hh) port 1 %s", CLEAR_SELECTORS[i], stalled ? "STALLed (selector must be ignored)" : "accepted"));
      expect_port(1, 16'hffff, enabled_status, 16'hffff, 16'h0000, $sformatf("After ClearPortFeature(PORT_INDICATOR, selector %02hh)", CLEAR_SELECTORS[i]));
    end
    expect_port(2, 16'hffff & ~(topology.active_devices[1] ? 16'h0000 : 16'(1 << HIGH_SPEED)),
                topology.active_devices[1] ? enabled_status : 16'h0100, 16'hffff, 16'h0000, "Port 2 after indicator requests");

    `uvm_info("USB_HUB_PORT_INDICATOR", $sformatf("%0d port indicator checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the port indicator checks.
class usb_hub_port_indicator_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_port_indicator_seq)

  bit completed;

  function new(string name = "usb_hub_port_indicator_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_port_indicator_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_PORT_INDICATOR", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_PORT_INDICATOR", "Hub initialization incomplete")
    end
    host = usb_hub_port_indicator_host_seq::type_id::create("hub_port_indicator");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
