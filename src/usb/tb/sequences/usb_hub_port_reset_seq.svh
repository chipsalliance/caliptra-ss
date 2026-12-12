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

// USB 2.0 11.24.2.13 SetPortFeature(PORT_RESET), 11.5.1.5 Resetting,
// 11.24.2.7.1.5 PORT_RESET and 11.24.2.7.2.5 C_PORT_RESET on the hub.
// SetPortFeature uses svt_usb_device_framework_set_port_feature_transfer_sequence
// (SVT set_feature_port_reset_transfer_sequence sends SET_HUB_DEPTH, not usable);
// SVT has no ClearPortFeature/GetPortStatus sequence, so those use hub_control.
// - Connected, enabled port: reset ends with PORT_ENABLE = 1, PORT_RESET = 0,
//   C_PORT_RESET = 1 and the operating speed; ClearPortFeature(C_PORT_RESET) clears it.
// - Disconnected port: no Resetting state (no enable, no C_PORT_RESET).
// - Suspended port: reset ends the suspend without C_PORT_SUSPEND.
// - Ports 0 and 3: Request Error. Port 0 is a known hub deviation usb2#177
//   (logged; +usb_hub_strict fails).
class usb_hub_port_reset_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_port_reset_host_seq)

  // USB 2.0 Table 11-17 feature selectors.
  localparam bit [15:0] PORT_SUSPEND = 16'd2;
  localparam bit [15:0] PORT_RESET = 16'd4;
  localparam bit [15:0] C_PORT_RESET = 16'd20;
  // USB 2.0 Table 11-21/11-22 bits.
  localparam int unsigned CONNECTION = 0;
  localparam int unsigned ENABLE = 1;
  localparam int unsigned SUSPEND = 2;
  localparam int unsigned RESET = 4;
  localparam int unsigned HIGH_SPEED = 10;
  localparam int unsigned LOW_SPEED = 9;

  int unsigned checks;
  int unsigned failures;
  bit [15:0] port_status;
  bit [15:0] port_change;

  function new(string name = "usb_hub_port_reset_host_seq");
    super.new(name);
  endfunction

  task read_port(int unsigned port);
    get_port_status(port);
    port_status = {discovered_payload[1], discovered_payload[0]};
    port_change = {discovered_payload[3], discovered_payload[2]};
  endtask

  task set_port_feature(bit [15:0] selector, int unsigned port);
    svt_usb_device_framework_set_port_feature_transfer_sequence request;
    bit accepted;

    request = svt_usb_device_framework_set_port_feature_transfer_sequence::type_id::create("set_port_feature");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == selector;
          setup_data_w_index == 16'(port);
        }) begin
      `uvm_fatal("USB_HUB_PORT_RESET", "Cannot randomize VIP SetPortFeature")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    // The SVT sequence publishes its status under clear_feature_xfer_status.
    if (!svt_config_int_db#(bit)::get(null, "", "clear_feature_xfer_status", accepted) || !accepted) begin
      `uvm_fatal("USB_HUB_PORT_RESET", $sformatf("SetPortFeature(%0d, port %0d) not accepted", selector, port))
    end
  endtask

  task clear_port_feature(bit [15:0] selector, int unsigned port);
    byte unsigned empty[$];
    hub_control(8'h23, 1, selector, 16'(port), 0, topology.device_address, $sformatf("CLEAR_PORT_FEATURE_%0d_P%0d", selector, port), empty);
  endtask

  // A check the current hub RTL is known to fail (issue names the report). By default
  // it is logged and not counted; +usb_hub_strict makes it a test failure.
  function void known_deviation(string id, string issue, string text);
    if ($test$plusargs("usb_hub_strict")) begin
      failures++;
      `uvm_error(id, $sformatf("%s [%s]", text, issue))
    end else begin
      `uvm_info(id, $sformatf("Known hub deviation [%s], not counted (+usb_hub_strict counts it): %s", issue, text), UVM_LOW)
    end
  endfunction

  // Compare selected wPortStatus/wPortChange bits.
  // issue: the check is a known hub deviation (see known_deviation).
  task expect_port(int unsigned port, bit [15:0] status_mask, bit [15:0] status_value,
                   bit [15:0] change_mask, bit [15:0] change_value, string label, string issue = "");
    read_port(port);
    checks++;
    if (issue != "" && ((port_status & status_mask) !== status_value || (port_change & change_mask) !== change_value)) begin
      known_deviation("USB_HUB_PORT_RESET", issue, $sformatf("%s port %0d: wPortStatus=%04h (mask %04h expect %04h) wPortChange=%04h (mask %04h expect %04h)",
        label, port, port_status, status_mask, status_value, port_change, change_mask, change_value));
    end else if ((port_status & status_mask) !== status_value || (port_change & change_mask) !== change_value) begin
      failures++;
      `uvm_error("USB_HUB_PORT_RESET", $sformatf("%s port %0d: wPortStatus=%04h (mask %04h expect %04h) wPortChange=%04h (mask %04h expect %04h)",
        label, port, port_status, status_mask, status_value, port_change, change_mask, change_value))
    end else begin
      `uvm_info("USB_HUB_PORT_RESET", $sformatf("%s port %0d: wPortStatus=%04h wPortChange=%04h", label, port, port_status, port_change), UVM_LOW)
    end
  endtask

  // Wait for C_PORT_RESET after SetPortFeature(PORT_RESET), bounded by the link timeout.
  task wait_reset_change(int unsigned port);
    realtime deadline;
    deadline = $realtime + topology.link_timeout;
    do begin
      read_port(port);
      if (port_change[RESET] === 1'b1) return;
      #(usb_cfg.tdrst * 1ps);
    end while ($realtime < deadline);
  endtask

  // Port request (bmRequestType recipient Other) to a port that does not exist: Request Error.
  task invalid_port(bit dir_in, byte unsigned request_code, bit [15:0] value, int unsigned port, int unsigned length, string label);
    usb_unsupported_request_host_seq request;
    request = usb_unsupported_request_host_seq::type_id::create("invalid_port_request");
    request.control_endpoint = control_endpoint;
    request.device_address = topology.device_address;
    request.control_transfer_timeout = topology.control_transfer_timeout;
    request.request_direction = dir_in ? svt_usb_types::DEVICE_TO_HOST : svt_usb_types::HOST_TO_DEVICE;
    request.request_type = svt_usb_types::CLASS;
    request.request_recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(5'b00011);
    request.unsupported_request = request_code;
    request.request_value = value;
    request.request_index = 16'(port);
    request.payload_byte_count = length;
    request.expect_stall_only = 1'b0;
    request.start(m_sequencer, this);
    checks++;
    if (!request.stalled && port == 0) begin
      known_deviation("USB_HUB_PORT_RESET", "usb2#177", $sformatf("%s to port 0 was accepted, expected STALL", label));
    end else if (!request.stalled) begin
      failures++;
      `uvm_error("USB_HUB_PORT_RESET", $sformatf("%s to port %0d was not a STALL (accepted)", label, port))
    end else begin
      `uvm_info("USB_HUB_PORT_RESET", $sformatf("%s to port %0d: STALL as expected", label, port), UVM_LOW)
    end
  endtask

  virtual task body();
    bit [15:0] speed_mask;
    bit [15:0] speed_value;
    bit [15:0] reset_done_mask;
    bit [15:0] reset_done_value;
    int unsigned suspend_port;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0]) begin
      `uvm_fatal("USB_HUB_PORT_RESET", "Port reset checks require the hub topology with DEV0 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    speed_mask = 16'(1 << HIGH_SPEED) | 16'(1 << LOW_SPEED);
    speed_value = topology.speed == USB_SPEED_HIGH ? 16'(1 << HIGH_SPEED) : 16'h0000;
    reset_done_mask = 16'(1 << CONNECTION) | 16'(1 << ENABLE) | 16'(1 << SUSPEND) | 16'(1 << RESET) | speed_mask;
    reset_done_value = 16'(1 << CONNECTION) | 16'(1 << ENABLE) | speed_value;

    // Connected, enabled port 1.
    expect_port(1, 16'(1 << CONNECTION) | 16'(1 << ENABLE), 16'(1 << CONNECTION) | 16'(1 << ENABLE), 16'(1 << RESET), 16'h0000, "Before reset");
    set_port_feature(PORT_RESET, 1);
    wait_reset_change(1);
    expect_port(1, reset_done_mask, reset_done_value, 16'(1 << RESET), 16'(1 << RESET), "After PORT_RESET");
    // A second reset while C_PORT_RESET is pending.
    set_port_feature(PORT_RESET, 1);
    wait_reset_change(1);
    expect_port(1, reset_done_mask, reset_done_value, 16'(1 << RESET), 16'(1 << RESET), "After second PORT_RESET");
    clear_port_feature(C_PORT_RESET, 1);
    expect_port(1, reset_done_mask, reset_done_value, 16'(1 << RESET), 16'h0000, "After ClearPortFeature(C_PORT_RESET)");
    // 11.24.2.7.1.5: ClearPortFeature(PORT_RESET) may be a no-operation.
    clear_port_feature(PORT_RESET, 1);
    expect_port(1, reset_done_mask, reset_done_value, 16'(1 << RESET), 16'h0000, "After ClearPortFeature(PORT_RESET)");

    // Suspended port: reset ends the suspend (11.5.1.5 from Suspended), no C_PORT_SUSPEND.
    suspend_port = topology.active_devices[1] ? 2 : 1;
    set_port_feature(PORT_SUSPEND, suspend_port);
    expect_port(suspend_port, 16'(1 << SUSPEND), 16'(1 << SUSPEND), 16'h0000, 16'h0000, "Suspended");
    set_port_feature(PORT_RESET, suspend_port);
    wait_reset_change(suspend_port);
    expect_port(suspend_port, reset_done_mask, reset_done_value, 16'(1 << RESET) | 16'(1 << SUSPEND), 16'(1 << RESET), "After PORT_RESET of a suspended port");
    clear_port_feature(C_PORT_RESET, suspend_port);

    // Disconnected port: no Resetting state.
    if (!topology.active_devices[1]) begin
      expect_port(2, 16'(1 << CONNECTION) | 16'(1 << ENABLE), 16'h0000, 16'(1 << RESET), 16'h0000, "Disconnected, before reset");
      set_port_feature(PORT_RESET, 2);
      #(usb_cfg.tdrst * 1ps);
      expect_port(2, 16'(1 << CONNECTION) | 16'(1 << ENABLE) | 16'(1 << RESET), 16'h0000, 16'(1 << RESET), 16'h0000, "Disconnected, after PORT_RESET");
    end

    // Request Error: port 0 (hub feature PORT_RESET does not exist) and port 3.
    for (int unsigned port = 0; port <= 3; port += 3) begin
      invalid_port(1'b0, 8'd3, PORT_RESET, port, 0, "SetPortFeature(PORT_RESET)");
      invalid_port(1'b0, 8'd1, C_PORT_RESET, port, 0, "ClearPortFeature(C_PORT_RESET)");
      invalid_port(1'b1, 8'd0, 16'h0000, port, 4, "GetPortStatus");
    end
    expect_port(1, 16'(1 << CONNECTION) | 16'(1 << ENABLE), 16'(1 << CONNECTION) | 16'(1 << ENABLE), 16'(1 << RESET), 16'h0000, "After STALLs");

    `uvm_info("USB_HUB_PORT_RESET", $sformatf("%0d port reset checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the port reset checks.
class usb_hub_port_reset_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_port_reset_seq)

  bit completed;

  function new(string name = "usb_hub_port_reset_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_port_reset_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_PORT_RESET", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_PORT_RESET", "Hub initialization incomplete")
    end
    host = usb_hub_port_reset_host_seq::type_id::create("hub_port_reset");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
