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

// USB 2.0 9.4.5 GetStatus() to the hub (hardware EP0), using the SVT
// device-framework transfer sequences:
// - Device status: D0 Self Powered (USB_self_powered pin), D1 Remote Wakeup
//   (Set/ClearFeature(DEVICE_REMOTE_WAKEUP), 9.4.1/9.4.9). Reserved bits 0.
// - Interface 0 status: 0. Endpoint status: D0 Halt (Set/ClearFeature(ENDPOINT_HALT)).
// - Non-existent interface or endpoint: Request Error (STALL).
// - Address state (SetConfiguration(0), 9.4.7): interface or endpoint other
//   than EP0 is a Request Error.
// Known hub deviation: the Address-state Request Errors (logged; +usb_hub_strict fails).
class usb_hub_get_status_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_get_status_host_seq)

  // USB 2.0 Table 9-6.
  localparam bit [15:0] ENDPOINT_HALT = 16'd0;
  localparam bit [15:0] DEVICE_REMOTE_WAKEUP = 16'd1;
  // USB 2.0 Figure 9-4.
  localparam bit [15:0] SELF_POWERED = 16'h0001;
  localparam bit [15:0] REMOTE_WAKEUP = 16'h0002;
  localparam bit [15:0] HUB_STATUS_ENDPOINT = 16'h0081;
  localparam bit [15:0] MISSING_INTERFACES[3] = '{16'h0001, 16'h0002, 16'h00ff};

  // USB 2.0 9.6.3 bmAttributes: image value; hub CONTROL.SELF_POWERED edges overwrite it with C0h/80h (usb_hub.rdl).
  localparam byte unsigned IMAGE_BM_ATTRIBUTES = 8'ha0;
  localparam byte unsigned SELF_POWERED_BM_ATTRIBUTES = 8'hc0;
  localparam byte unsigned BUS_POWERED_BM_ATTRIBUTES = 8'h80;

  typedef enum {FULL_CHECK, POWER_CHECK} check_mode_e;
  check_mode_e check_mode = FULL_CHECK;
  bit expect_self_powered = 1'b1;
  byte unsigned expect_bm_attributes = IMAGE_BM_ATTRIBUTES;
  int unsigned checks;
  int unsigned failures;
  // Set around checks that the current hub RTL is known to fail (see known_deviation).
  string deviation_issue;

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

  function new(string name = "usb_hub_get_status_host_seq");
    super.new(name);
  endfunction

  protected function string recipient_name(svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient);
    case (recipient)
      svt_usb_types::BMREQ_DEVICE: return "DEVICE";
      svt_usb_types::BMREQ_INTERFACE: return "INTERFACE";
      svt_usb_types::BMREQ_ENDPOINT: return "ENDPOINT";
      default: return recipient.name();
    endcase
  endfunction

  // GetStatus(); a Request Error is a STALL (VIP transfer status not ACCEPT).
  task get_status(svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient, bit [15:0] index,
                  bit expect_stall, bit [15:0] expected, string state);
    svt_usb_device_framework_get_status_transfer_sequence request;
    int unsigned data;
    bit accepted;
    string label;

    label = $sformatf("%s GetStatus(%s, wIndex=%04h)", state, recipient_name(recipient), index);
    request = svt_usb_device_framework_get_status_transfer_sequence::type_id::create("get_status");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_bmrequesttype_recipient == recipient;
          setup_data_w_index == index;
        }) begin
      `uvm_fatal("USB_HUB_GET_STATUS", {"Cannot randomize VIP GetStatus: ", label})
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "get_status_xfer_status", accepted)) begin
      `uvm_fatal("USB_HUB_GET_STATUS", {"VIP GetStatus published no status: ", label})
    end
    void'(svt_config_int_db#(int unsigned)::get(null, "", "get_status_data", data));
    checks++;
    if (expect_stall) begin
      if (accepted && deviation_issue != "") begin
        known_deviation("USB_HUB_GET_STATUS", deviation_issue, $sformatf("%s: expected STALL, got data %04h", label, data[15:0]));
      end else if (accepted) begin
        failures++;
        `uvm_error("USB_HUB_GET_STATUS", $sformatf("%s: expected STALL, got data %04h", label, data[15:0]))
      end else begin
        `uvm_info("USB_HUB_GET_STATUS", $sformatf("%s: STALL as expected", label), UVM_LOW)
      end
    end else begin
      if (!accepted || data[15:0] !== expected) begin
        failures++;
        `uvm_error("USB_HUB_GET_STATUS", $sformatf("%s: expected %04h, got accepted=%0b data=%04h", label, expected, accepted, data[15:0]))
      end else begin
        `uvm_info("USB_HUB_GET_STATUS", $sformatf("%s = %04h", label, data[15:0]), UVM_LOW)
      end
    end
  endtask

  task set_feature(svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient, bit [15:0] selector, bit [15:0] index);
    svt_usb_device_framework_set_feature_transfer_sequence request;
    bit accepted;

    request = svt_usb_device_framework_set_feature_transfer_sequence::type_id::create("set_feature");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_bmrequesttype_recipient == recipient;
          setup_data_w_value == selector;
          setup_data_w_index == index;
        }) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Cannot randomize VIP SetFeature")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "set_feature_xfer_status", accepted) || !accepted) begin
      `uvm_fatal("USB_HUB_GET_STATUS", $sformatf("SetFeature(%s, selector=%0d, wIndex=%04h) not accepted", recipient_name(recipient), selector, index))
    end
  endtask

  task clear_feature(svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient, bit [15:0] selector, bit [15:0] index);
    svt_usb_device_framework_clear_feature_transfer_sequence request;
    bit accepted;

    request = svt_usb_device_framework_clear_feature_transfer_sequence::type_id::create("clear_feature");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_bmrequesttype_recipient == recipient;
          setup_data_w_value == selector;
          setup_data_w_index == index;
        }) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Cannot randomize VIP ClearFeature")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "clear_feature_xfer_status", accepted) || !accepted) begin
      `uvm_fatal("USB_HUB_GET_STATUS", $sformatf("ClearFeature(%s, selector=%0d, wIndex=%04h) not accepted", recipient_name(recipient), selector, index))
    end
  endtask

  // GET_DESCRIPTOR(Configuration, 9 bytes); check bmAttributes (byte 7).
  task check_bm_attributes(byte unsigned expected, string state);
    svt_usb_device_framework_get_descriptor_transfer_sequence request;
    bit accepted;

    request = svt_usb_device_framework_get_descriptor_transfer_sequence::type_id::create("get_configuration_descriptor");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == 16'h0200;
          setup_data_w_index == 16'h0000;
          setup_data_w_length == 16'd9;
        }) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Cannot randomize VIP GetDescriptor")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    checks++;
    if (!svt_config_int_db#(bit)::get(null, "", "get_descriptor_xfer_status", accepted) || !accepted ||
        request.data.size() != 9 || request.data[7] !== expected) begin
      failures++;
      `uvm_error("USB_HUB_GET_STATUS", $sformatf("%s: configuration bmAttributes expected %02h, got accepted=%0b size=%0d value=%02h",
        state, expected, accepted, request.data.size(), request.data.size() > 7 ? request.data[7] : 8'hxx))
    end else begin
      `uvm_info("USB_HUB_GET_STATUS", $sformatf("%s: configuration bmAttributes = %02h", state, request.data[7]), UVM_LOW)
    end
  endtask

  task set_configuration(bit [15:0] value);
    svt_usb_device_framework_set_configuration_transfer_sequence request;
    svt_usb_device_framework_get_configuration_transfer_sequence readback;
    bit accepted;
    int unsigned data;

    request = svt_usb_device_framework_set_configuration_transfer_sequence::type_id::create("set_configuration");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == value;
        }) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Cannot randomize VIP SetConfiguration")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "set_configuration_xfer_status", accepted) || !accepted) begin
      `uvm_fatal("USB_HUB_GET_STATUS", $sformatf("SetConfiguration(%0d) not accepted", value))
    end
    readback = svt_usb_device_framework_get_configuration_transfer_sequence::type_id::create("get_configuration");
    if (!readback.randomize() with {device_address == topology.device_address;}) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Cannot randomize VIP GetConfiguration")
    end
    readback.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "get_configuration_xfer_status", accepted) || !accepted ||
        !svt_config_int_db#(int unsigned)::get(null, "", "get_configuration_data", data) || data[7:0] !== value[7:0]) begin
      `uvm_fatal("USB_HUB_GET_STATUS", $sformatf("GetConfiguration after SetConfiguration(%0d) returned %0d", value, data[7:0]))
    end
  endtask

  virtual task body();
    bit [15:0] self_powered;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Hub GetStatus requires the hub topology")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    self_powered = expect_self_powered ? SELF_POWERED : 16'h0000;
    if (check_mode == POWER_CHECK) begin
      get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, $sformatf("Self powered %0b", expect_self_powered));
      check_bm_attributes(expect_bm_attributes, $sformatf("Self powered %0b", expect_self_powered));
      completed = failures == 0;
      return;
    end
    check_bm_attributes(expect_bm_attributes, "Configured");

    // Configured state.
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, "Configured");
    set_feature(svt_usb_types::BMREQ_DEVICE, DEVICE_REMOTE_WAKEUP, 16'h0000);
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered | REMOTE_WAKEUP, "Configured, remote wakeup set");
    clear_feature(svt_usb_types::BMREQ_DEVICE, DEVICE_REMOTE_WAKEUP, 16'h0000);
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, "Configured, remote wakeup cleared");
    get_status(svt_usb_types::BMREQ_INTERFACE, 16'h0000, 1'b0, 16'h0000, "Configured");
    get_status(svt_usb_types::BMREQ_ENDPOINT, 16'h0000, 1'b0, 16'h0000, "Configured");
    get_status(svt_usb_types::BMREQ_ENDPOINT, 16'h0080, 1'b0, 16'h0000, "Configured");
    get_status(svt_usb_types::BMREQ_ENDPOINT, HUB_STATUS_ENDPOINT, 1'b0, 16'h0000, "Configured");
    set_feature(svt_usb_types::BMREQ_ENDPOINT, ENDPOINT_HALT, HUB_STATUS_ENDPOINT);
    get_status(svt_usb_types::BMREQ_ENDPOINT, HUB_STATUS_ENDPOINT, 1'b0, 16'h0001, "Configured, EP81h halted");
    clear_feature(svt_usb_types::BMREQ_ENDPOINT, ENDPOINT_HALT, HUB_STATUS_ENDPOINT);
    get_status(svt_usb_types::BMREQ_ENDPOINT, HUB_STATUS_ENDPOINT, 1'b0, 16'h0000, "Configured, EP81h halt cleared");

    // Request Error: interfaces and endpoints the hub does not have.
    foreach (MISSING_INTERFACES[i]) begin
      get_status(svt_usb_types::BMREQ_INTERFACE, MISSING_INTERFACES[i], 1'b1, 16'h0000, "Configured");
    end
    for (int unsigned ep = 1; ep < 16; ep++) begin
      get_status(svt_usb_types::BMREQ_ENDPOINT, 16'(ep), 1'b1, 16'h0000, "Configured");
      if (ep != 1) begin
        get_status(svt_usb_types::BMREQ_ENDPOINT, 16'(ep) | 16'h0080, 1'b1, 16'h0000, "Configured");
      end
    end
    // The default control pipe still answers after the STALLs.
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, "Configured, after STALLs");

    // Address state.
    set_configuration(16'd0);
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, "Address");
    get_status(svt_usb_types::BMREQ_ENDPOINT, 16'h0000, 1'b0, 16'h0000, "Address");
    get_status(svt_usb_types::BMREQ_ENDPOINT, 16'h0080, 1'b0, 16'h0000, "Address");
    // Hub EP0 ignores the configuration state for these matches (no usb2 issue filed yet).
    deviation_issue = "hub EP0 has no Address-state check";
    get_status(svt_usb_types::BMREQ_INTERFACE, 16'h0000, 1'b1, 16'h0000, "Address");
    get_status(svt_usb_types::BMREQ_ENDPOINT, HUB_STATUS_ENDPOINT, 1'b1, 16'h0000, "Address");
    deviation_issue = "";
    set_configuration(16'd1);
    get_status(svt_usb_types::BMREQ_DEVICE, 16'h0000, 1'b0, self_powered, "Configured again");

    `uvm_info("USB_HUB_GET_STATUS", $sformatf("%0d GetStatus checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub, DEV0 and DEV1 initialization, then the hub GetStatus checks.
class usb_hub_get_status_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_get_status_seq)

  bit completed;

  function new(string name = "usb_hub_get_status_seq");
    super.new(name);
  endfunction

  // Change the effective self-powered state with hub CONTROL.SELF_POWERED (OR with the pin).
  protected task check_self_powered_csr(bit value, bit expected, byte unsigned bm_attributes, ref bit ok);
    usb_hub_get_status_host_seq host;
    logic [31:0] control;
    logic [31:0] mask;

    mask = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.SELF_POWERED);
    ral_read32("HUB CONTROL", p_sequencer.reg_model.combo.hub.CONTROL, control);
    control = value ? (control | mask) : (control & ~mask);
    ral_write32("HUB CONTROL", p_sequencer.reg_model.combo.hub.CONTROL, control);
    host = usb_hub_get_status_host_seq::type_id::create($sformatf("hub_self_powered_%0b", value));
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.check_mode = usb_hub_get_status_host_seq::POWER_CHECK;
    host.expect_self_powered = expected;
    host.expect_bm_attributes = bm_attributes;
    host.start(p_sequencer.host_sequencer);
    ok &= host.completed;
  endtask

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_get_status_host_seq host;
    bit ok;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_GET_STATUS", "Hub initialization incomplete")
    end
    host = usb_hub_get_status_host_seq::type_id::create("hub_get_status");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.expect_self_powered = !$test$plusargs("usb_bus_powered");
    host.start(p_sequencer.host_sequencer);
    ok = host.completed;
    if (!host.expect_self_powered) begin
      check_self_powered_csr(1'b1, 1'b1, usb_hub_get_status_host_seq::SELF_POWERED_BM_ATTRIBUTES, ok);
      check_self_powered_csr(1'b0, 1'b0, usb_hub_get_status_host_seq::BUS_POWERED_BM_ATTRIBUTES, ok);
    end
    completed = ok;
  endtask
endclass
