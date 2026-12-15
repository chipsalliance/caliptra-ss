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

// LPM STALL responses, HIRD 0..15 sweep. The Hub, DEV0 and DEV1 do not support
// L1 (usb2 uArch Architecture Overview, chipsalliance/usb2#167), and firmware
// keeps LPM_SUP = 0 (Programmer's Guide section 1). LPM ECN 2.2: "A device must
// transmit a STALL handshake if it does not support the requested link state".
//
// Hub bypass, target DEV0 (LPM token): STALL when DEVCMDSTAT.LPM_SUP = 0, and
//   for every reserved bLinkState (0, 2..15).
// Hub enabled:
//   HUB   (LPM token to the hub address): STALL when hub CONTROL.LPM_SUP = 0,
//         and for every reserved bLinkState.
//   PORT1 (DEV0) and PORT2 (DEV1): SetAndTestPortFeature(PORT_L1) returns the
//         STALL completion code 30H (LPM errata) when the device LPM_SUP = 0,
//         also with LPM.DATA_PENDING = 1.
//   Invalid SetAndTest requests (port 0, port 3, feature selector 9) are
//   Request Errors (LPM ECN 4.10.3, USB 2.0 9.2.7: STALL) with no side effect.
// Every case checks that no device enters L1 (LPM_SUS = 0), that the port
// reports PORT_L1 = 0 and C_PORT_L1 = 0, and the device LPM.HIRD_HW and
// DEVCMDSTAT.LPM_REWP. A refused LPM token changes neither. The usb2 uArch (Hub
// Class State-Changing Requests, chipsalliance/usb2#172) documents that
// SetAndTestPortFeature(PORT_L1) to an enabled port loads wIndex[15] and
// wIndex[7:4] into the device LPM_REWP and HIRD_HW, also when the hub returns
// STALL; the test checks these values.
class usb_lpm_stall_seq extends usb_resume_recovery_seq;
  `uvm_object_utils(usb_lpm_stall_seq)

  typedef enum {TARGET_DEV0, TARGET_HUB, TARGET_PORT1, TARGET_PORT2} lpm_target_e;
  typedef struct {
    lpm_target_e target;
    bit [3:0] hird;
    bit data_pending;
    bit lpm_sup;
    bit [3:0] blinkstate;
    string cause;
  } lpm_case_t;

  localparam byte unsigned STALL_COMPLETION = 8'h30;

  // A value 0..15 runs only that HIRD (debug; hub PORT2 uses HIRD XOR 5); -1 runs all 16.
  int hird_only = -1;
  time status_poll_interval = 500ns;
  bit completed;

  protected usb_init_seq init_sequence;
  // Expected DEV0 (index 0) and DEV1 (index 1) LPM.HIRD_HW and DEVCMDSTAT.LPM_REWP.
  protected logic [31:0] expected_hird_hw[2];
  protected logic [31:0] expected_rewp[2];
  // Hub LPM.BESL_HW: no LPM token is accepted, so it keeps its value.
  protected logic [31:0] expected_besl_hw;

  function new(string name = "usb_lpm_stall_seq");
    super.new(name);
  endfunction

  virtual task body();
    lpm_case_t cases[$];

    completed = 1'b0;
    if (p_sequencer.cfg.hub_enabled && p_sequencer.cfg.active_devices !== 2'b11) begin
      `uvm_fatal("USB_LPM_STALL", $sformatf("Hub LPM tests need DEV0 and DEV1 active (+usb_active_devices=3), not %02b", p_sequencer.cfg.active_devices))
    end
    if (p_sequencer.cfg.hub_enabled) begin
      initialize_hub();
    end else begin
      enumerate_with_lpm();
    end
    snapshot_lpm_state();
    build_cases(cases);
    // Before the sweep, so the sweep also shows EP0 recovers after each STALL.
    if (p_sequencer.cfg.hub_enabled) begin
      run_invalid_set_and_test();
    end
    `uvm_info("USB_LPM_STALL", $sformatf("Running %0d STALL cases, hub=%0b", cases.size(), p_sequencer.cfg.hub_enabled), UVM_LOW)
    foreach (cases[i]) begin
      run_case(i, cases[i]);
    end
    if (!p_sequencer.cfg.hub_enabled) begin
      recovery_poll_interval = status_poll_interval;
      run_recovery_transfer("Post-LPM bulk OUT");
    end
    completed = 1'b1;
    `uvm_info("USB_LPM_STALL", $sformatf("All %0d STALL cases passed", cases.size()), UVM_LOW)
  endtask

  // Hub bypass: enumeration with an LPM-capable BOS (usb_init_seq.lpm_supported)
  // and on-wire discovery, so the SVT host sends LPM tokens.
  protected task enumerate_with_lpm();
    usb_lpm_capability_host_seq discovery;
    int unsigned request_count;
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    init_sequence.lpm_supported = 1'b1;
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_LPM_STALL", "Enumeration incomplete")
    end
    discovery = usb_lpm_capability_host_seq::type_id::create("discovery");
    discovery.control_endpoint = get_endpoint(0, USB_DIRECTION_OUT);
    discovery.device_address = p_sequencer.cfg.device_address;
    discovery.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    request_count = init_sequence.serviced_request_count + usb_lpm_capability_host_seq::DISCOVERY_REQUEST_COUNT;
    fork
      discovery.start(p_sequencer.host_sequencer);
      init_sequence.service_ep0(request_count);
    join
    if (!(discovery.completed === 1'b1) || !(discovery.legacy_lpm_mode === 1'b1) ||
        !(init_sequence.serviced_request_count === request_count)) begin
      `uvm_fatal("USB_LPM_STALL", "LPM needs completed on-wire discovery of legacy LPM")
    end
  endtask

  // Hub enabled: hub, DEV0 and DEV1 INIT, then BOS discovery of the hub
  // (the hub hardware answers its own EP0).
  protected task initialize_hub();
    usb_initialize_seq initialization;
    usb_lpm_capability_host_seq discovery;
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_LPM_STALL", "Hub initialization incomplete")
    end
    discovery = usb_lpm_capability_host_seq::type_id::create("discovery");
    discovery.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    discovery.device_address = p_sequencer.cfg.device_address;
    discovery.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    discovery.start(p_sequencer.host_sequencer);
    if (!(discovery.completed === 1'b1) || !(discovery.legacy_lpm_mode === 1'b1)) begin
      `uvm_fatal("USB_LPM_STALL", "Hub LPM needs completed on-wire discovery of legacy LPM")
    end
  endtask

  protected function void add_case(ref lpm_case_t cases[$], input lpm_target_e target, input bit [3:0] hird,
                                   input bit data_pending, input bit lpm_sup, input bit [3:0] blinkstate, input string cause);
    lpm_case_t c;
    c.target = target;
    c.hird = hird;
    c.data_pending = data_pending;
    c.lpm_sup = lpm_sup;
    c.blinkstate = blinkstate;
    c.cause = cause;
    cases.push_back(c);
  endfunction

  // LPM token cases for one target (DEV0 in bypass, HUB in hub mode).
  protected function void add_token_cases(ref lpm_case_t cases[$], input lpm_target_e target, input int h);
    add_case(cases, target, 4'(h), 1'b0, 1'b0, 4'h1, "LPM_SUP=0");
    // Every reserved bLinkState value (0, 2..15); HIRD 1 uses 0.
    add_case(cases, target, 4'(h), 1'b0, 1'b1, (h == 1) ? 4'h0 : 4'(h), "bLinkState not L1");
  endfunction

  // SetAndTestPortFeature(PORT_L1) cases for one downstream port.
  protected function void add_port_cases(ref lpm_case_t cases[$], input lpm_target_e target, input int h);
    add_case(cases, target, 4'(h), 1'b0, 1'b0, 4'h1, "LPM_SUP=0");
    if (h == 0 || hird_only >= 0) begin
      add_case(cases, target, 4'(h), 1'b1, 1'b0, 4'h1, "LPM_SUP=0 with DATA_PENDING");
    end
  endfunction

  // HIRD runs 15 down to 0 so every HIRD bit rises and then falls.
  protected function void build_cases(ref lpm_case_t cases[$]);
    for (int h = 15; h >= 0; h--) begin
      if (hird_only >= 0 && h != hird_only) begin
        continue;
      end
      if (p_sequencer.cfg.hub_enabled) begin
        add_token_cases(cases, TARGET_HUB, h);
        add_port_cases(cases, TARGET_PORT1, h);
        // PORT2 HIRD differs from PORT1 in every iteration, so a cross-port HIRD_HW write is visible.
        add_port_cases(cases, TARGET_PORT2, h ^ 5);
      end else begin
        add_token_cases(cases, TARGET_DEV0, h);
      end
    end
  endfunction

  // Controller CSR block: DEV0 for index 0, DEV1 for index 1.
  protected function uvm_reg dev_reg(int unsigned dev, string name);
    uvm_reg r;
    if (dev == 1) begin
      r = p_sequencer.reg_model.dev1_csr.get_reg_by_name(name);
    end else begin
      r = p_sequencer.reg_model.combo.dev0_csr.get_reg_by_name(name);
    end
    if (r == null) begin
      `uvm_fatal("USB_LPM_STALL", $sformatf("Missing controller register %s", name))
    end
    return r;
  endfunction

  protected function logic [31:0] field_mask(uvm_reg r, string name);
    uvm_reg_field f;
    f = r.get_field_by_name(name);
    if (f == null) begin
      `uvm_fatal("USB_LPM_STALL", $sformatf("Missing field %s.%s", r.get_name(), name))
    end
    return ral_field_mask(f);
  endfunction

  protected function logic [31:0] field_value(uvm_reg r, string name, uvm_reg_data_t value);
    return ral_field_value(r.get_field_by_name(name), value);
  endfunction

  protected task read_field(uvm_reg r, string name, output logic [31:0] value);
    logic [31:0] raw;
    uvm_reg_field f;
    f = r.get_field_by_name(name);
    ral_read32(r.get_name(), r, raw);
    value = (raw & ral_field_mask(f)) >> f.get_lsb_pos();
  endtask

  // Program the LPM controls of one target. Read-modify-write keeps DEV_ADDR
  // and never writes 1 back to a W1C status bit. HIRD_SW (hub BESL_SW) stays 0.
  protected task program_lpm_controls(lpm_target_e target, bit data_pending, bit lpm_sup);
    logic [31:0] value;
    uvm_reg lpm;
    uvm_reg control;
    if (target == TARGET_HUB) begin
      lpm = p_sequencer.reg_model.combo.hub.LPM;
      control = p_sequencer.reg_model.combo.hub.CONTROL;
      ral_write32("HUB_LPM", lpm, field_value(lpm, "BESL_SW", 0));
      ral_read32("HUB_CONTROL", control, value);
    end else begin
      lpm = dev_reg(target == TARGET_PORT2, "LPM");
      control = dev_reg(target == TARGET_PORT2, "DEVCMDSTAT");
      ral_write32("LPM", lpm, field_value(lpm, "HIRD_SW", 0) | field_value(lpm, "DATA_PENDING", data_pending));
      ral_read32("DEVCMDSTAT", control, value);
      value &= ~(field_mask(control, "SETUP") | field_mask(control, "DCON_C") |
                 field_mask(control, "DSUS_C") | field_mask(control, "DRES_C"));
    end
    if (lpm_sup) begin
      value |= field_mask(control, "LPM_SUP");
    end else begin
      value &= ~field_mask(control, "LPM_SUP");
    end
    ral_write32(control.get_name(), control, value);
  endtask

  // Record the LPM state after initialization as the expected starting values.
  protected task snapshot_lpm_state();
    int unsigned devices;
    devices = p_sequencer.cfg.hub_enabled ? 2 : 1;
    for (int unsigned dev = 0; dev < devices; dev++) begin
      read_field(dev_reg(dev, "LPM"), "HIRD_HW", expected_hird_hw[dev]);
      read_field(dev_reg(dev, "DEVCMDSTAT"), "LPM_REWP", expected_rewp[dev]);
    end
    if (p_sequencer.cfg.hub_enabled) begin
      read_field(p_sequencer.reg_model.combo.hub.LPM, "BESL_HW", expected_besl_hw);
    end
  endtask

  // No device in L1, and HIRD_HW, LPM_REWP (and hub BESL_HW) at their expected values.
  protected task check_lpm_state(string label);
    logic [31:0] value;
    int unsigned devices;
    devices = p_sequencer.cfg.hub_enabled ? 2 : 1;
    for (int unsigned dev = 0; dev < devices; dev++) begin
      read_field(dev_reg(dev, "DEVCMDSTAT"), "LPM_SUS", value);
      if (value != 0) begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s: DEV%0d LPM_SUS=1 (entered L1)", label, dev))
      end
      read_field(dev_reg(dev, "LPM"), "HIRD_HW", value);
      if (value !== expected_hird_hw[dev]) begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s: DEV%0d HIRD_HW=%0d, expected %0d", label, dev, value, expected_hird_hw[dev]))
      end
      read_field(dev_reg(dev, "DEVCMDSTAT"), "LPM_REWP", value);
      if (value !== expected_rewp[dev]) begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s: DEV%0d LPM_REWP=%0d, expected %0d", label, dev, value, expected_rewp[dev]))
      end
    end
    if (p_sequencer.cfg.hub_enabled) begin
      read_field(p_sequencer.reg_model.combo.hub.LPM, "BESL_HW", value);
      if (value !== expected_besl_hw) begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s: hub BESL_HW=%0d, expected %0d", label, value, expected_besl_hw))
      end
      for (int unsigned port = 1; port <= 2; port++) begin
        check_port_status(port, label);
      end
    end
  endtask

  protected task run_case(int index, lpm_case_t c);
    string label;

    label = $sformatf("Case %0d %s (%s) HIRD=%0d", index, c.target.name(), c.cause, c.hird);
    `uvm_info("USB_LPM_STALL", $sformatf("%s: DATA_PENDING=%0b LPM_SUP=%0b bLinkState=%0d, expect STALL",
      label, c.data_pending, c.lpm_sup, c.blinkstate), UVM_LOW)
    program_lpm_controls(c.target, c.data_pending, c.lpm_sup);
    if (c.target == TARGET_PORT1 || c.target == TARGET_PORT2) begin
      usb_lpm_hub_port_host_seq port_seq;
      int unsigned port;
      port = (c.target == TARGET_PORT1) ? 1 : 2;
      port_seq = usb_lpm_hub_port_host_seq::type_id::create("port_l1");
      port_seq.topology = p_sequencer.cfg;
      port_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
      port_seq.port_op = usb_lpm_hub_port_host_seq::SET_AND_TEST_L1;
      port_seq.port = port;
      port_seq.lpm_hird = c.hird;
      port_seq.child_address = 7'(p_sequencer.cfg.device_address + port);
      // HIRD[1] toggles wIndex[15] so the documented LPM_REWP load is visible both ways.
      port_seq.remote_wake = c.hird[1];
      port_seq.expected_status = STALL_COMPLETION;
      port_seq.start(p_sequencer.host_sequencer);
      // Documented hub behavior (chipsalliance/usb2#172): the device on the port loads
      // wIndex[7:4] and wIndex[15] even when the hub returns STALL.
      expected_hird_hw[port - 1] = c.hird;
      expected_rewp[port - 1] = c.hird[1];
    end else begin
      usb_lpm_refused_token_host_seq token;
      token = usb_lpm_refused_token_host_seq::type_id::create("token");
      token.device_address = p_sequencer.cfg.device_address;
      token.lpm_hird = c.hird;
      token.lpm_blinkstate = c.blinkstate;
      token.lpm_bremotewake = c.hird[0];
      // At FS the host may start the transaction only after post-resume idle and a frame boundary.
      if (p_sequencer.cfg.speed == USB_SPEED_FULL) begin
        token.handshake_timeout = USB_FS_FRAME_PERIOD;
      end
      token.start(p_sequencer.host_sequencer);
      if (token.observed_handshake != "STALL") begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s: expected STALL, observed %s", label, token.observed_handshake))
      end
    end
    check_lpm_state(label);
    program_lpm_controls(c.target, 1'b0, 1'b0);
    `uvm_info("USB_LPM_STALL", $sformatf("%s PASS", label), UVM_LOW)
  endtask

  // GetPortStatus: PORT_L1 (wPortStatus[5]) and C_PORT_L1 (wPortChange[5]) must be 0.
  protected task check_port_status(int unsigned port, string label);
    usb_lpm_hub_port_host_seq status_seq;
    status_seq = usb_lpm_hub_port_host_seq::type_id::create("port_status");
    status_seq.topology = p_sequencer.cfg;
    status_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    status_seq.port_op = usb_lpm_hub_port_host_seq::GET_PORT_STATUS;
    status_seq.port = port;
    status_seq.start(p_sequencer.host_sequencer);
    if (status_seq.port_status[5] !== 1'b0 || status_seq.port_change[5] !== 1'b0) begin
      `uvm_fatal("USB_LPM_STALL", $sformatf("%s: port %0d wPortStatus=%04h wPortChange=%04h, expected PORT_L1=0 C_PORT_L1=0",
        label, port, status_seq.port_status, status_seq.port_change))
    end
  endtask

  // LPM ECN 4.10.3: SetAndTestPortFeature is a Request Error (STALL, USB 2.0
  // 9.2.7) for a port that does not exist or a feature selector other than
  // PORT_L1. Both devices have LPM_SUP = 1 first, so a request that was wrongly
  // accepted would be seen in LPM_SUS, HIRD_HW or LPM_REWP. wLength is not
  // checked by the hub (Programmer's Guide 3.2.5.1, chipsalliance/usb2#162).
  protected task run_invalid_set_and_test();
    localparam bit [3:0] INVALID_HIRD = 4'd5;
    typedef struct {
      bit [3:0] port;
      bit [15:0] selector;
      string cause;
    } invalid_request_t;
    invalid_request_t invalid[$];
    usb_unsupported_request_host_seq request;

    invalid.push_back('{4'd0, 16'd10, "port 0"});
    invalid.push_back('{4'd3, 16'd10, "port 3 does not exist"});
    invalid.push_back('{4'd1, 16'd9, "feature selector 9"});
    program_lpm_controls(TARGET_PORT1, 1'b0, 1'b1);
    program_lpm_controls(TARGET_PORT2, 1'b0, 1'b1);
    foreach (invalid[i]) begin
      string label;
      label = $sformatf("Invalid SetAndTest %0d (%s)", i, invalid[i].cause);
      `uvm_info("USB_LPM_STALL", $sformatf("%s: wValue=%0d port=%0d, expect STALL", label, invalid[i].selector, invalid[i].port), UVM_LOW)
      request = usb_unsupported_request_host_seq::type_id::create("invalid_set_and_test");
      request.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
      request.device_address = p_sequencer.cfg.device_address;
      request.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
      request.request_direction = svt_usb_types::DEVICE_TO_HOST;
      request.request_type = svt_usb_types::setup_data_bmrequesttype_type_enum'(2'b01);
      request.request_recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(5'b00011);
      request.unsupported_request = usb_lpm_hub_port_host_seq::SET_AND_TEST;
      request.request_value = invalid[i].selector;
      request.request_index = {1'b1, 7'(p_sequencer.cfg.device_address + 1), INVALID_HIRD, invalid[i].port};
      request.payload_byte_count = 1;
      request.start(p_sequencer.host_sequencer);
      if (!request.completed) begin
        `uvm_fatal("USB_LPM_STALL", $sformatf("%s did not complete with STALL", label))
      end
      check_lpm_state(label);
      `uvm_info("USB_LPM_STALL", $sformatf("%s PASS: STALL", label), UVM_LOW)
    end
    program_lpm_controls(TARGET_PORT1, 1'b0, 1'b0);
    program_lpm_controls(TARGET_PORT2, 1'b0, 1'b0);
  endtask
endclass
