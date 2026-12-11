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

// Sweeps LPM HIRD 0..15 for one expected response (ACK, NYET or STALL).
//
// Hub bypass, target DEV0 (LPM token): usb_pie USB_PROT_EXT_TOKEN_WF_EOP answers
//   NYET  if DEV0 LPM.HIRD_SW > token HIRD, or LPM.DATA_PENDING = 1
//   STALL if DEV0 DEVCMDSTAT.LPM_SUP = 0, or token bLinkState /= L1
//   ACK   otherwise, and the device enters L1.
// Hub enabled:
//   HUB   (LPM token to the hub address): same usb_pie decision, with hub
//         LPM.BESL_SW and hub CONTROL.LPM_SUP as inputs.
//   PORT1 (DEV0) and PORT2 (DEV1): SetAndTestPortFeature(PORT_L1) to the hub.
//         usb_app_hw_hub returns 30H STALL if the device LPM_SUP = 0, else
//         10H NYET if its HIRD_SW > HIRD or DATA_PENDING = 1, else 00H and L1.
// Hub STALL mode first sends invalid SetAndTest requests (Request Error, STALL);
// hub ACK mode ends with SetAndTest to a disabled port (no-operation).
// LPM ECN 2.2.2 and 4.10.3; LPM errata adds the STALL completion code 30H.
class usb_lpm_response_seq extends usb_resume_recovery_seq;
  `uvm_object_utils(usb_lpm_response_seq)

  typedef enum {LPM_RESPONSE_ACK, LPM_RESPONSE_NYET, LPM_RESPONSE_STALL} lpm_response_e;
  typedef enum {TARGET_DEV0, TARGET_HUB, TARGET_PORT1, TARGET_PORT2} lpm_target_e;
  typedef struct {
    lpm_target_e target;
    bit [3:0] hird;
    bit [3:0] hird_sw;
    bit data_pending;
    bit lpm_sup;
    bit [3:0] blinkstate;
    // HUB only: a C_PORT_L1 status change is pending on the hub interrupt IN endpoint.
    bit change_pending;
    lpm_response_e expected;
    string cause;
  } lpm_case_t;

  lpm_response_e mode = LPM_RESPONSE_ACK;
  // A value 0..15 runs only that HIRD (debug; hub PORT2 uses HIRD XOR 5); -1 runs all 16.
  int hird_only = -1;
  time l1_timeout = 2ms;
  time status_poll_interval = 500ns;
  // Adds the wLength 0 and 2 Request Error cases (LPM ECN 4.10.3) to the hub STALL test.
  bit check_set_and_test_wlength;
  // Adds a HUB NYET case with a hub status change pending (structure hub_lpm_nyet intent).
  bit check_hub_change_pending;
  // Requires C_PORT_L1 = 0 after a successful SetAndTest (LPM ECN 4.10.2.2, Table 4-10: set only on L1 exit).
  bit check_l1_entry_change;
  // Repeats SetAndTest to a port already in L1 (LPM ECN 4.10.3: no-op, Success).
  bit check_l1_noop;
  // Sends the SetAndTest HIRD in ClearPortFeature(PORT_L1) wIndex[7:4] (LPM ECN Table 4-8).
  // Default 0: the current usb2 decodes the port from wIndex[7:0].
  bit check_clear_hird;
  // Accepted before the NYET/STALL token sweeps, so HIRD_HW retention differs from a reset value.
  localparam bit [3:0] PRIME_HIRD = 4'hA;
  bit completed;

  protected usb_init_seq init_sequence;
  protected bit legacy_lpm;
  // LPM.HIRD_HW (hub LPM.BESL_HW) reset to 0 and change only on an accepted LPM token.
  protected bit [3:0] accepted_token_hird = 4'h0;
  // bRemoteWake of the last accepted LPM token (usb_pie pie_lpm_remotewake_enable, reset 0).
  protected bit accepted_token_rw = 1'b0;

  function new(string name = "usb_lpm_response_seq");
    super.new(name);
  endfunction

  // Handshake PID name reported by usb_lpm_token_host_seq.
  static function string handshake_name(lpm_response_e response);
    case (response)
      LPM_RESPONSE_ACK: begin
        return "ACK";
      end
      LPM_RESPONSE_NYET: begin
        return "NYET";
      end
      default: begin
        return "STALL";
      end
    endcase
  endfunction

  // SetAndTestPortFeature(PORT_L1) completion code, LPM ECN 4.10.3 and LPM errata.
  static function byte unsigned completion_code(lpm_response_e response);
    case (response)
      LPM_RESPONSE_ACK: begin
        return 8'h00;
      end
      LPM_RESPONSE_NYET: begin
        return 8'h10;
      end
      default: begin
        return 8'h30;
      end
    endcase
  endfunction

  virtual task body();
    lpm_case_t cases[$];

    completed = 1'b0;
    // Hub mode checks both downstream devices (PORT2, DEV1 L1 and isolation).
    if (p_sequencer.cfg.hub_enabled && p_sequencer.cfg.active_devices !== 2'b11) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Hub LPM tests need DEV0 and DEV1 active (+usb_active_devices=3), not %02b", p_sequencer.cfg.active_devices))
    end
    if (p_sequencer.cfg.hub_enabled) begin
      initialize_hub();
    end else begin
      enumerate_with_lpm();
    end
    build_cases(cases);
    if (mode != LPM_RESPONSE_ACK && hird_only < 0) begin
      prime_accepted_hird();
    end
    // Before the sweep, so the sweep also shows EP0 recovers after each STALL.
    if (p_sequencer.cfg.hub_enabled && mode == LPM_RESPONSE_STALL) begin
      run_invalid_set_and_test();
    end
    `uvm_info("USB_LPM_RESPONSE", $sformatf("Running %0d %s cases, hub=%0b", cases.size(), mode.name(), p_sequencer.cfg.hub_enabled), UVM_LOW)
    foreach (cases[i]) begin
      run_case(i, cases[i]);
    end
    if (p_sequencer.cfg.hub_enabled && mode == LPM_RESPONSE_ACK) begin
      run_disabled_port_case();
    end
    if (!p_sequencer.cfg.hub_enabled) begin
      recovery_poll_interval = status_poll_interval;
      run_recovery_transfer("Post-LPM bulk OUT");
    end
    completed = 1'b1;
    `uvm_info("USB_LPM_RESPONSE", $sformatf("All %0d %s cases passed", cases.size(), mode.name()), UVM_LOW)
  endtask

  // Hub bypass: same enumeration and BOS discovery as usb_host_resume_seq (L1).
  protected task enumerate_with_lpm();
    usb_lpm_capability_host_seq discovery;
    int unsigned request_count;
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    init_sequence.lpm_supported = 1'b1;
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_LPM_RESPONSE", "Enumeration incomplete")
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
      `uvm_fatal("USB_LPM_RESPONSE", "LPM needs completed on-wire discovery of legacy LPM")
    end
    legacy_lpm = discovery.legacy_lpm_mode;
  endtask

  // Hub enabled: hub, DEV0 and DEV1 INIT, then BOS discovery of the hub
  // (the hub hardware answers its own EP0).
  protected task initialize_hub();
    usb_initialize_seq initialization;
    usb_lpm_capability_host_seq discovery;
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_LPM_RESPONSE", "Hub initialization incomplete")
    end
    discovery = usb_lpm_capability_host_seq::type_id::create("discovery");
    discovery.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    discovery.device_address = p_sequencer.cfg.device_address;
    discovery.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    discovery.start(p_sequencer.host_sequencer);
    if (!(discovery.completed === 1'b1) || !(discovery.legacy_lpm_mode === 1'b1)) begin
      `uvm_fatal("USB_LPM_RESPONSE", "Hub LPM needs completed on-wire discovery of legacy LPM")
    end
    legacy_lpm = discovery.legacy_lpm_mode;
  endtask

  protected function void add_case(ref lpm_case_t cases[$], input lpm_target_e target, input bit [3:0] hird,
                                   input bit [3:0] hird_sw, input bit data_pending, input bit lpm_sup,
                                   input bit [3:0] blinkstate, input lpm_response_e expected, input string cause);
    lpm_case_t c;
    c.target = target;
    c.hird = hird;
    c.hird_sw = hird_sw;
    c.data_pending = data_pending;
    c.lpm_sup = lpm_sup;
    c.blinkstate = blinkstate;
    c.expected = expected;
    c.cause = cause;
    cases.push_back(c);
  endfunction

  // LPM token cases for one target (DEV0 in bypass, HUB in hub mode). The hub
  // has no software data-pending bit, so HUB NYET uses only BESL_SW > HIRD.
  protected function void add_token_cases(ref lpm_case_t cases[$], input lpm_target_e target, input int h);
    case (mode)
      LPM_RESPONSE_ACK: begin
        // HIRD_SW == HIRD is the largest threshold that still accepts.
        add_case(cases, target, 4'(h), 4'(h), 1'b0, 1'b1, 4'h1, LPM_RESPONSE_ACK, "HIRD_SW=HIRD");
      end
      LPM_RESPONSE_NYET: begin
        if (h < 15) begin
          add_case(cases, target, 4'(h), 4'(h + 1), 1'b0, 1'b1, 4'h1, LPM_RESPONSE_NYET, "HIRD_SW>HIRD");
        end
        if (target == TARGET_DEV0) begin
          add_case(cases, target, 4'(h), 4'h0, 1'b1, 1'b1, 4'h1, LPM_RESPONSE_NYET, "DATA_PENDING");
        end
        // usb_pie checks NYET before STALL.
        if (h == 0 || hird_only >= 0) begin
          if (target == TARGET_DEV0) begin
            add_case(cases, target, 4'(h), 4'h0, 1'b1, 1'b0, 4'h1, LPM_RESPONSE_NYET, "DATA_PENDING beats LPM_SUP=0");
          end else if (h < 15) begin
            add_case(cases, target, 4'(h), 4'(h + 1), 1'b0, 1'b0, 4'h1, LPM_RESPONSE_NYET, "BESL_SW>HIRD beats LPM_SUP=0");
          end
          if (target == TARGET_HUB && check_hub_change_pending) begin
            add_case(cases, target, 4'(h), 4'h0, 1'b0, 1'b1, 4'h1, LPM_RESPONSE_NYET, "C_PORT_L1 pending");
            cases[$].change_pending = 1'b1;
          end
        end
      end
      LPM_RESPONSE_STALL: begin
        add_case(cases, target, 4'(h), 4'h0, 1'b0, 1'b0, 4'h1, LPM_RESPONSE_STALL, "LPM_SUP=0");
        // Every reserved bLinkState value (0, 2..15); HIRD 1 uses 0.
        add_case(cases, target, 4'(h), 4'h0, 1'b0, 1'b1, (h == 1) ? 4'h0 : 4'(h), LPM_RESPONSE_STALL, "bLinkState not L1");
      end
    endcase
  endfunction

  // SetAndTestPortFeature(PORT_L1) cases for one downstream port.
  protected function void add_port_cases(ref lpm_case_t cases[$], input lpm_target_e target, input int h);
    case (mode)
      LPM_RESPONSE_ACK: begin
        add_case(cases, target, 4'(h), 4'(h), 1'b0, 1'b1, 4'h1, LPM_RESPONSE_ACK, "HIRD_SW=HIRD");
      end
      LPM_RESPONSE_NYET: begin
        if (h < 15) begin
          add_case(cases, target, 4'(h), 4'(h + 1), 1'b0, 1'b1, 4'h1, LPM_RESPONSE_NYET, "HIRD_SW>HIRD");
        end
        add_case(cases, target, 4'(h), 4'h0, 1'b1, 1'b1, 4'h1, LPM_RESPONSE_NYET, "DATA_PENDING");
      end
      LPM_RESPONSE_STALL: begin
        add_case(cases, target, 4'(h), 4'h0, 1'b0, 1'b0, 4'h1, LPM_RESPONSE_STALL, "LPM_SUP=0");
        // usb_app_hw_hub checks STALL before NYET (opposite of usb_pie).
        if (h == 0 || hird_only >= 0) begin
          add_case(cases, target, 4'(h), 4'h0, 1'b1, 1'b0, 4'h1, LPM_RESPONSE_STALL, "LPM_SUP=0 beats DATA_PENDING");
        end
      end
    endcase
  endfunction

  // HIRD runs 15 down to 0 so every HIRD bit rises and then falls from its reset value 0.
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

  // Controller CSR block for a target: DEV0 for DEV0/PORT1, DEV1 for PORT2.
  protected function uvm_reg dev_reg(lpm_target_e target, string name);
    uvm_reg r;
    if (target == TARGET_PORT2) begin
      r = p_sequencer.reg_model.dev1_csr.get_reg_by_name(name);
    end else begin
      r = p_sequencer.reg_model.combo.dev0_csr.get_reg_by_name(name);
    end
    if (r == null) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Missing controller register %s", name))
    end
    return r;
  endfunction

  protected function logic [31:0] field_mask(uvm_reg r, string name);
    uvm_reg_field f;
    f = r.get_field_by_name(name);
    if (f == null) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Missing field %s.%s", r.get_name(), name))
    end
    return ral_field_mask(f);
  endfunction

  protected function logic [31:0] field_value(uvm_reg r, string name, uvm_reg_data_t value);
    return ral_field_value(r.get_field_by_name(name), value);
  endfunction

  // Program the LPM controls of one target. Read-modify-write keeps DEV_ADDR
  // and never writes 1 back to a W1C status bit.
  protected task program_lpm_controls(lpm_target_e target, bit [3:0] hird_sw, bit data_pending, bit lpm_sup);
    logic [31:0] value;
    uvm_reg lpm;
    uvm_reg control;
    if (target == TARGET_HUB) begin
      lpm = p_sequencer.reg_model.combo.hub.LPM;
      control = p_sequencer.reg_model.combo.hub.CONTROL;
      ral_write32("HUB_LPM", lpm, field_value(lpm, "BESL_SW", hird_sw));
      ral_read32("HUB_CONTROL", control, value);
    end else begin
      lpm = dev_reg(target, "LPM");
      control = dev_reg(target, "DEVCMDSTAT");
      ral_write32("LPM", lpm, field_value(lpm, "HIRD_SW", hird_sw) | field_value(lpm, "DATA_PENDING", data_pending));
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

  protected task read_field(uvm_reg r, string name, output logic [31:0] value);
    logic [31:0] raw;
    uvm_reg_field f;
    f = r.get_field_by_name(name);
    ral_read32(r.get_name(), r, raw);
    value = (raw & ral_field_mask(f)) >> f.get_lsb_pos();
  endtask

  protected task run_case(int index, lpm_case_t c);
    logic [31:0] value;
    string observed;
    bit [6:0] address;
    lpm_target_e status_target;

    `uvm_info("USB_LPM_RESPONSE", $sformatf("Case %0d %s (%s): HIRD=%0d HIRD_SW=%0d DATA_PENDING=%0b LPM_SUP=%0b bLinkState=%0d, expect %s",
      index, c.target.name(), c.cause, c.hird, c.hird_sw, c.data_pending, c.lpm_sup, c.blinkstate, c.expected.name()), UVM_LOW)
    if (c.change_pending) begin
      set_port1_change_pending();
    end
    program_lpm_controls(c.target, c.hird_sw, c.data_pending, c.lpm_sup);
    address = p_sequencer.cfg.device_address;
    // The DUT-side L1 status: DEV0 for DEV0/HUB/PORT1 (hub upstream L1 reaches
    // enabled ports), DEV1 for PORT2.
    status_target = (c.target == TARGET_PORT2) ? TARGET_PORT2 : TARGET_DEV0;
    if (c.target == TARGET_PORT1 || c.target == TARGET_PORT2) begin
      run_port_case(c, status_target);
      observed = handshake_name(c.expected);
    end else if (c.expected == LPM_RESPONSE_ACK) begin
      run_ack_cycle(c.hird, address, c.hird[0]);
      accepted_token_rw = c.hird[0];
      observed = "ACK";
    end else begin
      usb_lpm_token_host_seq token;
      token = usb_lpm_token_host_seq::type_id::create("token");
      token.device_address = address;
      token.lpm_hird = c.hird;
      token.lpm_blinkstate = c.blinkstate;
      token.lpm_bremotewake = c.hird[0];
      // At FS the host may start the transaction only after post-resume idle and a frame boundary.
      if (p_sequencer.cfg.speed == USB_SPEED_FULL) begin
        token.handshake_timeout = USB_FS_FRAME_PERIOD;
      end
      token.start(p_sequencer.host_sequencer);
      observed = token.observed_handshake;
      check_lpm_sus(TARGET_DEV0, 1'b0, $sformatf("Case %0d refused LPM", index));
      if (p_sequencer.cfg.hub_enabled) begin
        check_lpm_sus(TARGET_PORT2, 1'b0, $sformatf("Case %0d refused LPM", index));
      end
    end
    if (observed != handshake_name(c.expected)) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Case %0d: expected %s, observed %s", index, c.expected.name(), observed))
    end
    check_hird_hw(index, c);
    // DEVCMDSTAT.LPM_REWP is the bRemoteWake of the last accepted token; a refused token keeps it.
    // Hub: both devices see the upstream value (refused port requests use wIndex[15] = 0).
    if (c.target == TARGET_DEV0) begin
      check_lpm_rewp(TARGET_DEV0, accepted_token_rw, $sformatf("Case %0d", index));
    end else if (c.target == TARGET_HUB && c.expected != LPM_RESPONSE_ACK) begin
      check_lpm_rewp(TARGET_DEV0, accepted_token_rw, $sformatf("Case %0d", index));
      check_lpm_rewp(TARGET_PORT2, accepted_token_rw, $sformatf("Case %0d", index));
    end
    if (c.change_pending) begin
      run_port_op(usb_lpm_hub_port_host_seq::CLEAR_C_PORT_L1, 1, 1'b1);
      check_port_status(1, 1'b0, 1'b0, 1'b1, "after ClearPortFeature(C_PORT_L1)");
    end
    program_lpm_controls(c.target, 4'h0, 1'b0, 1'b1);
    `uvm_info("USB_LPM_RESPONSE", $sformatf("Case %0d PASS: %s %s", index, c.target.name(), observed), UVM_LOW)
  endtask

  // LPM token targets load HIRD_HW (hub BESL_HW) only on an accepted LPM
  // (usb_pie set_lpm_l1_state). After a SetAndTest Success the port's HIRD from
  // wIndex is in DEV0/DEV1 LPM.HIRD_HW. For a refused SetAndTest the expected
  // HIRD_HW is not documented (usb_app_hw_hub loads it on every request, usb_pie
  // only on ACK), so it is not checked.
  protected task check_hird_hw(int index, lpm_case_t c);
    logic [31:0] value;
    bit [3:0] expected;
    if (c.target == TARGET_HUB) begin
      read_field(p_sequencer.reg_model.combo.hub.LPM, "BESL_HW", value);
    end else begin
      read_field(dev_reg(c.target, "LPM"), "HIRD_HW", value);
    end
    if (c.target == TARGET_PORT1 || c.target == TARGET_PORT2) begin
      if (c.expected != LPM_RESPONSE_ACK) begin
        return;
      end
      expected = c.hird;
    end else begin
      if (c.expected == LPM_RESPONSE_ACK) begin
        accepted_token_hird = c.hird;
      end
      expected = accepted_token_hird;
    end
    if (4'(value) !== expected) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Case %0d %s: HIRD_HW=%0d, expected %0d", index, c.target.name(), value, expected))
    end
  endtask

  // Downstream port: SetAndTest with the expected completion code; on Success
  // the device reports LPM_SUS until ClearPortFeature(PORT_L1). clear_change = 0
  // leaves C_PORT_L1 set.
  protected task run_port_case(lpm_case_t c, lpm_target_e status_target, bit clear_change = 1'b1);
    usb_lpm_hub_port_host_seq port_seq;
    logic [31:0] value;
    logic [31:0] other_hird_before;
    int unsigned port;
    port = (c.target == TARGET_PORT1) ? 1 : 2;
    // The other port's HIRD_HW must not follow this request.
    read_field(dev_reg(other_port_target(c.target), "LPM"), "HIRD_HW", other_hird_before);
    port_seq = usb_lpm_hub_port_host_seq::type_id::create("port_l1");
    port_seq.topology = p_sequencer.cfg;
    port_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    port_seq.port_op = usb_lpm_hub_port_host_seq::SET_AND_TEST_L1;
    port_seq.port = port;
    port_seq.lpm_hird = c.hird;
    port_seq.child_address = 7'(p_sequencer.cfg.device_address + port);
    // Success: HIRD[1], so it differs from the upstream bRemoteWake in half the iterations.
    // Refused: 0, so the device LPM_REWP shows only the upstream bRemoteWake.
    port_seq.remote_wake = (c.expected == LPM_RESPONSE_ACK) ? c.hird[1] : 1'b0;
    port_seq.expected_status = completion_code(c.expected);
    port_seq.start(p_sequencer.host_sequencer);
    read_field(dev_reg(status_target, "DEVCMDSTAT"), "LPM_SUS", value);
    if (value != (c.expected == LPM_RESPONSE_ACK)) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d: LPM_SUS=%0d after completion code %02h", port, value, completion_code(c.expected)))
    end
    // Port L1 must not reach the other downstream device.
    check_lpm_sus(other_port_target(c.target), 1'b0, $sformatf("Port %0d SetAndTest", port));
    read_field(dev_reg(other_port_target(c.target), "LPM"), "HIRD_HW", value);
    if (value !== other_hird_before) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d SetAndTest changed the other port's HIRD_HW %0d -> %0d", port, other_hird_before, value))
    end
    // C_PORT_L1 stays 0 after a refused request. After Success it is checked only with check_l1_entry_change.
    check_port_status(port, c.expected == LPM_RESPONSE_ACK, 1'b0, (c.expected == LPM_RESPONSE_ACK) ? check_l1_entry_change : 1'b1, "after SetAndTest");
    if (c.expected == LPM_RESPONSE_ACK) begin
      // In hub mode the device remote-wake permission is the port's wIndex[15] or the upstream bRemoteWake.
      check_lpm_rewp(status_target, accepted_token_rw | c.hird[1], $sformatf("Port %0d SetAndTest", port));
      if (check_l1_noop) begin
        run_l1_noop_case(c, port, status_target);
      end
      // Clear C_PORT_L1 while in L1 (the current RTL also sets it on entry), so the exit check below needs the exit to set it.
      run_port_op(usb_lpm_hub_port_host_seq::CLEAR_C_PORT_L1, port, 1'b1);
      check_port_status(port, 1'b1, 1'b0, 1'b1, "in L1 after ClearPortFeature(C_PORT_L1)");
      run_port_op(usb_lpm_hub_port_host_seq::CLEAR_PORT_L1, port, 1'b0, check_clear_hird ? c.hird : 4'h0);
      poll_csr_bits("Port L1 exit", dev_reg(status_target, "DEVCMDSTAT"),
                    field_mask(dev_reg(status_target, "DEVCMDSTAT"), "LPM_SUS"), 1'b0, l1_timeout, value, status_poll_interval);
      check_lpm_sus(other_port_target(c.target), 1'b0, $sformatf("Port %0d L1 exit", port));
      // L1 exit sets C_PORT_L1 (LPM ECN 4.10.2.3).
      check_port_status(port, 1'b0, 1'b1, 1'b1, "after ClearPortFeature(PORT_L1)");
      if (clear_change) begin
        run_port_op(usb_lpm_hub_port_host_seq::CLEAR_C_PORT_L1, port, 1'b1);
        check_port_status(port, 1'b0, 1'b0, 1'b1, "after ClearPortFeature(C_PORT_L1)");
      end
    end
  endtask

  // LPM ECN 4.10.3: "If the port is in the L1 state, the hub must treat a
  // SetandTestPortFeature(PORT_L1) request as a functional no-operation and
  // report a Success completion code." The repeat uses another HIRD and
  // remote-wake bit, with the device LPM_SUP = 0 (a new request would STALL).
  protected task run_l1_noop_case(lpm_case_t c, int unsigned port, lpm_target_e status_target);
    usb_lpm_hub_port_host_seq port_seq;
    logic [31:0] hird_before;
    logic [31:0] value;
    read_field(dev_reg(status_target, "LPM"), "HIRD_HW", hird_before);
    program_lpm_controls(c.target, c.hird_sw, c.data_pending, 1'b0);
    port_seq = usb_lpm_hub_port_host_seq::type_id::create("port_l1_again");
    port_seq.topology = p_sequencer.cfg;
    port_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    port_seq.port_op = usb_lpm_hub_port_host_seq::SET_AND_TEST_L1;
    port_seq.port = port;
    port_seq.lpm_hird = ~c.hird;
    port_seq.child_address = 7'(p_sequencer.cfg.device_address + port);
    port_seq.remote_wake = ~c.hird[1];
    port_seq.check_status = 1'b0;
    port_seq.start(p_sequencer.host_sequencer);
    if (port_seq.observed_status !== 8'h00) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d in L1: repeated SetAndTest returned %02h, expected 00 (no-op)", port, port_seq.observed_status))
    end
    check_lpm_sus(status_target, 1'b1, $sformatf("Port %0d repeated SetAndTest", port));
    read_field(dev_reg(status_target, "LPM"), "HIRD_HW", value);
    if (value !== hird_before) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d in L1: repeated SetAndTest changed HIRD_HW %0d -> %0d", port, hird_before, value))
    end
    check_lpm_rewp(status_target, accepted_token_rw | c.hird[1], $sformatf("Port %0d repeated SetAndTest", port));
    program_lpm_controls(c.target, c.hird_sw, c.data_pending, c.lpm_sup);
  endtask

  protected function lpm_target_e other_port_target(lpm_target_e target);
    return (target == TARGET_PORT1) ? TARGET_PORT2 : TARGET_PORT1;
  endfunction

  protected task check_lpm_rewp(lpm_target_e target, bit expected, string label);
    logic [31:0] value;
    read_field(dev_reg(target, "DEVCMDSTAT"), "LPM_REWP", value);
    if (value != expected) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("%s: %s LPM_REWP=%0d, expected %0d", label, (target == TARGET_PORT2) ? "DEV1" : "DEV0", value, expected))
    end
  endtask

  protected task check_lpm_sus(lpm_target_e target, bit expected, string label);
    logic [31:0] value;
    read_field(dev_reg(target, "DEVCMDSTAT"), "LPM_SUS", value);
    if (value != expected) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("%s: %s LPM_SUS=%0d, expected %0d", label, (target == TARGET_PORT2) ? "DEV1" : "DEV0", value, expected))
    end
  endtask

  // GetPortStatus: PORT_L1 (wPortStatus[5]) and, when check_change = 1, C_PORT_L1 (wPortChange[5]).
  protected task check_port_status(int unsigned port, bit exp_l1, bit exp_change, bit check_change, string label);
    usb_lpm_hub_port_host_seq status_seq;
    status_seq = usb_lpm_hub_port_host_seq::type_id::create("port_status");
    status_seq.topology = p_sequencer.cfg;
    status_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    status_seq.port_op = usb_lpm_hub_port_host_seq::GET_PORT_STATUS;
    status_seq.port = port;
    status_seq.start(p_sequencer.host_sequencer);
    if (status_seq.port_status[5] !== exp_l1 || (check_change && status_seq.port_change[5] !== exp_change)) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d %s: wPortStatus=%04h wPortChange=%04h, expected PORT_L1=%0b%s", port, label,
        status_seq.port_status, status_seq.port_change, exp_l1, check_change ? $sformatf(" C_PORT_L1=%0b", exp_change) : ""))
    end
  endtask

  // GetPortStatus: PORT_ENABLE (wPortStatus[1], USB 2.0 Table 11-21) and PORT_L1 must be 0.
  protected task check_port_disabled(int unsigned port, string label);
    usb_lpm_hub_port_host_seq status_seq;
    status_seq = usb_lpm_hub_port_host_seq::type_id::create("port_status");
    status_seq.topology = p_sequencer.cfg;
    status_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    status_seq.port_op = usb_lpm_hub_port_host_seq::GET_PORT_STATUS;
    status_seq.port = port;
    status_seq.start(p_sequencer.host_sequencer);
    if (status_seq.port_status[1] !== 1'b0 || status_seq.port_status[5] !== 1'b0) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Port %0d %s: wPortStatus=%04h, expected PORT_ENABLE=0 and PORT_L1=0", port, label, status_seq.port_status))
    end
  endtask

  // One accepted LPM token with a nonzero HIRD before a NYET/STALL token sweep.
  protected task prime_accepted_hird();
    lpm_target_e target;
    logic [31:0] value;
    target = p_sequencer.cfg.hub_enabled ? TARGET_HUB : TARGET_DEV0;
    `uvm_info("USB_LPM_RESPONSE", $sformatf("Priming %s with an accepted LPM, HIRD=%0d", target.name(), PRIME_HIRD), UVM_LOW)
    program_lpm_controls(target, 4'h0, 1'b0, 1'b1);
    // bRemoteWake = 1 so the refused tokens that follow must keep LPM_REWP = 1.
    run_ack_cycle(PRIME_HIRD, p_sequencer.cfg.device_address, 1'b1);
    accepted_token_hird = PRIME_HIRD;
    accepted_token_rw = 1'b1;
    if (target == TARGET_HUB) begin
      read_field(p_sequencer.reg_model.combo.hub.LPM, "BESL_HW", value);
    end else begin
      read_field(dev_reg(target, "LPM"), "HIRD_HW", value);
    end
    if (4'(value) !== PRIME_HIRD) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Prime: %s HIRD_HW=%0d, expected %0d", target.name(), value, PRIME_HIRD))
    end
  endtask

  // Port 1 L1 entry (SetAndTest Success) and exit (ClearPortFeature(PORT_L1))
  // leaves C_PORT_L1 set: hub_port_status_change, so the hub interrupt IN
  // endpoint has data pending.
  protected task set_port1_change_pending();
    lpm_case_t c;
    logic [31:0] value;
    c.target = TARGET_PORT1;
    c.hird = 4'h0;
    c.expected = LPM_RESPONSE_ACK;
    program_lpm_controls(TARGET_PORT1, 4'h0, 1'b0, 1'b1);
    run_port_case(c, TARGET_DEV0, 1'b0);
  endtask

  // One ClearPortFeature operation on a hub downstream port.
  protected task run_port_op(usb_lpm_hub_port_host_seq::port_op_e op, int unsigned port, bit clear_change, bit [3:0] clear_hird = 4'h0);
    usb_lpm_hub_port_host_seq port_seq;
    port_seq = usb_lpm_hub_port_host_seq::type_id::create("port_op");
    port_seq.topology = p_sequencer.cfg;
    port_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    port_seq.port_op = op;
    port_seq.port = port;
    port_seq.clear_change = clear_change;
    port_seq.clear_hird = clear_hird;
    port_seq.start(p_sequencer.host_sequencer);
  endtask

  // LPM ECN 4.10.3: SetAndTestPortFeature(PORT_L1) to a port that is not
  // enabled is a functional no-operation. The ECN gives no completion code for
  // this case, so only a defined code is required. Runs last: re-enabling the
  // port needs a port reset and DEV1 re-enumeration.
  protected task run_disabled_port_case();
    usb_lpm_hub_port_host_seq port_seq;
    logic [31:0] hird_before;
    logic [31:0] rewp_before;
    logic [31:0] value;
    program_lpm_controls(TARGET_PORT2, 4'h0, 1'b0, 1'b1);
    read_field(dev_reg(TARGET_PORT2, "LPM"), "HIRD_HW", hird_before);
    run_port_op(usb_lpm_hub_port_host_seq::DISABLE_PORT, 2, 1'b1);
    check_port_disabled(2, "after ClearPortFeature(PORT_ENABLE)");
    // Snapshot after the disable: the upstream remote-wake term no longer reaches a disabled port.
    read_field(dev_reg(TARGET_PORT2, "DEVCMDSTAT"), "LPM_REWP", rewp_before);
    port_seq = usb_lpm_hub_port_host_seq::type_id::create("port_l1_disabled");
    port_seq.topology = p_sequencer.cfg;
    port_seq.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    port_seq.port_op = usb_lpm_hub_port_host_seq::SET_AND_TEST_L1;
    port_seq.port = 2;
    port_seq.lpm_hird = ~hird_before[3:0];
    port_seq.child_address = 7'(p_sequencer.cfg.device_address + 2);
    port_seq.remote_wake = ~rewp_before[0];
    port_seq.check_status = 1'b0;
    port_seq.start(p_sequencer.host_sequencer);
    if (!(port_seq.observed_status inside {8'h00, 8'h10, 8'h11, 8'h30})) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Disabled port 2: undefined completion code %02h", port_seq.observed_status))
    end
    read_field(dev_reg(TARGET_PORT2, "DEVCMDSTAT"), "LPM_SUS", value);
    if (value != 0) begin
      `uvm_fatal("USB_LPM_RESPONSE", "SetAndTest to disabled port 2 put DEV1 in L1")
    end
    read_field(dev_reg(TARGET_PORT2, "LPM"), "HIRD_HW", value);
    if (value !== hird_before) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("SetAndTest to disabled port 2 changed HIRD_HW %0d -> %0d", hird_before, value))
    end
    check_lpm_rewp(TARGET_PORT2, rewp_before[0], "SetAndTest to disabled port 2");
    check_port_disabled(2, "after SetAndTest");
    `uvm_info("USB_LPM_RESPONSE", $sformatf("Disabled port 2 PASS: no-operation, completion code %02h", port_seq.observed_status), UVM_LOW)
  endtask

  // LPM ECN 4.10.3: SetAndTestPortFeature is a Request Error (STALL, USB 2.0
  // 9.2.7) for a port that does not exist, a feature selector other than
  // PORT_L1, or a wLength other than 1. Both ports are set up to accept L1
  // first, so a wrongly accepted request would be seen in LPM_SUS or HIRD_HW.
  protected task run_invalid_set_and_test();
    localparam bit [3:0] INVALID_HIRD = 4'd5;
    typedef struct {
      bit [3:0] port;
      bit [15:0] selector;
      int unsigned length;
      string cause;
    } invalid_request_t;
    invalid_request_t invalid[$];
    logic [31:0] hird_before[2];
    logic [31:0] value;
    lpm_target_e targets[2] = '{TARGET_PORT1, TARGET_PORT2};
    usb_unsupported_request_host_seq request;

    invalid.push_back('{4'd0, 16'd10, 1, "port 0"});
    invalid.push_back('{4'd3, 16'd10, 1, "port 3 does not exist"});
    invalid.push_back('{4'd1, 16'd9, 1, "feature selector 9"});
    if (check_set_and_test_wlength) begin
      invalid.push_back('{4'd1, 16'd10, 0, "wLength 0"});
      invalid.push_back('{4'd1, 16'd10, 2, "wLength 2"});
    end
    foreach (targets[t]) begin
      program_lpm_controls(targets[t], 4'h0, 1'b0, 1'b1);
      read_field(dev_reg(targets[t], "LPM"), "HIRD_HW", hird_before[t]);
    end
    foreach (invalid[i]) begin
      `uvm_info("USB_LPM_RESPONSE", $sformatf("Invalid SetAndTest %0d (%s): wValue=%0d port=%0d wLength=%0d, expect STALL", i, invalid[i].cause, invalid[i].selector, invalid[i].port, invalid[i].length), UVM_LOW)
      request = usb_unsupported_request_host_seq::type_id::create("invalid_set_and_test");
      request.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
      request.device_address = p_sequencer.cfg.device_address;
      request.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
      request.request_direction = svt_usb_types::DEVICE_TO_HOST;
      request.request_type = svt_usb_types::setup_data_bmrequesttype_type_enum'(2'b01);
      request.request_recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(5'b00011);
      request.unsupported_request = usb_lpm_hub_port_host_seq::SET_AND_TEST;
      request.request_value = invalid[i].selector;
      request.request_index = {1'b0, 7'(p_sequencer.cfg.device_address + 1), INVALID_HIRD, invalid[i].port};
      request.payload_byte_count = invalid[i].length;
      request.start(p_sequencer.host_sequencer);
      if (!request.completed) begin
        `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Invalid SetAndTest %0d did not complete with STALL", i))
      end
      foreach (targets[t]) begin
        read_field(dev_reg(targets[t], "DEVCMDSTAT"), "LPM_SUS", value);
        if (value != 0) begin
          `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Invalid SetAndTest %0d (%s) put %s in L1", i, invalid[i].cause, targets[t].name()))
        end
        read_field(dev_reg(targets[t], "LPM"), "HIRD_HW", value);
        if (value !== hird_before[t]) begin
          `uvm_fatal("USB_LPM_RESPONSE", $sformatf("Invalid SetAndTest %0d (%s) changed %s HIRD_HW %0d -> %0d", i, invalid[i].cause, targets[t].name(), hird_before[t], value))
        end
      end
      `uvm_info("USB_LPM_RESPONSE", $sformatf("Invalid SetAndTest %0d PASS: STALL", i), UVM_LOW)
    end
  endtask

  // LPM token ACK: native L1 entry and host resume (usb_host_resume_host_seq),
  // with the DUT side observed through DEVCMDSTAT.LPM_SUS. In hub mode the
  // upstream L1 reaches both enabled ports, so DEV1 is observed too.
  protected task run_ack_cycle(bit [3:0] hird, bit [6:0] address, bit bremotewake);
    usb_host_resume_host_seq host_sequence;
    uvm_event dut_suspended;
    uvm_event host_ready;
    uvm_event recovery_complete;
    logic [31:0] command;
    logic [31:0] suspend_mask;
    logic [31:0] dev1_suspend_mask;

    suspend_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.LPM_SUS);
    dev1_suspend_mask = field_mask(dev_reg(TARGET_PORT2, "DEVCMDSTAT"), "LPM_SUS");
    dut_suspended = new("dut_suspended");
    host_ready = new("host_ready");
    recovery_complete = new("recovery_complete");
    host_sequence = usb_host_resume_host_seq::type_id::create("host_sequence");
    host_sequence.l1 = 1'b1;
    host_sequence.legacy_lpm_confirmed = legacy_lpm;
    host_sequence.lpm_hird = hird;
    host_sequence.lpm_bremotewake = bremotewake;
    host_sequence.device_address = address;
    host_sequence.link_state_timeout = l1_timeout;
    host_sequence.dut_suspended = dut_suspended;
    host_sequence.host_ready = host_ready;
    host_sequence.recovery_complete = recovery_complete;
    fork
      host_sequence.start(p_sequencer.host_sequencer);
      begin
        poll_csr_bits("DUT L1 entry", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT,
                      suspend_mask, 1'b1, l1_timeout, command, status_poll_interval);
        if (p_sequencer.cfg.hub_enabled) begin
          poll_csr_bits("DEV1 L1 entry", dev_reg(TARGET_PORT2, "DEVCMDSTAT"),
                        dev1_suspend_mask, 1'b1, l1_timeout, command, status_poll_interval);
        end
        dut_suspended.trigger();
        poll_csr_bits("DUT L1 exit", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT,
                      suspend_mask, 1'b0, l1_timeout, command, status_poll_interval);
        if (p_sequencer.cfg.hub_enabled) begin
          poll_csr_bits("DEV1 L1 exit", dev_reg(TARGET_PORT2, "DEVCMDSTAT"),
                        dev1_suspend_mask, 1'b0, l1_timeout, command, status_poll_interval);
        end
        host_ready.wait_on();
        recovery_complete.trigger();
      end
    join
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_LPM_RESPONSE", $sformatf("HIRD=%0d L1 host cycle incomplete", hird))
    end
  endtask
endclass
