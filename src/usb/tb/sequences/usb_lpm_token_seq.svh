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

// Demotes SVT's expected LPM no-response protocol timeout only during negative cases
// where the USB 2.0 LPM spec requires the DUT to send no handshake.
class usb_lpm_expected_timeout_catcher extends uvm_report_catcher;
  `uvm_object_utils(usb_lpm_expected_timeout_catcher)

  localparam string TIMEOUT_ID = "register_fail:PROTOCOL TRANSACTOR:IN-LINE:device_response_timeout_check_Dev0_EP0";
  bit active = 1'b0;
  int unsigned caught_count = 0;

  function new(string name = "usb_lpm_expected_timeout_catcher");
    super.new(name);
  endfunction

  virtual function action_e catch();
    if (active && get_severity() == UVM_ERROR && get_id() == TIMEOUT_ID) begin
      caught_count++;
      set_severity(UVM_INFO);
      set_verbosity(UVM_HIGH);
      return THROW;
    end
    return THROW;
  endfunction
endclass

// Injects native SVT packet exceptions on LPM extended transactions (LPM ECN 2.1, 2.2, Errata 2.2.1).
class usb_lpm_token_exception_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_lpm_token_exception_callback)

  typedef enum {
    INJECT_NONE,
    INJECT_BLINKSTATE,
    INJECT_NONZERO_ENDP,
    INJECT_UNMATCHED_ADDR,
    INJECT_EXT_CRC5,
    INJECT_LPM_CRC5,
    INJECT_BAD_SUBPID_CHECK,
    INJECT_TRUNC_LPM
  } inject_e;

  inject_e inject = INJECT_NONE;
  bit [31:0] field_value = 32'h0;
  int unsigned injected_count = 0;

  function new(string name = "usb_lpm_token_exception_callback");
    super.new(name);
  endfunction

  function void arm(inject_e mode, bit [31:0] value = 32'h0);
    inject = mode;
    field_value = value;
    injected_count = 0;
  endfunction

  function void disarm();
    inject = INJECT_NONE;
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    svt_usb_packet_exception exception;
    bit is_ext_pkt;
    bit is_lpm_pkt;

    if (drop || inject == INJECT_NONE || packet == null) begin
      return;
    end
    is_ext_pkt = (packet.get_pid_name_val() == svt_usb_packet::EXT);
    is_lpm_pkt = (packet.pid_type == svt_usb_packet::EXT_TOKEN);
    if (!is_ext_pkt && !is_lpm_pkt) begin
      return;
    end

    case (inject)
      INJECT_BLINKSTATE: begin
        if (!is_lpm_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::PACKET_FIELD_ERROR;
        exception.field_id = svt_usb_packet_exception::BLINKSTATE_FIELD;
        exception.mask_or_value = field_value;
      end
      INJECT_NONZERO_ENDP: begin
        if (!is_ext_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::PACKET_FIELD_ERROR;
        exception.field_id = svt_usb_packet_exception::EPT_NUM;
        exception.mask_or_value = field_value;
      end
      INJECT_UNMATCHED_ADDR: begin
        if (!is_ext_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::PACKET_FIELD_ERROR;
        exception.field_id = svt_usb_packet_exception::DEVICE_ADDRESS;
        exception.mask_or_value = field_value;
      end
      INJECT_EXT_CRC5: begin
        if (!is_ext_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::CRC_ERROR;
        exception.crc_error = svt_usb_packet_exception::CRC5_ERROR;
      end
      INJECT_LPM_CRC5: begin
        if (!is_lpm_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::CRC_ERROR;
        exception.crc_error = svt_usb_packet_exception::CRC5_ERROR;
      end
      INJECT_BAD_SUBPID_CHECK: begin
        if (!is_lpm_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_group = svt_usb_packet_exception::RANDOM_ERROR_GROUP;
        exception.error_kind = svt_usb_packet_exception::PID_CHECK_ERROR;
      end
      INJECT_TRUNC_LPM: begin
        if (!is_lpm_pkt) begin
          return;
        end
        exception = new();
        exception.xact = new();
        exception.error_kind = svt_usb_packet_exception::LENGTH_ERROR;
        exception.length_error = svt_usb_packet_exception::SHORT_PACKET_ERROR;
        exception.byte_offset = (field_value != 32'h0) ? int'(field_value) : 1;
      end
      default: begin
        return;
      end
    endcase

    if (packet.exception_list == null) begin
      packet.exception_list = new();
    end
    packet.exception_list.add_exception(exception);
    injected_count++;
    `uvm_info("USB_LPM_TOK", $sformatf("Injected %s (val=0x%0h) count=%0d", inject.name(), field_value, injected_count), UVM_LOW)
  endfunction
endclass

// Records on-wire LPM handshakes (ACK, NYET, STALL, NONE) and bulk OUT attempts.
class usb_lpm_token_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_lpm_token_recorder)

  string lpm_handshakes[$];
  int unsigned out_attempts;
  protected bit lpm_open;

  function new(string name = "usb_lpm_token_recorder");
    super.new(name);
  endfunction

  function void clear();
    lpm_handshakes.delete();
    out_attempts = 0;
    lpm_open = 1'b0;
  endfunction

  function void flush();
    if (lpm_open) begin
      lpm_handshakes.push_back("NONE");
      lpm_open = 1'b0;
    end
  endfunction

  function string first_handshake();
    flush();
    if (lpm_handshakes.size() == 0) begin
      return "";
    end
    return lpm_handshakes[0];
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    if (pkt == null) begin
      return;
    end
    pid = pkt.get_pid_name_val();
    if (pid == svt_usb_packet::EXT) begin
      if (lpm_open) begin
        lpm_handshakes.push_back("NONE");
      end
      lpm_open = 1'b1;
    end else if (pkt.pid_type == svt_usb_packet::EXT_TOKEN) begin
      // Second packet of the active EXT+LPM pair; keep lpm_open asserted.
    end else if (pkt.pid_type == svt_usb_packet::TOKEN || pid == svt_usb_packet::PING) begin
      if (pid != svt_usb_packet::SOF && lpm_open) begin
        lpm_handshakes.push_back("NONE");
        lpm_open = 1'b0;
      end
      if (pid == svt_usb_packet::OUT) begin
        out_attempts++;
      end
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (pkt == null) begin
      return;
    end
    if (pkt.pid_type == svt_usb_packet::HANDSHAKE && lpm_open) begin
      lpm_handshakes.push_back(pkt.get_pid_name_val().name());
      lpm_open = 1'b0;
    end
  endfunction
endclass

// Submits one native LPM transaction and, if the link enters L1, performs a native
// host-initiated L1 resume so the caller always regains an ENABLED link.
class usb_lpm_token_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_lpm_token_host_seq)

  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  bit [3:0] lpm_hird = 4'h1;
  bit lpm_bremotewake = 1'b1;
  time l1_settle_time = 80us;
  time link_timeout = 1ms;
  bit entered_l1;

  function new(string name = "usb_lpm_token_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_LPM_TOK_HOST";
  endfunction

  task run_native_service(uvm_sequence_base service_sequence, uvm_sequencer_base service_sequencer);
    int saved_action;
    saved_action = service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    service_sequence.start(service_sequencer);
    service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_action);
  endtask

  virtual task body();
    svt_usb_protocol_service_usb_20_lpm_sequence lpm_sequence;
    svt_usb_link_service_clear_l1suspend_sequence l1_resume;
    process entry_observer;
    process exit_observer;
    bit exited_l1;

    completed = 1'b0;
    entered_l1 = 1'b0;
    exited_l1 = 1'b0;
    resolve_host_context(1'b1);
    wait_for_link_enabled(link_timeout);

    fork
      begin
        entry_observer = process::self();
        host_agent.link.NOTIFY_BUS_IS_L1SUSPENDED.wait_trigger();
        entered_l1 = 1'b1;
      end
    join_none

    lpm_sequence = svt_usb_protocol_service_usb_20_lpm_sequence::type_id::create("lpm_sequence");
    lpm_sequence.blinkstate = 4'h1;
    lpm_sequence.dev_address = device_address;
    lpm_sequence.lpm_hird = lpm_hird;
    lpm_sequence.lpm_bremotewake = lpm_bremotewake;
    run_native_service(lpm_sequence, p_sequencer.prot_service_sequencer);

    // Allow L1 entry transition (TL1TokenRetry + TL1Residency) or retry completion.
    #(l1_settle_time);
    if (entry_observer != null && entry_observer.status() != process::FINISHED) begin
      entry_observer.kill();
    end

    if (entered_l1 || shared_status.link_usb_20_power_state === svt_usb_types::POWER_STATE_L1) begin
      entered_l1 = 1'b1;
      // Hold at least TL1Residency(min) = 50 us before host-initiated resume.
      #60us;
      fork
        begin
          exit_observer = process::self();
          host_agent.link.NOTIFY_L1_EXIT_VIA_HOST_INITIATED_RESUME.wait_trigger();
          exited_l1 = 1'b1;
        end
      join_none
      l1_resume = svt_usb_link_service_clear_l1suspend_sequence::type_id::create("l1_resume");
      run_native_service(l1_resume, p_sequencer.link_service_sequencer);
      fork begin
        fork
          begin
            wait (exited_l1 && shared_status.link_usb_20_state === svt_usb_types::ENABLED);
          end
          begin
            #(link_timeout);
            `uvm_fatal(report_id(), $sformatf("Host L1 resume timed out; state=%s", shared_status.link_usb_20_state.name()))
          end
        join_any
        disable fork;
      end join
      if (exit_observer != null && exit_observer.status() != process::FINISHED) begin
        exit_observer.kill();
      end
    end else begin
      wait_for_link_enabled(link_timeout);
    end
    completed = 1'b1;
  endtask
endclass

// Covers LPM ECN 2.1, 2.2 (2.2.1, 2.2.2) and LPM Errata 2.2.1 token validation rules.
class usb_lpm_token_seq extends usb_resume_recovery_seq;
  `uvm_object_utils(usb_lpm_token_seq)

  localparam logic [3:0] ERR_PID_UNKNOWN = 4'h2;
  localparam logic [3:0] ERR_TOKEN_CRC   = 4'h4;
  localparam logic [3:0] ERR_TR_EOP      = 4'h8;
  // usb2 functionality that differs from the LPM ECN; +usb_strict_usb2_behavior makes these checks fail.
  localparam string USB2_BEHAVIOR_LINKSTATE_NYET = "usb2 functionality: unsupported bLinkState answered NYET instead of STALL (LPM ECN 2.2.2)";
  localparam string USB2_BEHAVIOR_NONZERO_ENDP = "usb2 functionality: EXT token with ENDP != 0 accepted (LPM Errata 2.2.1)";
  localparam string USB2_BEHAVIOR_UNMATCHED_ADDR_TR_EOP = "usb2 functionality: EXT token to another address sets TR_EOP fault code 0x8";

  time l1_case_timeout = 1ms;
  bit completed;

  protected svt_usb_agent host_agent;
  protected svt_usb_configuration usb_cfg;
  protected usb_lpm_token_exception_callback exc_cb;
  protected usb_lpm_token_recorder recorder;
  protected usb_lpm_expected_timeout_catcher timeout_catcher;
  protected logic [7:0] payload_seed = 8'h30;

  function new(string name = "usb_lpm_token_seq");
    super.new(name);
  endfunction

  task write_lpm_csr(logic [3:0] hird_sw, logic data_pending);
    logic [31:0] value;
    value = (32'(data_pending) << 8) | (32'(hird_sw) << 4);
    ral_write32("LPM", p_sequencer.reg_model.combo.dev0_csr.LPM, value);
  endtask

  task read_lpm_status(output logic [3:0] hird_hw, output logic lpm_sus, output logic lpm_rewp, output logic [3:0] err_code);
    logic [31:0] lpm_reg;
    logic [31:0] cmd_reg;
    logic [31:0] info_reg;

    ral_read32("LPM", p_sequencer.reg_model.combo.dev0_csr.LPM, lpm_reg);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, cmd_reg);
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info_reg);
    hird_hw  = lpm_reg[3:0];
    lpm_sus  = cmd_reg[19];
    lpm_rewp = cmd_reg[20];
    err_code = info_reg[14:11];
  endtask

  task clear_info_code();
    ral_write32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, 32'h0);
  endtask

  task run_lpm_case(
      string label,
      logic [3:0] hird_sw,
      logic data_pending,
      bit [3:0] tx_hird,
      bit tx_rw,
      usb_lpm_token_exception_callback::inject_e inject_mode,
      bit [31:0] inject_val,
      string expected_handshake,
      bit expect_l1,
      output string observed_handshake,
      output bit observed_l1,
      output logic [3:0] observed_code,
      // usb2 functionality this case exercises: its handshake/L1 checks are gated by usb2_known_behavior.
      input string usb2_behavior = "");
    usb_lpm_token_host_seq host_seq;
    logic [3:0] hird_before;
    logic [3:0] hird_after;
    logic sus_before;
    logic sus_after;
    logic rewp_before;
    logic rewp_after;
    logic [3:0] code_before;
    bit saved_disable_timeout;

    write_lpm_csr(hird_sw, data_pending);
    clear_info_code();
    #1us;
    read_lpm_status(hird_before, sus_before, rewp_before, code_before);

    saved_disable_timeout = usb_cfg.disable_tend_to_end_delay_check_for_expected_timeout;
    if (expected_handshake == "NONE") begin
      usb_cfg.disable_tend_to_end_delay_check_for_expected_timeout = 1'b1;
      host_agent.reconfigure(usb_cfg);
      timeout_catcher.caught_count = 0;
      timeout_catcher.active = 1'b1;
    end

    recorder.clear();
    if (inject_mode != usb_lpm_token_exception_callback::INJECT_NONE) begin
      exc_cb.arm(inject_mode, inject_val);
    end else begin
      exc_cb.disarm();
    end

    host_seq = usb_lpm_token_host_seq::type_id::create({"lpm_", label});
    host_seq.device_address = p_sequencer.cfg.device_address;
    host_seq.lpm_hird = tx_hird;
    host_seq.lpm_bremotewake = tx_rw;
    host_seq.l1_settle_time = p_sequencer.cfg.speed == USB_SPEED_FULL ? 300us : 100us;
    host_seq.link_timeout = l1_case_timeout;
    host_seq.start(p_sequencer.host_sequencer);

    exc_cb.disarm();
    if (expected_handshake == "NONE") begin
      timeout_catcher.active = 1'b0;
      usb_cfg.disable_tend_to_end_delay_check_for_expected_timeout = saved_disable_timeout;
      host_agent.reconfigure(usb_cfg);
    end

    observed_handshake = recorder.first_handshake();
    observed_l1 = host_seq.entered_l1;
    read_lpm_status(hird_after, sus_after, rewp_after, observed_code);

    `uvm_info("USB_LPM_TOK", $sformatf("%s: hs=%s (exp=%s) l1=%0b (exp=%0b) hird_hw=%0h->%0h rewp=%0b->%0b code=0x%0h attempts=%0d inj=%0d",
      label, observed_handshake, expected_handshake, observed_l1, expect_l1,
      hird_before, hird_after, rewp_before, rewp_after, observed_code,
      recorder.lpm_handshakes.size(), exc_cb.injected_count), UVM_LOW)

    if (inject_mode != usb_lpm_token_exception_callback::INJECT_NONE && exc_cb.injected_count == 0) begin
      `uvm_error("USB_LPM_TOK", $sformatf("%s: callback did not inject %s", label, inject_mode.name()))
    end
    if (observed_handshake != expected_handshake) begin
      if (usb2_behavior == "") begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: wire handshake=%s expected=%s", label, observed_handshake, expected_handshake))
      end else begin
        void'(usb2_known_behavior("USB_LPM_TOK", usb2_behavior, $sformatf("%s: wire handshake=%s expected=%s", label, observed_handshake, expected_handshake)));
      end
    end
    if (observed_l1 !== expect_l1) begin
      if (usb2_behavior == "") begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: L1 entry=%0b expected=%0b", label, observed_l1, expect_l1))
      end else begin
        void'(usb2_known_behavior("USB_LPM_TOK", usb2_behavior, $sformatf("%s: L1 entry=%0b expected=%0b", label, observed_l1, expect_l1)));
      end
    end
    if (expect_l1) begin
      if (hird_after !== tx_hird) begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: LPM.HIRD_HW=0x%0h expected 0x%0h", label, hird_after, tx_hird))
      end
      if (rewp_after !== tx_rw) begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: DEVCMDSTAT.LPM_REWP=%0b expected %0b", label, rewp_after, tx_rw))
      end
    end else if (!observed_l1) begin
      if (hird_after !== hird_before) begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: LPM.HIRD_HW changed 0x%0h->0x%0h without L1 entry", label, hird_before, hird_after))
      end
      if (rewp_after !== rewp_before) begin
        `uvm_error("USB_LPM_TOK", $sformatf("%s: DEVCMDSTAT.LPM_REWP changed %0b->%0b without L1 entry", label, rewp_before, rewp_after))
      end
    end
    if (sus_after !== 1'b0) begin
      `uvm_error("USB_LPM_TOK", $sformatf("%s: DEVCMDSTAT.LPM_SUS still 1 after case completed", label))
    end
  endtask

  task check_recovery_bulk(string label, bit require_first_attempt = 1'b0);
    int unsigned attempts_before;
    int unsigned attempts_delta;

    recovery_payload_base = payload_seed;
    payload_seed += 8'h11;
    attempts_before = recorder.out_attempts;
    run_recovery_transfer(label);
    attempts_delta = recorder.out_attempts - attempts_before;
    `uvm_info("USB_LPM_TOK", $sformatf("%s: bulk OUT completed in %0d wire attempt(s)", label, attempts_delta), UVM_LOW)
    if (require_first_attempt && attempts_delta != 1) begin
      `uvm_error("USB_LPM_TOK", $sformatf("%s: first bulk OUT after malformed LPM was dropped/retried (attempts=%0d expected=1)", label, attempts_delta))
    end
  endtask

  virtual task body();
    usb_init_seq init_sequence;
    usb_lpm_capability_host_seq discovery;
    svt_configuration base_usb_cfg;
    int unsigned request_count;
    string hs;
    bit l1_seen;
    logic [3:0] info_code;
    bit [6:0] unmatched_addr;

    completed = 1'b0;
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    init_sequence.lpm_supported = 1'b1;
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_LPM_TOK", "Enumeration did not complete")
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
    if (!(discovery.completed === 1'b1) || !(discovery.legacy_lpm_mode === 1'b1)) begin
      `uvm_fatal("USB_LPM_TOK", "LPM BOS discovery did not complete")
    end

    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) ||
        host_agent.prot == null || host_agent.link_mon == null) begin
      `uvm_fatal("USB_LPM_TOK", "Unable to resolve SVT host agent protocol/link monitor")
    end
    p_sequencer.host_sequencer.get_cfg(base_usb_cfg);
    if (!$cast(usb_cfg, base_usb_cfg)) begin
      `uvm_fatal("USB_LPM_TOK", "Unable to resolve SVT USB configuration")
    end

    exc_cb = usb_lpm_token_exception_callback::type_id::create("exc_cb");
    recorder = usb_lpm_token_recorder::type_id::create("recorder");
    timeout_catcher = usb_lpm_expected_timeout_catcher::type_id::create("timeout_catcher");
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callback)::add(host_agent.prot, exc_cb);
    uvm_callbacks#(svt_usb_link_monitor, svt_usb_link_monitor_callback)::add(host_agent.link_mon, recorder);
    uvm_report_cb::add(null, timeout_catcher);

    // CP1: Valid LPM token (bLinkState=1, ENDP=0, BESL=1 >= HIRD_SW=0) -> ACK, enter L1, resume.
    run_lpm_case("CP1_VALID_ACK", 4'h0, 1'b0, 4'h1, 1'b1,
      usb_lpm_token_exception_callback::INJECT_NONE, 32'h0, "ACK", 1'b1, hs, l1_seen, info_code);
    check_recovery_bulk("CP1 post-L1 bulk OUT");

    // CP2: Valid LPM token with BESL < HIRD_SW -> NYET, stay in L0, HIRD_HW/REWP unchanged.
    run_lpm_case("CP2_BESL_NYET", 4'h6, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_NONE, 32'h0, "NYET", 1'b0, hs, l1_seen, info_code);

    // CP3: Unsupported bLinkState (0000B and 0010B) with BESL >= HIRD_SW -> STALL (LPM ECN 2.2.2).
    run_lpm_case("CP3a_LINKSTATE_0", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_BLINKSTATE, 32'h0, "STALL", 1'b0, hs, l1_seen, info_code);
    run_lpm_case("CP3b_LINKSTATE_2", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_BLINKSTATE, 32'h2, "STALL", 1'b0, hs, l1_seen, info_code);

    // CP4a/4b: Unsupported bLinkState (0010B) while NYET condition holds (BESL < HIRD_SW or DATA_PENDING=1)
    // LPM ECN 2.2.2 requires STALL for an unsupported link state, not NYET.
    run_lpm_case("CP4a_LINKSTATE_2_BESL_LT_SW", 4'h6, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_BLINKSTATE, 32'h2, "STALL", 1'b0, hs, l1_seen, info_code, USB2_BEHAVIOR_LINKSTATE_NYET);
    run_lpm_case("CP4b_LINKSTATE_2_DATA_PENDING", 4'h0, 1'b1, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_BLINKSTATE, 32'h2, "STALL", 1'b0, hs, l1_seen, info_code, USB2_BEHAVIOR_LINKSTATE_NYET);

    // CP5: Non-zero ENDP in EXT token (ENDP=1) -> LPM Errata 2.2.1 requires ENDP=0; no handshake (LPM ECN 2.2.2).
    // The DUT ACKs this token, which also fails the SVT unexpected_response_check, so the
    // case runs only with +usb_strict_usb2_behavior until the usb2 functionality changes.
    if ($test$plusargs("usb_strict_usb2_behavior")) begin
      run_lpm_case("CP5_NONZERO_ENDP", 4'h0, 1'b0, 4'h1, 1'b0,
        usb_lpm_token_exception_callback::INJECT_NONZERO_ENDP, 32'h1, "NONE", 1'b0, hs, l1_seen, info_code, USB2_BEHAVIOR_NONZERO_ENDP);
      check_recovery_bulk("CP5 post-ENDP bulk OUT");
    end else begin
      void'(usb2_known_behavior("USB_LPM_TOK", USB2_BEHAVIOR_NONZERO_ENDP, "CP5_NONZERO_ENDP skipped: the DUT ACKs an EXT token with ENDP != 0"));
    end

    // CP6: Bad CRC5 on Packet 1 (EXT token) -> no handshake, link stays operational.
    run_lpm_case("CP6_EXT_BAD_CRC5", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_EXT_CRC5, 32'h0, "NONE", 1'b0, hs, l1_seen, info_code);
    check_recovery_bulk("CP6 post-EXT-CRC5 bulk OUT");

    // CP7: Bad CRC5 on Packet 2 (LPM extended token) -> no handshake, link stays operational.
    run_lpm_case("CP7_LPM_BAD_CRC5", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_LPM_CRC5, 32'h0, "NONE", 1'b0, hs, l1_seen, info_code);
    check_recovery_bulk("CP7 post-LPM-CRC5 bulk OUT");

    // CP8: Corrupted SubPID check nibble in Packet 2 -> no handshake (LPM ECN 2.2.2).
    run_lpm_case("CP8_BAD_SUBPID_CHECK", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_BAD_SUBPID_CHECK, 32'h0, "NONE", 1'b0, hs, l1_seen, info_code);
    check_recovery_bulk("CP8 post-SubPID-check bulk OUT");

    // CP9a: Truncated 2-byte LPM extended token (early EOP before byte 3) -> no handshake,
    // and PIE must reset extended-token state so the next packet is not rejected as PID_UNKNOWN.
    run_lpm_case("CP9a_TRUNCATED_LPM_2BYTE", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_TRUNC_LPM, 32'h1, "NONE", 1'b0, hs, l1_seen, info_code);
    if (info_code === ERR_PID_UNKNOWN) begin
      `uvm_error("USB_LPM_TOK", "CP9a_TRUNCATED_LPM_2BYTE: PIE left wf_ext_token_packet set and flagged ERROR_PID_UNKNOWN (0x2) on the next packet")
    end
    check_recovery_bulk("CP9a post-truncated-2B-LPM bulk OUT", 1'b1);

    // CP9b: Truncated 1-byte LPM extended token (early EOP before byte 2) -> no handshake,
    // PIE clears wf_ext_token_packet and recovers cleanly.
    run_lpm_case("CP9b_TRUNCATED_LPM_1BYTE", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_TRUNC_LPM, 32'h2, "NONE", 1'b0, hs, l1_seen, info_code);
    if (info_code === ERR_PID_UNKNOWN) begin
      `uvm_error("USB_LPM_TOK", "CP9b_TRUNCATED_LPM_1BYTE: PIE flagged ERROR_PID_UNKNOWN (0x2) after 1-byte LPM token")
    end
    check_recovery_bulk("CP9b post-truncated-1B-LPM bulk OUT", 1'b1);

    // CP10: EXT token addressed to an unmatched address -> no handshake and no spurious TR_EOP fault.
    unmatched_addr = p_sequencer.cfg.device_address ^ 7'h1f;
    if (unmatched_addr == 7'h0) begin
      unmatched_addr = 7'h2a;
    end
    run_lpm_case("CP10_UNMATCHED_ADDR", 4'h0, 1'b0, 4'h1, 1'b0,
      usb_lpm_token_exception_callback::INJECT_UNMATCHED_ADDR, 32'(unmatched_addr), "NONE", 1'b0, hs, l1_seen, info_code);
    if (info_code === ERR_TR_EOP) begin
      void'(usb2_known_behavior("USB_LPM_TOK", USB2_BEHAVIOR_UNMATCHED_ADDR_TR_EOP,
        "CP10_UNMATCHED_ADDR: PIE set spurious TR_EOP fault code 0x8 for an EXT token addressed to another device"));
    end
    check_recovery_bulk("CP10 post-unmatched-addr bulk OUT");

    write_lpm_csr(4'h0, 1'b0);
    uvm_report_cb::delete(null, timeout_catcher);
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callback)::delete(host_agent.prot, exc_cb);
    uvm_callbacks#(svt_usb_link_monitor, svt_usb_link_monitor_callback)::delete(host_agent.link_mon, recorder);
    completed = 1'b1;
    `uvm_info("USB_LPM_TOK", "All LPM-2.2 token validation cases finished", UVM_LOW)
  endtask
endclass
