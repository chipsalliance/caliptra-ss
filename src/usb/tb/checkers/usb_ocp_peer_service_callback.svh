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

// Wire and firmware evidence for one selected native DEV1 control.
class usb_ocp_peer_service_callback extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_ocp_peer_service_callback)
  localparam time RETRY_TARGET_PS = 1_500_000;
  // Compare the two runs' interval_ps values at this same tolerance, not twice it.
  localparam time SOP_TOLERANCE_PS = 2084; // One nominal HS bit, rounded up.
  localparam time HS_RX_TX_MIN_PS = 16667; // USB 2.0 7.1.18.2: eight HS bits.
  localparam realtime HS_BIT = 1us / 480.0;
  localparam int unsigned HS_TOKEN_BITS = 64; // 32 SYNC + 8 PID + 16 token + 8 EOP.
  // Observed SVT HS UTMI behavior: the requested gap excludes the 8-bit EOP.
  // The measured interval checks this offset; it is not a spec timing value.
  localparam int unsigned VIP_IPD_EOP_BITS = 8;
  // USB 2.0 9.3 and 9.4.2, packed in order of transmission (byte 0 at LSB).
  localparam logic [63:0] GET_CONFIGURATION_BYTES = 64'h0001_0000_0000_0880;
  // USB 2.0 8.3.5.2: force 3e32 on attempt 2 instead of A's valid c43f.
  localparam logic [15:0] GET_CONFIGURATION_CRC16 = 16'hc43f;
  localparam logic [15:0] BADCRC_VALUE = 16'h3e32;
  typedef enum {WAIT_SETUP, SETUP_EOP, WAIT_DATA0, DATA0_EOP, WAIT_REPLY, REPLY_EOP,
                ACK_ANCHOR, WAIT_SILENCE, WIRE_DONE} wire_state_e;
  wire_state_e wire_state = WAIT_SETUP;
  string mode;
  svt_usb_status link_status;
  logic [6:0] address = 0;
  int unsigned native_id = 0;
  int native_xact;
  int unsigned native_attempt = 0, wire_attempt = 0;
  time sop_ps[3] = '{default:0}, data_eop_ps[3] = '{default:0}, ack_eop_ps[3] = '{default:0};
  time token_eop_ps[3];
  time anchor_ps = 0;
  bit badcrc_injected, badcrc_timeout_seen, badcrc_predictor_seen;
  bit badcrc_pending_sram_checked, badcrc_final_sram_checked;

  // Index 0 is INTSTAT.EP0OUT; index 1 is DEVCMDSTAT.SETUP.
  time issue_ps[2], clear_ps[2] = '{default:0};
  time clear_read_ps[2] = '{default:0}, held_set_ps[2] = '{default:0}, fresh_read_ps[2] = '{default:0};
  time clear_lost_ps[2] = '{default:0};
  int unsigned clears[2] = '{default:0};
  bit w1c_busy[2];
  bit hold_dispatch, hold_lost, service_done, comparison_failed;

  function new(string name = "usb_ocp_peer_service_callback");
    super.new(name);
  endfunction

  function bit ocp_hold_enabled();
    return mode inside {"hold","hold_badcrc"};
  endfunction

  function int unsigned ocp_get_final_attempt();
    return mode == "hold_badcrc" ? 3 : 2;
  endfunction

  function void ocp_configure_selection(logic [6:0] target_address);
    string seed = "<see simulator banner>";
    void'($value$plusargs("ntb_random_seed=%s",seed));
    // Arm before the selected control is submitted, not at the first SOP.
    if (address != 0 || w1c_busy[0] || w1c_busy[1])
      `uvm_fatal("OCP_PEER_SERVICE", "Cannot arm with a DEV1 EP0OUT/SETUP W1C in flight")
    address = target_address;
    `uvm_info("OCP_PEER_TIMING",$sformatf(
      "mode=%s seed=%s addr=%0d target_ps=%0d tolerance_ps=%0d",
      mode,seed,address,RETRY_TARGET_PS,SOP_TOLERANCE_PS),UVM_NONE)
  endfunction

  function void ocp_configure_attempt(int unsigned id, int xact, int unsigned attempt);
    if (attempt != native_attempt + 1 || attempt > ocp_get_final_attempt() ||
        wire_attempt != attempt - 1 ||
        (attempt > 1 && (id != native_id || xact != native_xact)))
      `uvm_fatal("OCP_PEER_WIRE", "Native SETUP attempts did not correlate one-to-one with the wire")
    if (attempt == 3 && (wire_state != WAIT_SILENCE || !badcrc_timeout_seen))
      `uvm_fatal("OCP_PEER_BADCRC", "Clean retry preceded the selected native timeout")
    native_id = id;
    native_xact = xact;
    native_attempt = attempt;
  endfunction

  // SVT's native opposite-source gap is relative to the last link EOP,
  // not the protocol callback. 1500 ns is a modeled SOP target, not a USB minimum.
  function real ocp_get_retry_delay_ps();
    time target_sop_ps, now_ps, eop_offset_ps;
    target_sop_ps = sop_ps[0] + RETRY_TARGET_PS;
    eop_offset_ps = usb_time_ps(VIP_IPD_EOP_BITS * HS_BIT);
    now_ps = usb_time_ps($realtime);
    anchor_ps = time'(link_status.usb_20_ipd_last_packet_end_time);
    if (wire_state != ACK_ANCHOR ||
        link_status.usb_20_ipd_last_packet_direction !== svt_usb_types::PACKET_DIRECTION_RX ||
        anchor_ps <= data_eop_ps[0] || anchor_ps > now_ps ||
        anchor_ps > target_sop_ps - HS_RX_TX_MIN_PS ||
        anchor_ps > target_sop_ps - eop_offset_ps || now_ps >= target_sop_ps)
      `uvm_fatal("OCP_PEER_ANCHOR",$sformatf(
        "%s native=%0d invalid ACK anchor: first_sop_ps=%0d ack_eop_ps=%0d link_end_ps=%0d dir=%s now_ps=%0d",
        mode,native_id,sop_ps[0],ack_eop_ps[0],anchor_ps,
        link_status.usb_20_ipd_last_packet_direction.name(),now_ps))
    `uvm_info("OCP_PEER_ANCHOR",$sformatf(
      "%s native=%0d ack_eop_ps=%0d link_end_ps=%0d requested_gap_ps=%0d",
      mode,native_id,ack_eop_ps[0],anchor_ps,target_sop_ps-anchor_ps-eop_offset_ps),UVM_NONE)
    return real'(target_sop_ps-anchor_ps-eop_offset_ps);
  endfunction

  function void ocp_check_intervening_packet(string direction, svt_usb_packet pkt);
    `uvm_fatal(wire_state == ACK_ANCHOR ? "OCP_PEER_ANCHOR" : "OCP_PEER_WIRE",$sformatf(
      "%s native=%0d attempt=%0d state=%s intervening %s %s addr=%0d ep=%0d at_ps=%0d",
      mode,native_id,wire_attempt,wire_state.name(),direction,pkt.pid_name.name(),
      pkt.device_address,pkt.ept_num,usb_time_ps($realtime)))
  endfunction

  virtual function void usb_20_tx_packet_started(svt_usb_link_monitor link_mon,
                                                 svt_usb_packet pkt);
    if (address == 0 || wire_state == WIRE_DONE) return;
    if (pkt == null) `uvm_fatal("OCP_PEER_WIRE", "Missing link TX packet")
    if (wire_state == WAIT_DATA0 && pkt.pid_name === svt_usb_packet::DATA0) begin
      wire_state = DATA0_EOP;
      return;
    end
    // A periodic SOF neither acknowledges nor retries the bad SETUP.
    if (wire_state == WAIT_SILENCE && pkt.pid_name === svt_usb_packet::SOF) return;
    if (!(wire_state inside {WAIT_SETUP,ACK_ANCHOR,WAIT_SILENCE}) ||
        pkt.pid_name !== svt_usb_packet::SETUP ||
        pkt.device_address !== address || pkt.ept_num !== 0) begin
      if (wire_state != WAIT_SETUP) ocp_check_intervening_packet("TX start",pkt);
      return;
    end
    // Link acceptance consumes the native attempt, but does not timestamp SOP.
    if (native_attempt != wire_attempt + 1 || (wire_attempt == 1 && anchor_ps == 0))
      ocp_check_intervening_packet("unarmed TX start",pkt);
    if (wire_state == WAIT_SILENCE) begin
      if (!badcrc_pending_sram_checked)
        `uvm_fatal("OCP_PEER_BADCRC", "Missing pending SRAM sample before the clean retry")
      `uvm_info("OCP_PEER_BADCRC",$sformatf(
        "native=%0d attempt=2 no DUT response before attempt=3 SETUP",native_id),UVM_NONE)
    end
    wire_attempt++;
    wire_state = SETUP_EOP;
  endfunction

  function void ocp_check_retry_timing_and_service();
    time spacing_ps;
    // Identical SETUP tokens have identical wire lengths, including bit stuffing.
    spacing_ps = token_eop_ps[1] - token_eop_ps[0];
    `uvm_info("OCP_PEER_TIMING",$sformatf(
      "%s native=%0d xact=%0d first_sop_ps=%0d retry_sop_ps=%0d first_token_eop_ps=%0d retry_token_eop_ps=%0d interval_ps=%0d ack_eop_ps=%0d",
      mode,native_id,native_xact,sop_ps[0],sop_ps[1],token_eop_ps[0],token_eop_ps[1],
      spacing_ps,ack_eop_ps[0]),UVM_NONE)
    if (ocp_hold_enabled())
      `uvm_info("OCP_PEER_SERVICE",$sformatf(
        "%s native=%0d setup_set_ps=%0d ep0out_set_ps=%0d hold_lost=%0b",
        mode,native_id,held_set_ps[1],held_set_ps[0],hold_lost),UVM_NONE)
    if (spacing_ps < RETRY_TARGET_PS - SOP_TOLERANCE_PS ||
        spacing_ps > RETRY_TARGET_PS + SOP_TOLERANCE_PS) begin
      comparison_failed = 1;
      `uvm_error("OCP_PEER_TIMING", "Modeled SETUP SOP interval outside the directed tolerance")
    end
    foreach (clears[i]) begin
      if (w1c_busy[i] || (ocp_hold_enabled() ?
          (clears[i] != 0 || held_set_ps[i] == 0 || held_set_ps[i] >= sop_ps[1]) :
          (clears[i] != 1 || clear_read_ps[i] == 0 || clear_read_ps[i] >= sop_ps[1]))) begin
        comparison_failed = 1;
        `uvm_error("OCP_PEER_SERVICE",$sformatf(
          "%s %s missing required pre-retry evidence: clears=%0d W1C_busy=%0b held_ps=%0d clear_ps=%0d readback_ps=%0d",
          mode,ocp_get_bit_name(i),clears[i],w1c_busy[i],held_set_ps[i],clear_ps[i],clear_read_ps[i]))
      end
      if (mode == "fast" && clear_lost_ps[i] != 0 && clear_lost_ps[i] < sop_ps[1]) begin
        comparison_failed = 1;
        `uvm_error("OCP_PEER_SERVICE",$sformatf(
          "%s did not stay clear before retry SOP: read_ps=%0d",ocp_get_bit_name(i),clear_lost_ps[i]))
      end
    end
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    bit expect_badcrc;
    if (address == 0 || wire_state inside {WAIT_SETUP,WIRE_DONE}) return;
    if (pkt == null) `uvm_fatal("OCP_PEER_WIRE", "Missing link TX packet")
    if (wire_state == WAIT_SILENCE && pkt.pid_name === svt_usb_packet::SOF) return;
    if (wire_state == SETUP_EOP) begin
      // USB 2.0 Table 8-1: SETUP PID d has check nibble 2.
      if (pkt.get_pid_name_val() !== svt_usb_packet::SETUP ||
          pkt.get_pid_check_val() !== 4'h2 || pkt.crc5_error_detected(1) ||
          pkt.get_device_address_val() !== address || pkt.get_ept_num_val() !== 0)
        `uvm_fatal("OCP_PEER_WIRE", "Invalid selected SETUP token at EOP")
      token_eop_ps[wire_attempt-1] = usb_time_ps($realtime);
      sop_ps[wire_attempt-1] = token_eop_ps[wire_attempt-1] - usb_time_ps(HS_TOKEN_BITS * HS_BIT);
      if (wire_attempt == 2) ocp_check_retry_timing_and_service();
      wire_state = WAIT_DATA0;
    end else if (wire_state == DATA0_EOP) begin
      expect_badcrc = mode == "hold_badcrc" && wire_attempt == 2;
      if (pkt.get_pid_name_val() !== svt_usb_packet::DATA0 ||
          pkt.get_pid_check_val() !== 4'hc ||
          pkt.crc16_error_detected(1) !== expect_badcrc ||
          pkt.get_payload_byte_count() !== 8 || pkt.payload == null ||
          pkt.payload_offset < 0 || pkt.payload_offset + 8 > pkt.payload.data.size()) begin
        if (expect_badcrc)
          `uvm_fatal("OCP_PEER_BADCRC", "Expected a CRC-bad eight-byte SETUP DATA0 on attempt 2")
        `uvm_fatal("OCP_PEER_WIRE", "Expected a valid eight-byte SETUP DATA0")
      end
      for (int i = 0; i < 8; i++)
        if (pkt.payload.get_byte_val(pkt.payload_offset+i) !== GET_CONFIGURATION_BYTES[8*i+:8])
          `uvm_fatal("OCP_PEER_WIRE",$sformatf(
            "native=%0d attempt=%0d GET_CONFIGURATION DATA0 mismatch at byte %0d",native_id,wire_attempt,i))
      data_eop_ps[wire_attempt-1] = usb_time_ps($realtime);
      if (expect_badcrc) begin
        if (!badcrc_injected || pkt.get_crc16_val(1) !== BADCRC_VALUE)
          `uvm_fatal("OCP_PEER_BADCRC", "Link TX EOP did not report the selected invalid CRC16")
        // USB 2.0 8.5.3 and 8.7.1 Table 8-8: discard and send no handshake.
        wire_state = WAIT_SILENCE;
        `uvm_info("OCP_PEER_BADCRC",$sformatf(
          "native=%0d attempt=2 TX EOP payload=%016h bad_crc16=%04h at_ps=%0d",
          native_id,GET_CONFIGURATION_BYTES,pkt.get_crc16_val(1),data_eop_ps[1]),UVM_NONE)
      end else begin
        if (mode == "hold_badcrc" && pkt.get_crc16_val(1) !== GET_CONFIGURATION_CRC16)
          `uvm_fatal("OCP_PEER_BADCRC", "Clean SETUP DATA0 did not carry the CRC16 of A")
        wire_state = WAIT_REPLY;
      end
    end else ocp_check_intervening_packet("TX EOP",pkt);
  endfunction

  virtual function void usb_20_rx_packet_started(svt_usb_link_monitor link_mon,
                                                 svt_usb_packet pkt);
    if (wire_state == WAIT_SILENCE)
      `uvm_fatal("OCP_PEER_BADCRC", "DUT response SOP after CRC-bad SETUP DATA0")
    if (wire_state == WAIT_REPLY) wire_state = REPLY_EOP;
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;
    logic [3:0] pid_check;
    time eop_ps;
    if (address == 0 || wire_state inside {WAIT_SETUP,WIRE_DONE}) return;
    if (pkt == null) `uvm_fatal("OCP_PEER_WIRE", "Missing link RX packet")
    // The link monitor can report handshake EOP without a usable SOP callback.
    if (!(wire_state inside {WAIT_REPLY,REPLY_EOP})) ocp_check_intervening_packet("RX EOP",pkt);
    // Snapshot scalars on the link callback, never keep the mutable RX descriptor.
    pid = pkt.get_pid_name_val();
    pid_check = pkt.get_pid_check_val();
    eop_ps = usb_time_ps($realtime);
    `uvm_info("OCP_PEER_WIRE",$sformatf(
      "%s native=%0d xact=%0d attempt=%0d sop_ps=%0d valid_DATA0_eop_ps=%0d response=%s check=%h eop_ps=%0d",
      mode,native_id,native_xact,wire_attempt,sop_ps[wire_attempt-1],
      data_eop_ps[wire_attempt-1],pid.name(),pid_check,eop_ps),UVM_NONE)
    wire_state = WIRE_DONE;
    // USB 2.0 5.5.5, 8.4.6.4: valid SETUP requires ACK. Do not release hold
    // or credit a later response on NAK (distinct from a legal IN NAK).
    if (pkt.pid_type !== svt_usb_packet::HANDSHAKE || pid !== svt_usb_packet::ACK ||
        pid_check !== 4'hd || pkt.get_payload_byte_count() !== 0) begin
      `uvm_error("OCP_PEER_WIRE",$sformatf("Expected SETUP ACK, observed %s",pid.name()))
      return;
    end
    if (wire_attempt == ocp_get_final_attempt() && ocp_hold_enabled() &&
        (w1c_busy[0] || w1c_busy[1] ||
        clears[0] != 0 || clears[1] != 0 || hold_lost))
      `uvm_fatal("OCP_PEER_SERVICE", "DEV1 EP0OUT/SETUP not held through retry ACK")
    ack_eop_ps[wire_attempt-1] = eop_ps;
    if (wire_attempt == 1) wire_state = ACK_ANCHOR;
  endfunction

  function void ocp_check_first_ack_before_injection();
    if (wire_state != ACK_ANCHOR || ack_eop_ps[0] == 0)
      `uvm_fatal("OCP_PEER_WIRE", "Host RX mutation would precede the independent wire ACK snapshot")
  endfunction

  function bit ocp_service_active();
    return address != 0 && !service_done;
  endfunction

  function string ocp_get_bit_name(int i);
    return i == 0 ? "EP0OUT" : "SETUP";
  endfunction

  function void ocp_check_csr_sample(int i, time read_start_ps, logic value);
    time now_ps;
    if (!ocp_service_active() || data_eop_ps[0] == 0 || read_start_ps < data_eop_ps[0]) return;
    now_ps = usb_time_ps($realtime);
    if (ocp_hold_enabled() && !hold_dispatch) begin
      time final_ack_ps;
      final_ack_ps = ack_eop_ps[ocp_get_final_attempt()-1];
      if (value === 1'b1) begin
        if (held_set_ps[i] == 0) held_set_ps[i] = now_ps;
        if (final_ack_ps != 0 && read_start_ps > final_ack_ps) fresh_read_ps[i] = now_ps;
      end else if (held_set_ps[i] != 0 && !hold_lost) begin
        hold_lost = 1;
        `uvm_error("OCP_PEER_SERVICE",$sformatf(
          "Hold lost %s (value=%b) on read at_ps=%0d",ocp_get_bit_name(i),value,now_ps))
      end
    end else if (mode == "fast" && sop_ps[1] == 0 && clears[i] == 1 &&
                 read_start_ps >= clear_ps[i]) begin
      if (value === 1'b0 && clear_read_ps[i] == 0) begin
        clear_read_ps[i] = now_ps;
        `uvm_info("OCP_PEER_SERVICE",$sformatf(
          "fast native=%0d %s clear_readback_ps=%0d",native_id,ocp_get_bit_name(i),now_ps),UVM_NONE)
      end else if (value !== 1'b0 && clear_read_ps[i] != 0 && clear_lost_ps[i] == 0) begin
        // Classify this sample against the wire SOP once the retry token ends.
        clear_lost_ps[i] = read_start_ps;
      end
    end
  endfunction

  function void ocp_check_service_bound();
    time service_window;
    service_window = mode == "hold_badcrc" ? 5ms : 10us;
    if (ocp_service_active() && sop_ps[0] != 0 &&
        usb_time_ps($realtime) - sop_ps[0] >= usb_time_ps(service_window))
      `uvm_fatal("OCP_PEER_SERVICE", "DEV1 SETUP replay/service window expired")
  endfunction

  function bit ocp_check_hold_dispatch(time poll_start_ps, logic setup_set, logic ep0out);
    time final_ack_ps;
    final_ack_ps = ack_eop_ps[ocp_get_final_attempt()-1];
    // Discard the whole pair if the ACK arrived during either read.
    if (final_ack_ps == 0 || poll_start_ps <= final_ack_ps) return 0;
    if (hold_lost || setup_set !== 1'b1 || ep0out !== 1'b1 ||
        fresh_read_ps[0] < poll_start_ps || fresh_read_ps[1] < poll_start_ps)
      `uvm_fatal("OCP_PEER_SERVICE", "Fresh post-ACK reads did not show both held bits")
    hold_dispatch = 1;
    `uvm_info("OCP_PEER_SERVICE",$sformatf(
      "%s native=%0d retry_ack_eop_ps=%0d fresh_setup_ps=%0d fresh_ep0out_ps=%0d",
      mode,native_id,final_ack_ps,fresh_read_ps[1],fresh_read_ps[0]),UVM_NONE)
    return 1;
  endfunction

  function void ocp_check_w1c_issue(int i);
    int data_attempt;
    if (w1c_busy[i] || (ocp_service_active() && ocp_hold_enabled() && !hold_dispatch))
      `uvm_fatal("OCP_PEER_SERVICE",$sformatf("Blocked DEV1 %s W1C at issue",ocp_get_bit_name(i)))
    issue_ps[i] = usb_time_ps($realtime);
    if (ocp_service_active()) begin
      data_attempt = ocp_hold_enabled() ? ocp_get_final_attempt()-1 : clears[i];
      if (data_attempt >= ocp_get_final_attempt() || (ocp_hold_enabled() && clears[i] != 0) ||
          data_eop_ps[data_attempt] == 0 || issue_ps[i] < data_eop_ps[data_attempt])
        `uvm_fatal("OCP_PEER_SERVICE",$sformatf(
          "%s W1C was not for the selected DATA0",ocp_get_bit_name(i)))
    end
    w1c_busy[i] = 1;
  endfunction

  function void ocp_check_w1c_completion(int i);
    int unsigned expected_clears;
    w1c_busy[i] = 0;
    if (!ocp_service_active()) return;
    expected_clears = ocp_hold_enabled() ? 1 : 2;
    clears[i]++;
    clear_ps[i] = usb_time_ps($realtime);
    `uvm_info("OCP_PEER_SERVICE",$sformatf(
      "%s native=%0d %s W1C #%0d issue_ps=%0d complete_ps=%0d",
      mode,native_id,ocp_get_bit_name(i),clears[i],issue_ps[i],clear_ps[i]),UVM_NONE)
    service_done = (clears[0] == expected_clears && clears[1] == expected_clears);
  endfunction

  function void ocp_check_setup_words(logic [31:0] word0, logic [31:0] word1,
                                     bit before_clean_retry = 0);
    if (before_clean_retry && (wire_state != WAIT_SILENCE || hold_dispatch))
      `uvm_fatal("OCP_PEER_BADCRC", "Pending SRAM read did not finish before the clean retry")
    if ({word1,word0} !== GET_CONFIGURATION_BYTES) begin
      if (mode == "hold_badcrc")
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "DEV1 SETUP SRAM did not contain A: before_clean_retry=%0b word0=%08h word1=%08h",
          before_clean_retry,word0,word1))
      `uvm_fatal("OCP_PEER_SERVICE", "DEV1 SETUP SRAM did not contain the selected request")
    end
    if (mode == "hold_badcrc") begin
      if (before_clean_retry) badcrc_pending_sram_checked = 1;
      else badcrc_final_sram_checked = 1;
      `uvm_info("OCP_PEER_BADCRC",$sformatf(
        "native=%0d SRAM=A before_clean_retry=%0b word0=%08h word1=%08h",
        native_id,before_clean_retry,word0,word1),UVM_NONE)
    end
  endfunction

  function void ocp_check_paired_service();
    if (wire_attempt != ocp_get_final_attempt() || ack_eop_ps[ocp_get_final_attempt()-1] == 0 ||
        !service_done || comparison_failed || hold_lost)
      `uvm_fatal("OCP_PEER_SERVICE", "Missing valid paired SETUP, timing, or DEV1 service evidence")
    if (mode == "hold_badcrc" && (!badcrc_injected || !badcrc_timeout_seen ||
        !badcrc_predictor_seen || !badcrc_pending_sram_checked || !badcrc_final_sram_checked))
      `uvm_fatal("OCP_PEER_BADCRC", "Missing selected injection, timeout, discard, or SRAM evidence")
  endfunction
endclass
