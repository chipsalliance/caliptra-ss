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
  // USB 2.0 7.1.18.2: a host separates its own consecutive HS packets by at least 88 bits.
  localparam int unsigned HS_TX_TX_MIN_BITS = 88;
  localparam realtime HS_BIT = 1us / 480.0;
  localparam int unsigned HS_TOKEN_BITS = 64; // 32 SYNC + 8 PID + 16 token + 8 EOP.
  // Observed SVT HS UTMI behavior: the requested gap excludes the 8-bit EOP.
  // Apply the same model on ULPI and check the measured interval independently.
  localparam int unsigned VIP_IPD_EOP_BITS = 8;
  // USB 2.0 9.3 and 9.4.2, packed in order of transmission (byte 0 at LSB).
  localparam logic [63:0] GET_CONFIGURATION_BYTES = 64'h0001_0000_0000_0880;
  localparam logic [7:0] GET_CONFIGURATION_SETUP[8] =
    '{8'h80,8'h08,8'h00,8'h00,8'h00,8'h00,8'h01,8'h00};
  // USB 2.0 8.3.5.2: force 3e32 on attempt 2 instead of the valid SETUP CRC16.
  localparam logic [15:0] GET_CONFIGURATION_CRC16 = 16'hc43f;
  // Vendor control OUT write (bmRequestType=0x40, bRequest=0x5a, wValue=0, wIndex=0, wLength=8).
  localparam logic [7:0] VENDOR_WRITE_BREQUEST = 8'h5a;
  localparam logic [63:0] VENDOR_WRITE_BYTES = 64'h0008_0000_0000_5a40;
  localparam logic [7:0] VENDOR_WRITE_SETUP[8] =
    '{8'h40,VENDOR_WRITE_BREQUEST,8'h00,8'h00,8'h00,8'h00,8'h08,8'h00};
  localparam logic [15:0] VENDOR_WRITE_CRC16 = 16'h0146;
  // Eight fixed OUT payload bytes, each distinct from VENDOR_WRITE_SETUP.
  localparam logic [63:0] VENDOR_WRITE_PAYLOAD = 64'h96a5_c3d2_e1f0_1122;
  // USB 2.0 9.4.3: GET_DESCRIPTOR (Device, 18 bytes) used as SETUP B in replace mode.
  localparam logic [63:0] GET_DESCRIPTOR_BYTES = 64'h0012_0000_0100_0680;
  localparam logic [7:0] GET_DESCRIPTOR_SETUP[8] =
    '{8'h80,8'h06,8'h00,8'h01,8'h00,8'h00,8'h12,8'h00};
  localparam logic [15:0] GET_DESCRIPTOR_CRC16 = 16'hf4e0;
  localparam logic [15:0] BADCRC_VALUE = 16'h3e32;
  // Default modeled firmware hold-release latency for write mode (5 us).
  localparam time DEFAULT_WRITE_RELEASE_DELAY_PS = 5_000_000;
  typedef enum {WAIT_SETUP, SETUP_EOP, WAIT_DATA0, DATA0_EOP, WAIT_REPLY, REPLY_EOP,
                ACK_ANCHOR, WAIT_REPLACE_SETUP, WAIT_SILENCE, WRITE_DATA_STATUS,
                WIRE_DONE} wire_state_e;
  wire_state_e wire_state = WAIT_SETUP;
  string mode;
  string request_mode = "read";
  usb_phy_if_e phy_if;
  time write_release_delay_ps = DEFAULT_WRITE_RELEASE_DELAY_PS;
  svt_usb_status link_status;
  logic [6:0] address = 0;
  int unsigned native_id = 0;
  int native_xact;
  int unsigned replace_native_id = 0;
  int replace_native_xact;
  int unsigned native_attempt = 0, wire_attempt = 0;
  time sop_ps[3] = '{default:0}, data_eop_ps[3] = '{default:0}, ack_eop_ps[3] = '{default:0};
  time token_eop_ps[3];
  time anchor_ps = 0;
  // A microframe SOF may legally separate the first ACK from the retry SETUP.
  bit anchor_sof_seen;
  time anchor_sof_eop_ps = 0;
  // Set when the retry gap is requested relative to the first ACK; the native
  // EOF admission guard then precludes a SOF before that retry.
  bit retry_scheduled;
  time sof_expected_sop_ps = 0;
  bit badcrc_injected, badcrc_timeout_seen, badcrc_predictor_seen;
  bit badcrc_pending_sram_checked, badcrc_final_sram_checked;
  // DUT packet-SRAM port writes to the DEV1 SETUP word. Identical retry bytes
  // make SRAM contents alone blind to a write of the CRC-bad DATA0.
  virtual usb_packet_memory_monitor_if sram_vif;
  logic [31:0] setup_sram_word;
  int unsigned setup_writes_before_first_data, badcrc_setup_writes_before_data;
  bit badcrc_sram_write_checked;
  bit silence_closed, silence_tx_target;
  bit final_sram_checked;

  // Write-mode wire and SRAM evidence after the final SETUP ACK.
  bit write_tx_target, write_data_seen, write_status_data_seen;
  svt_usb_packet::pid_name_enum write_token_pid;
  time write_token_eop_ps = 0;
  int unsigned write_pre_w1c_naks, write_armed_out_naks, write_armed_ping_naks, write_ping_acks;
  bit write_early_accept_seen, write_out_accepted, write_status_acked;
  bit write_out_sram_checked, write_post_setup_sram_checked;
  time write_out_armed_ps = 0;
  time write_out_ack_eop_ps = 0, write_status_ack_eop_ps = 0;

  // Replace-mode wire evidence while SETUP A is pending before SETUP B.
  bit replace_tx_target;
  svt_usb_packet::pid_name_enum replace_token_pid;
  int unsigned replace_a_in_naks;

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

  function logic [63:0] ocp_get_expected_setup_bytes(int unsigned attempt);
    if (request_mode == "write") return VENDOR_WRITE_BYTES;
    if (request_mode == "replace")
      return (attempt == 1) ? GET_CONFIGURATION_BYTES : GET_DESCRIPTOR_BYTES;
    return GET_CONFIGURATION_BYTES;
  endfunction

  function logic [15:0] ocp_get_expected_setup_crc16(int unsigned attempt);
    if (request_mode == "write") return VENDOR_WRITE_CRC16;
    if (request_mode == "replace")
      return (attempt == 1) ? GET_CONFIGURATION_CRC16 : GET_DESCRIPTOR_CRC16;
    return GET_CONFIGURATION_CRC16;
  endfunction

  function string ocp_get_setup_label(int unsigned attempt);
    if (request_mode == "write") return "WRITE";
    if (request_mode == "replace") return (attempt == 1) ? "A" : "B";
    return "A";
  endfunction

  function int unsigned ocp_get_attempt_native_id(int unsigned attempt);
    if (request_mode == "replace" && attempt >= 2) return replace_native_id;
    return native_id;
  endfunction

  function int unsigned ocp_get_final_native_id();
    return ocp_get_attempt_native_id(ocp_get_final_attempt());
  endfunction

  static function void ocp_prepare_write_payload(output logic [7:0] data[$]);
    data.delete();
    for (int i = 0; i < 8; i++)
      data.push_back(VENDOR_WRITE_PAYLOAD[8*i+:8]);
  endfunction

  function void ocp_configure_selection(logic [6:0] target_address);
    string seed = "<see simulator banner>";
    void'($value$plusargs("ntb_random_seed=%s",seed));
    // Arm before the selected control is submitted, not at the first SOP.
    if (address != 0 || w1c_busy[0] || w1c_busy[1])
      `uvm_fatal("OCP_PEER_SERVICE", "Cannot arm with a DEV1 EP0OUT/SETUP W1C in flight")
    address = target_address;
    `uvm_info("OCP_PEER_TIMING",$sformatf(
      {"mode=%s request=%s seed=%s addr=%0d target_ps=%0d tolerance_ps=%0d phy_if=%s ",
       "write_release_delay_ps=%0d ",
       "modeled_token_bits=%0d modeled_token_ps=%0d assumed_ipd_eop_bits=%0d assumed_ipd_eop_ps=%0d"},
      mode,request_mode,seed,address,RETRY_TARGET_PS,SOP_TOLERANCE_PS,phy_if.name(),
      request_mode == "write" ? write_release_delay_ps : 0,
      HS_TOKEN_BITS,usb_time_ps(HS_TOKEN_BITS * HS_BIT),
      VIP_IPD_EOP_BITS,usb_time_ps(VIP_IPD_EOP_BITS * HS_BIT)),UVM_NONE)
  endfunction

  function void ocp_configure_attempt(int unsigned id, int xact, int unsigned attempt);
    if (attempt != native_attempt + 1 || attempt > ocp_get_final_attempt() ||
        wire_attempt != attempt - 1)
      `uvm_fatal("OCP_PEER_WIRE", "Native SETUP attempts did not correlate one-to-one with the wire")
    if (request_mode == "replace") begin
      if (attempt == 1) begin
        native_id = id;
        native_xact = xact;
      end else if (attempt == 2) begin
        if (id == native_id || wire_state != WAIT_REPLACE_SETUP)
          `uvm_fatal("OCP_PEER_REPLACE", "Replacement SETUP B requires a new native transfer while A is pending")
        replace_native_id = id;
        replace_native_xact = xact;
      end else if (attempt == 3) begin
        if (id != replace_native_id || xact != replace_native_xact ||
            wire_state != WAIT_SILENCE || !badcrc_timeout_seen)
          `uvm_fatal("OCP_PEER_BADCRC", "Replacement SETUP B retry lacked bad-CRC timeout or changed identity")
      end
    end else begin
      if (attempt > 1 && (id != native_id || xact != native_xact))
        `uvm_fatal("OCP_PEER_WIRE", "Native SETUP attempts did not correlate one-to-one with the wire")
      if (attempt == 3 && (wire_state != WAIT_SILENCE || !badcrc_timeout_seen))
        `uvm_fatal("OCP_PEER_BADCRC", "Clean retry preceded the selected native timeout")
      native_id = id;
      native_xact = xact;
    end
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
        {"%s native=%0d invalid ACK anchor: first_sop_ps=%0d ack_eop_ps=%0d link_end_ps=%0d dir=%s now_ps=%0d ",
         "target_sop_ps=%0d assumed_ipd_eop_ps=%0d"},
        mode,native_id,sop_ps[0],ack_eop_ps[0],anchor_ps,
        link_status.usb_20_ipd_last_packet_direction.name(),now_ps,target_sop_ps,eop_offset_ps))
    `uvm_info("OCP_PEER_ANCHOR",$sformatf(
      "%s native=%0d ack_eop_ps=%0d link_end_ps=%0d requested_gap_ps=%0d",
      mode,native_id,ack_eop_ps[0],anchor_ps,target_sop_ps-anchor_ps-eop_offset_ps),UVM_NONE)
    retry_scheduled = 1;
    return real'(target_sop_ps-anchor_ps-eop_offset_ps);
  endfunction

  // After an intervening SOF the retry follows a host packet, so the same-source
  // gap applies. Request it explicitly: the retry SOP is then expected at the
  // modeled target, or one minimum host gap after SOF if that is later.
  function real ocp_get_sof_retry_delay_ps();
    time target_sop_ps, eop_offset_ps, min_gap_ps, gap_ps;
    if (wire_state != ACK_ANCHOR || !anchor_sof_seen || anchor_sof_eop_ps == 0)
      `uvm_fatal("OCP_PEER_ANCHOR",$sformatf(
        "%s native=%0d retry after SOF lacks a completed SOF anchor: sof_eop_ps=%0d",
        mode,native_id,anchor_sof_eop_ps))
    target_sop_ps = sop_ps[0] + RETRY_TARGET_PS;
    eop_offset_ps = usb_time_ps(VIP_IPD_EOP_BITS * HS_BIT);
    min_gap_ps = usb_time_ps(HS_TX_TX_MIN_BITS * HS_BIT);
    anchor_ps = anchor_sof_eop_ps;
    if (anchor_sof_eop_ps + eop_offset_ps + min_gap_ps >= target_sop_ps) gap_ps = min_gap_ps;
    else gap_ps = target_sop_ps - anchor_sof_eop_ps - eop_offset_ps;
    sof_expected_sop_ps = anchor_sof_eop_ps + eop_offset_ps + gap_ps;
    retry_scheduled = 1;
    `uvm_info("OCP_PEER_ANCHOR",$sformatf(
      "%s native=%0d sof_eop_ps=%0d requested_same_source_gap_ps=%0d expected_retry_sop_ps=%0d",
      mode,native_id,anchor_sof_eop_ps,gap_ps,sof_expected_sop_ps),UVM_NONE)
    return real'(gap_ps);
  endfunction

  function void ocp_check_intervening_packet(string direction, svt_usb_packet pkt);
    `uvm_fatal(wire_state == ACK_ANCHOR ? "OCP_PEER_ANCHOR" : "OCP_PEER_WIRE",$sformatf(
      "%s native=%0d attempt=%0d state=%s intervening %s %s addr=%0d ep=%0d at_ps=%0d",
      mode,native_id,wire_attempt,wire_state.name(),direction,pkt.pid_name.name(),
      pkt.device_address,pkt.ept_num,usb_time_ps($realtime)))
  endfunction

  // Snapshot SETUP-word writes as each selected DATA0 starts on the wire, so a
  // write made while the CRC-bad packet is still being received is not absorbed
  // into the baseline. The first SETUP must already have been written.
  function void ocp_check_badcrc_sram_baseline();
    int unsigned writes;
    if (sram_vif == null)
      `uvm_fatal("OCP_PEER_BADCRC", "Missing DEV1 packet-SRAM write monitor")
    writes = sram_vif.get_write_count(setup_sram_word);
    if (wire_attempt == 1) begin
      setup_writes_before_first_data = writes;
    end else if (wire_attempt == 2) begin
      if (writes <= setup_writes_before_first_data)
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "First SETUP was not written to DEV1 SETUP SRAM word 0x%0h before the CRC-bad DATA0 started: before_first=%0d now=%0d",
          setup_sram_word,setup_writes_before_first_data,writes))
      badcrc_setup_writes_before_data = writes;
    end
  endfunction

  function bit ocp_check_is_transaction_token(svt_usb_packet pkt);
    // PING opens a transaction despite its Special PID (USB 2.0 Table 8-1).
    return (pkt.pid_type == svt_usb_packet::TOKEN && pkt.pid_name !== svt_usb_packet::SOF) ||
           (pkt.pid_type == svt_usb_packet::SPECIAL && pkt.pid_name === svt_usb_packet::PING);
  endfunction

  virtual function void usb_20_tx_packet_started(svt_usb_link_monitor link_mon,
                                                 svt_usb_packet pkt);
    if (address == 0 || wire_state == WIRE_DONE) return;
    if (pkt == null) `uvm_fatal("OCP_PEER_WIRE", "Missing link TX packet")
    if (wire_state == WRITE_DATA_STATUS) return;
    if (wire_state == WAIT_DATA0 && pkt.pid_name === svt_usb_packet::DATA0) begin
      if (mode == "hold_badcrc") ocp_check_badcrc_sram_baseline();
      wire_state = DATA0_EOP;
      return;
    end
    // USB 2.0 8.4.3.1: the host issues SOF every microframe, so one may separate
    // the first ACK from the retry. It neither answers nor replaces the SETUP.
    if (wire_state == ACK_ANCHOR && pkt.pid_name === svt_usb_packet::SOF) begin
      if (anchor_sof_seen)
        `uvm_fatal("OCP_PEER_ANCHOR", "More than one SOF between the first ACK and the retry SETUP")
      // A retry admitted before EOF fits ahead of the SOF, so this would make
      // its requested gap meaningless.
      if (retry_scheduled)
        `uvm_fatal("OCP_PEER_ANCHOR", "SOF preceded a retry SETUP already scheduled from the first ACK")
      anchor_sof_seen = 1;
      return;
    end
    if (wire_state == WAIT_SILENCE) begin
      // Only a non-SOF host packet ends response attribution to the bad DATA0.
      if (pkt.pid_name === svt_usb_packet::SOF) return;
      silence_closed = 1;
      if (ocp_check_is_transaction_token(pkt))
        silence_tx_target = (pkt.device_address === address && pkt.ept_num === 0);
      if (!silence_tx_target) return;
    end
    if (wire_state == WAIT_REPLACE_SETUP &&
        !(pkt.pid_name === svt_usb_packet::SETUP &&
          pkt.device_address === address && pkt.ept_num === 0))
      return;
    if (!(wire_state inside {WAIT_SETUP,ACK_ANCHOR,WAIT_REPLACE_SETUP,WAIT_SILENCE}) ||
        pkt.pid_name !== svt_usb_packet::SETUP ||
        pkt.device_address !== address || pkt.ept_num !== 0) begin
      if (wire_state != WAIT_SETUP) ocp_check_intervening_packet("TX start",pkt);
      return;
    end
    // Link acceptance consumes the native attempt, but does not timestamp SOP.
    if (native_attempt != wire_attempt + 1 ||
        (wire_attempt == 1 && request_mode != "replace" && anchor_ps == 0))
      ocp_check_intervening_packet("unarmed TX start",pkt);
    if (wire_state == WAIT_SILENCE) begin
      if (!badcrc_pending_sram_checked)
        `uvm_fatal("OCP_PEER_BADCRC", "Missing pending SRAM sample before the clean retry")
      // USB 2.0 8.5.3: the CRC-bad DATA0 is ignored, so it must not reach packet SRAM.
      if (sram_vif.get_write_count(setup_sram_word) != badcrc_setup_writes_before_data)
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "DUT wrote DEV1 SETUP SRAM word 0x%0h for the CRC-bad DATA0: writes_before_data=%0d now=%0d",
          setup_sram_word,badcrc_setup_writes_before_data,sram_vif.get_write_count(setup_sram_word)))
      `uvm_info("OCP_PEER_BADCRC",$sformatf(
        "native=%0d request=%s attempt=2 no DUT response to CRC-bad SETUP",
        ocp_get_attempt_native_id(2),request_mode),UVM_NONE)
    end
    wire_attempt++;
    wire_state = SETUP_EOP;
  endfunction

  function void ocp_check_retry_timing_and_service();
    time spacing_ps;
    // Identical SETUP tokens have identical wire lengths, including bit stuffing.
    spacing_ps = token_eop_ps[1] - token_eop_ps[0];
    `uvm_info("OCP_PEER_TIMING",$sformatf(
      "%s request=%s native=%0d xact=%0d first_sop_ps=%0d retry_sop_ps=%0d first_token_eop_ps=%0d retry_token_eop_ps=%0d interval_ps=%0d ack_eop_ps=%0d",
      mode,request_mode,ocp_get_attempt_native_id(2),
      request_mode == "replace" ? replace_native_xact : native_xact,
      sop_ps[0],sop_ps[1],token_eop_ps[0],token_eop_ps[1],
      spacing_ps,ack_eop_ps[0]),UVM_NONE)
    if (ocp_hold_enabled())
      `uvm_info("OCP_PEER_SERVICE",$sformatf(
        "%s request=%s native=%0d setup_set_ps=%0d ep0out_set_ps=%0d hold_lost=%0b",
        mode,request_mode,ocp_get_attempt_native_id(2),held_set_ps[1],held_set_ps[0],hold_lost),UVM_NONE)
    if (request_mode == "replace") begin
      if (spacing_ps == 0 || sop_ps[1] <= ack_eop_ps[0]) begin
        comparison_failed = 1;
        `uvm_error("OCP_PEER_REPLACE", "Replacement SETUP B did not follow SETUP A ACK")
      end
    end else if (anchor_sof_seen) begin
      // The requested same-source gap fixes the retry SOP after SOF. Allow the
      // one modeled EOP length in either direction, since only the opposite-
      // source gap model was characterized, plus one HS bit.
      if (sof_expected_sop_ps == 0 ||
          sop_ps[1] + usb_time_ps(VIP_IPD_EOP_BITS * HS_BIT) + SOP_TOLERANCE_PS < sof_expected_sop_ps ||
          sop_ps[1] > sof_expected_sop_ps + usb_time_ps(VIP_IPD_EOP_BITS * HS_BIT) + SOP_TOLERANCE_PS) begin
        comparison_failed = 1;
        `uvm_error("OCP_PEER_TIMING",$sformatf(
          "Retry after SOF outside its requested slot: phy_if=%s retry_sop_ps=%0d expected_sop_ps=%0d sof_eop_ps=%0d interval_ps=%0d",
          phy_if.name(),sop_ps[1],sof_expected_sop_ps,anchor_sof_eop_ps,spacing_ps))
      end else
        `uvm_info("OCP_PEER_TIMING",$sformatf(
          "%s request=%s native=%0d retry followed SOF eop_ps=%0d retry_sop_ps=%0d expected_sop_ps=%0d interval_ps=%0d",
          mode,request_mode,native_id,anchor_sof_eop_ps,sop_ps[1],sof_expected_sop_ps,spacing_ps),UVM_NONE)
    end else if (spacing_ps < RETRY_TARGET_PS - SOP_TOLERANCE_PS ||
        spacing_ps > RETRY_TARGET_PS + SOP_TOLERANCE_PS) begin
      comparison_failed = 1;
      `uvm_error("OCP_PEER_TIMING",$sformatf(
        "Modeled SETUP SOP interval outside the directed tolerance: phy_if=%s interval_ps=%0d target_ps=%0d delta_ps=%0d tolerance_ps=%0d",
        phy_if.name(),spacing_ps,RETRY_TARGET_PS,longint'(spacing_ps)-longint'(RETRY_TARGET_PS),SOP_TOLERANCE_PS))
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

  function void ocp_observe_write_tx_ended(svt_usb_packet pkt);
    if (ocp_check_is_transaction_token(pkt)) begin
      write_tx_target = (pkt.device_address === address && pkt.ept_num === 0);
      write_token_pid = pkt.pid_name;
      write_token_eop_ps = usb_time_ps($realtime);
      write_data_seen = 0;
      write_status_data_seen = 0;
      if (write_tx_target && pkt.pid_name === svt_usb_packet::SETUP)
        `uvm_fatal("OCP_PEER_WRITE", "Unexpected DEV1 SETUP before vendor write STATUS completed")
      // The deferred first OUT must meet an armed endpoint; otherwise an unarmed
      // NAK moves the host to PING and the armed OUT/DATA1 proof cannot occur.
      if (write_tx_target && pkt.pid_name === svt_usb_packet::OUT && clear_ps[1] == 0 &&
          (write_out_armed_ps == 0 || write_token_eop_ps <= write_out_armed_ps))
        `uvm_fatal("OCP_PEER_WRITE",$sformatf(
          "First DEV1 data-stage OUT ended at_ps=%0d before EP0 OUT pre-arm (armed_ps=%0d)",
          write_token_eop_ps,write_out_armed_ps))
      return;
    end
    if (!write_tx_target) return;
    if (pkt.pid_type == svt_usb_packet::DATA) begin
      if (write_token_pid != svt_usb_packet::OUT ||
          pkt.get_pid_name_val() !== svt_usb_packet::DATA1 ||
          pkt.crc16_error_detected(1) || pkt.get_payload_byte_count() !== 8 ||
          pkt.payload == null || pkt.payload_offset < 0 ||
          pkt.payload_offset + 8 > pkt.payload.data.size())
        `uvm_fatal("OCP_PEER_WRITE", "Expected a valid eight-byte DATA1 on DEV1 vendor write OUT")
      for (int i = 0; i < 8; i++)
        if (pkt.payload.get_byte_val(pkt.payload_offset+i) !== VENDOR_WRITE_PAYLOAD[8*i+:8])
          `uvm_fatal("OCP_PEER_WRITE",$sformatf(
            "DEV1 vendor write OUT DATA1 mismatch at byte %0d",i))
      write_data_seen = 1;
    end else if (pkt.pid_type == svt_usb_packet::HANDSHAKE &&
                 write_token_pid == svt_usb_packet::IN && write_status_data_seen &&
                 pkt.get_pid_name_val() === svt_usb_packet::ACK &&
                 pkt.get_pid_check_val() === 4'hd) begin
      if (!write_out_accepted)
        `uvm_fatal("OCP_PEER_WRITE", "Vendor write STATUS ACK preceded OUT data acceptance")
      write_status_acked = 1;
      write_status_ack_eop_ps = usb_time_ps($realtime);
      wire_state = WIRE_DONE;
      `uvm_info("OCP_PEER_WRITE",$sformatf(
        {"native=%0d STATUS ACKed eop_ps=%0d out_ack_eop_ps=%0d setup_w1c_complete_ps=%0d ",
         "armed_ps=%0d pre_w1c_naks=%0d armed_out_naks=%0d armed_ping_naks=%0d ping_acks=%0d"},
        native_id,write_status_ack_eop_ps,write_out_ack_eop_ps,clear_ps[1],write_out_armed_ps,
        write_pre_w1c_naks,write_armed_out_naks,write_armed_ping_naks,write_ping_acks),UVM_NONE)
    end
  endfunction

  // Firmware may program the data-stage OUT descriptor while the selected
  // vendor-write SETUP is still held; this is an SRAM write, never a W1C.
  function bit ocp_check_write_prearm_ready(logic setup_set);
    return request_mode == "write" && ocp_hold_enabled() && ocp_service_active() &&
           !hold_dispatch && write_out_armed_ps == 0 && data_eop_ps[0] != 0 &&
           setup_set === 1'b1;
  endfunction

  function void ocp_record_write_out_arm();
    write_out_armed_ps = usb_time_ps($realtime);
    `uvm_info("OCP_PEER_WRITE",$sformatf(
      "native=%0d EP0 OUT armed_ps=%0d hold_dispatch=%0b",
      native_id,write_out_armed_ps,hold_dispatch),UVM_NONE)
  endfunction

  function void ocp_observe_write_nak();
    if (clear_ps[1] != 0) return;
    write_pre_w1c_naks++;
    // The opener token must follow EP0 OUT arm completion, with no in-flight SETUP clear.
    if (write_out_armed_ps == 0 || write_token_eop_ps <= write_out_armed_ps || w1c_busy[1])
      return;
    // After an OUT NAK a high-speed host returns to PING (USB 2.0 8.5.1.1), so
    // only an armed OUT/DATA1 NAK shows that SETUP gating rejected data.
    if (write_token_pid == svt_usb_packet::OUT) write_armed_out_naks++;
    else write_armed_ping_naks++;
  endfunction

  function void ocp_observe_write_rx_ended(svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;
    time eop_ps;
    if (!write_tx_target) return;
    pid = pkt.get_pid_name_val();
    eop_ps = usb_time_ps($realtime);
    if (write_token_pid == svt_usb_packet::OUT) begin
      if (!write_data_seen)
        `uvm_fatal("OCP_PEER_WRITE", "RX handshake for DEV1 vendor write OUT without DATA1")
      if (pid === svt_usb_packet::NAK) begin
        ocp_observe_write_nak();
      end else if (pid inside {svt_usb_packet::ACK,svt_usb_packet::NYET}) begin
        if (clear_ps[1] == 0 || w1c_busy[1] || eop_ps < clear_ps[1]) begin
          write_early_accept_seen = 1;
          `uvm_error("OCP_PEER_WRITE",$sformatf(
            "Data-stage OUT received %s at_ps=%0d before SETUP W1C completed (clear_ps=%0d busy=%0b)",
            pid.name(),eop_ps,clear_ps[1],w1c_busy[1]))
        end
        write_out_accepted = 1;
        write_out_ack_eop_ps = eop_ps;
        `uvm_info("OCP_PEER_WRITE",$sformatf(
          "native=%0d OUT DATA1 accepted response=%s eop_ps=%0d setup_w1c_complete_ps=%0d pre_w1c_naks=%0d",
          native_id,pid.name(),eop_ps,clear_ps[1],write_pre_w1c_naks),UVM_NONE)
      end else begin
        `uvm_fatal("OCP_PEER_WRITE",$sformatf(
          "Unexpected DUT response %s to DEV1 vendor write OUT",pid.name()))
      end
    end else if (write_token_pid == svt_usb_packet::PING) begin
      if (pid === svt_usb_packet::NAK) begin
        ocp_observe_write_nak();
      end else if (pid === svt_usb_packet::ACK) begin
        if (clear_ps[1] == 0 || w1c_busy[1] || eop_ps < clear_ps[1]) begin
          write_early_accept_seen = 1;
          `uvm_error("OCP_PEER_WRITE",$sformatf(
            "Data-stage PING received ACK at_ps=%0d before SETUP W1C completed (clear_ps=%0d busy=%0b)",
            eop_ps,clear_ps[1],w1c_busy[1]))
        end
        write_ping_acks++;
      end else begin
        `uvm_fatal("OCP_PEER_WRITE",$sformatf(
          "Unexpected DUT response %s to DEV1 vendor write PING",pid.name()))
      end
    end else if (write_token_pid == svt_usb_packet::IN) begin
      if (pid === svt_usb_packet::NAK) return;
      if (pid === svt_usb_packet::DATA1 && pkt.get_payload_byte_count() === 0 &&
          !pkt.crc16_error_detected(1)) begin
        if (!write_out_accepted)
          `uvm_fatal("OCP_PEER_WRITE", "DUT returned STATUS DATA1 ZLP before OUT data stage accepted")
        write_status_data_seen = 1;
      end else begin
        `uvm_fatal("OCP_PEER_WRITE",$sformatf(
          "Unexpected DUT response %s to DEV1 vendor write STATUS IN",pid.name()))
      end
    end
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    bit expect_badcrc;
    logic [63:0] expected_bytes;
    logic [15:0] expected_crc16;
    if (address == 0 || wire_state inside {WAIT_SETUP,WIRE_DONE}) return;
    if (pkt == null) `uvm_fatal("OCP_PEER_WIRE", "Missing link TX packet")
    if (wire_state == WRITE_DATA_STATUS) begin
      ocp_observe_write_tx_ended(pkt);
      return;
    end
    if (wire_state == WAIT_REPLACE_SETUP) begin
      if (ocp_check_is_transaction_token(pkt)) begin
        replace_tx_target = (pkt.device_address === address && pkt.ept_num === 0);
        replace_token_pid = pkt.pid_name;
        if (replace_tx_target && pkt.pid_name !== svt_usb_packet::IN)
          `uvm_fatal("OCP_PEER_REPLACE",$sformatf(
            "Unexpected DEV1 token %s while pending SETUP A awaits SETUP B",pkt.pid_name.name()))
      end
      return;
    end
    if (wire_state == WAIT_SILENCE &&
        (pkt.pid_name === svt_usb_packet::SOF || !silence_tx_target)) return;
    if (wire_state == ACK_ANCHOR && pkt.pid_name === svt_usb_packet::SOF) begin
      anchor_sof_eop_ps = usb_time_ps($realtime);
      `uvm_info("OCP_PEER_ANCHOR",$sformatf(
        "%s native=%0d SOF between first ACK and retry: ack_eop_ps=%0d sof_eop_ps=%0d",
        mode,native_id,ack_eop_ps[0],anchor_sof_eop_ps),UVM_NONE)
      return;
    end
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
      expected_bytes = ocp_get_expected_setup_bytes(wire_attempt);
      expected_crc16 = ocp_get_expected_setup_crc16(wire_attempt);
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
        if (pkt.payload.get_byte_val(pkt.payload_offset+i) !== expected_bytes[8*i+:8])
          `uvm_fatal("OCP_PEER_WIRE",$sformatf(
            "native=%0d request=%s attempt=%0d expected=%s DATA0 mismatch at byte %0d",
            ocp_get_attempt_native_id(wire_attempt),request_mode,wire_attempt,
            ocp_get_setup_label(wire_attempt),i))
      data_eop_ps[wire_attempt-1] = usb_time_ps($realtime);
      if (expect_badcrc) begin
        if (!badcrc_injected || pkt.get_crc16_val(1) !== BADCRC_VALUE)
          `uvm_fatal("OCP_PEER_BADCRC", "Link TX EOP did not report the selected invalid CRC16")
        // USB 2.0 8.5.3 and 8.7.1 Table 8-8: discard and send no handshake.
        silence_closed = 0;
        silence_tx_target = 1;
        wire_state = WAIT_SILENCE;
        `uvm_info("OCP_PEER_BADCRC",$sformatf(
          "native=%0d request=%s attempt=2 TX EOP label=%s payload=%016h bad_crc16=%04h at_ps=%0d",
          ocp_get_attempt_native_id(2),request_mode,ocp_get_setup_label(2),
          expected_bytes,pkt.get_crc16_val(1),data_eop_ps[1]),UVM_NONE)
      end else begin
        if (mode == "hold_badcrc" && pkt.get_crc16_val(1) !== expected_crc16)
          `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
            "Clean SETUP DATA0 did not carry expected CRC16=%04h (actual=%04h)",
            expected_crc16,pkt.get_crc16_val(1)))
        wire_state = WAIT_REPLY;
      end
    end else ocp_check_intervening_packet("TX EOP",pkt);
  endfunction

  virtual function void usb_20_rx_packet_started(svt_usb_link_monitor link_mon,
                                                 svt_usb_packet pkt);
    if (wire_state == WAIT_SILENCE && !silence_closed)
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
    if (wire_state == WRITE_DATA_STATUS) begin
      ocp_observe_write_rx_ended(pkt);
      return;
    end
    if (wire_state == WAIT_REPLACE_SETUP) begin
      if (!replace_tx_target) return;
      pid = pkt.get_pid_name_val();
      if (replace_token_pid == svt_usb_packet::IN && pid === svt_usb_packet::NAK) begin
        replace_a_in_naks++;
        return;
      end
      `uvm_fatal("OCP_PEER_REPLACE",$sformatf(
        "Held SETUP A received %s instead of NAK before SETUP B",pid.name()))
    end
    if (wire_state == WAIT_SILENCE && silence_closed) return;
    // The link monitor can report handshake EOP without a usable SOP callback.
    if (!(wire_state inside {WAIT_REPLY,REPLY_EOP})) ocp_check_intervening_packet("RX EOP",pkt);
    // Snapshot scalars on the link callback, never keep the mutable RX descriptor.
    pid = pkt.get_pid_name_val();
    pid_check = pkt.get_pid_check_val();
    eop_ps = usb_time_ps($realtime);
    `uvm_info("OCP_PEER_WIRE",$sformatf(
      "%s request=%s native=%0d xact=%0d attempt=%0d label=%s sop_ps=%0d valid_DATA0_eop_ps=%0d response=%s check=%h eop_ps=%0d",
      mode,request_mode,ocp_get_attempt_native_id(wire_attempt),
      (request_mode == "replace" && wire_attempt >= 2) ? replace_native_xact : native_xact,
      wire_attempt,ocp_get_setup_label(wire_attempt),sop_ps[wire_attempt-1],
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
    if (wire_attempt == 1)
      wire_state = (request_mode == "replace") ? WAIT_REPLACE_SETUP : ACK_ANCHOR;
    else if (wire_attempt == ocp_get_final_attempt() && request_mode == "write")
      wire_state = WRITE_DATA_STATUS;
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
    time service_window_ps;
    if (mode == "hold_badcrc") service_window_ps = usb_time_ps(5ms);
    else if (request_mode == "write")
      service_window_ps = write_release_delay_ps + usb_time_ps(500us);
    else if (request_mode == "replace") service_window_ps = usb_time_ps(500us);
    else service_window_ps = usb_time_ps(10us);
    if (ocp_service_active() && sop_ps[0] != 0 &&
        usb_time_ps($realtime) - sop_ps[0] >= service_window_ps)
      `uvm_fatal("OCP_PEER_SERVICE", "DEV1 SETUP replay/service window expired")
  endfunction

  function bit ocp_check_hold_dispatch(time poll_start_ps, logic setup_set, logic ep0out);
    time final_ack_ps;
    final_ack_ps = ack_eop_ps[ocp_get_final_attempt()-1];
    // Discard the whole pair if the ACK arrived during either read.
    if (final_ack_ps == 0 || poll_start_ps <= final_ack_ps) return 0;
    // Modeled firmware hold-release latency for write mode so the host OUT
    // data stage arrives while DEVCMDSTAT.SETUP is still pending.
    if (request_mode == "write" && poll_start_ps <= final_ack_ps + write_release_delay_ps)
      return 0;
    if (hold_lost || setup_set !== 1'b1 || ep0out !== 1'b1 ||
        fresh_read_ps[0] < poll_start_ps || fresh_read_ps[1] < poll_start_ps)
      `uvm_fatal("OCP_PEER_SERVICE", "Fresh post-ACK reads did not show both held bits")
    hold_dispatch = 1;
    `uvm_info("OCP_PEER_SERVICE",$sformatf(
      "%s request=%s native=%0d retry_ack_eop_ps=%0d fresh_setup_ps=%0d fresh_ep0out_ps=%0d",
      mode,request_mode,ocp_get_final_native_id(),final_ack_ps,fresh_read_ps[1],fresh_read_ps[0]),UVM_NONE)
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
      "%s request=%s native=%0d %s W1C #%0d issue_ps=%0d complete_ps=%0d",
      mode,request_mode,ocp_get_final_native_id(),ocp_get_bit_name(i),
      clears[i],issue_ps[i],clear_ps[i]),UVM_NONE)
    service_done = (clears[0] == expected_clears && clears[1] == expected_clears);
  endfunction

  function void ocp_check_setup_words(logic [31:0] word0, logic [31:0] word1,
                                     bit before_clean_retry = 0);
    int unsigned expected_attempt;
    logic [63:0] expected;
    expected_attempt = before_clean_retry ? 1 : ocp_get_final_attempt();
    expected = ocp_get_expected_setup_bytes(expected_attempt);
    if (before_clean_retry && (wire_state != WAIT_SILENCE || hold_dispatch))
      `uvm_fatal("OCP_PEER_BADCRC", "Pending SRAM read did not finish before the clean retry")
    if ({word1,word0} !== expected) begin
      if (mode == "hold_badcrc")
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "DEV1 SETUP SRAM did not contain %s: request=%s before_clean_retry=%0b word0=%08h word1=%08h expected=%016h",
          ocp_get_setup_label(expected_attempt),request_mode,before_clean_retry,
          word0,word1,expected))
      `uvm_fatal("OCP_PEER_SERVICE",$sformatf(
        "DEV1 SETUP SRAM did not contain %s: request=%s word0=%08h word1=%08h expected=%016h",
        ocp_get_setup_label(expected_attempt),request_mode,word0,word1,expected))
    end
    if (!before_clean_retry) final_sram_checked = 1;
    if (mode == "hold_badcrc" && !before_clean_retry) begin
      // The clean retry must be written, distinguishing it from the identical pending bytes.
      if (sram_vif.get_write_count(setup_sram_word) <= badcrc_setup_writes_before_data)
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "Clean retry DATA0 was not written to DEV1 SETUP SRAM word 0x%0h: writes_before_data=%0d now=%0d",
          setup_sram_word,badcrc_setup_writes_before_data,sram_vif.get_write_count(setup_sram_word)))
      badcrc_sram_write_checked = 1;
    end
    if (mode == "hold_badcrc") begin
      if (before_clean_retry) badcrc_pending_sram_checked = 1;
      else badcrc_final_sram_checked = 1;
      `uvm_info("OCP_PEER_BADCRC",$sformatf(
        "native=%0d request=%s SRAM=%s before_clean_retry=%0b word0=%08h word1=%08h",
        ocp_get_attempt_native_id(expected_attempt),request_mode,
        ocp_get_setup_label(expected_attempt),before_clean_retry,word0,word1),UVM_NONE)
    end else if (request_mode != "read") begin
      `uvm_info("OCP_PEER_SERVICE",$sformatf(
        "native=%0d request=%s SRAM=%s word0=%08h word1=%08h",
        ocp_get_final_native_id(),request_mode,
        ocp_get_setup_label(expected_attempt),word0,word1),UVM_NONE)
    end
  endfunction

  function void ocp_check_write_out_words(logic [31:0] word0, logic [31:0] word1);
    if (request_mode != "write" || write_out_sram_checked)
      `uvm_fatal("OCP_PEER_WRITE", "Unexpected DEV1 OUT_BUFFER verification")
    if ({word1,word0} !== VENDOR_WRITE_PAYLOAD)
      `uvm_fatal("OCP_PEER_WRITE",$sformatf(
        "DEV1 OUT_BUFFER mismatch: word0=%08h word1=%08h expected=%016h",
        word0,word1,VENDOR_WRITE_PAYLOAD))
    write_out_sram_checked = 1;
    `uvm_info("OCP_PEER_WRITE",$sformatf(
      "native=%0d OUT_BUFFER verified word0=%08h word1=%08h",native_id,word0,word1),UVM_NONE)
  endfunction

  function void ocp_check_write_post_setup_words(logic [31:0] word0, logic [31:0] word1);
    if (request_mode != "write" || write_post_setup_sram_checked)
      `uvm_fatal("OCP_PEER_WRITE", "Unexpected post-data DEV1 SETUP_BUFFER verification")
    if ({word1,word0} !== VENDOR_WRITE_BYTES)
      `uvm_fatal("OCP_PEER_WRITE",$sformatf(
        "DEV1 SETUP_BUFFER corrupted after OUT data stage: word0=%08h word1=%08h expected=%016h",
        word0,word1,VENDOR_WRITE_BYTES))
    write_post_setup_sram_checked = 1;
    `uvm_info("OCP_PEER_WRITE",$sformatf(
      "native=%0d post-data SETUP_BUFFER intact word0=%08h word1=%08h",
      native_id,word0,word1),UVM_NONE)
  endfunction

  function void ocp_check_paired_service();
    if (wire_attempt != ocp_get_final_attempt() || ack_eop_ps[ocp_get_final_attempt()-1] == 0 ||
        wire_state != WIRE_DONE || !service_done || !final_sram_checked ||
        comparison_failed || hold_lost)
      `uvm_fatal("OCP_PEER_SERVICE", "Missing valid paired SETUP, timing, or DEV1 service evidence")
    if (mode == "hold_badcrc" && (!badcrc_injected || !badcrc_timeout_seen ||
        !badcrc_predictor_seen || !badcrc_pending_sram_checked || !badcrc_final_sram_checked ||
        !badcrc_sram_write_checked))
      `uvm_fatal("OCP_PEER_BADCRC", "Missing selected injection, timeout, discard, or SRAM evidence")
    if (request_mode == "write" &&
        (write_armed_out_naks == 0 || write_early_accept_seen || !write_out_accepted ||
         !write_out_sram_checked || !write_post_setup_sram_checked || !write_status_acked))
      `uvm_fatal("OCP_PEER_WRITE",$sformatf(
        {"Missing vendor write evidence (armed OUT/DATA1 NAK before SETUP W1C is required): ",
         "armed_out_naks=%0d armed_ping_naks=%0d early_accept=%0b ",
         "out_ack=%0b out_sram=%0b post_setup_sram=%0b status_ack=%0b"},
        write_armed_out_naks,write_armed_ping_naks,write_early_accept_seen,write_out_accepted,
        write_out_sram_checked,write_post_setup_sram_checked,write_status_acked))
    if (request_mode == "replace" &&
        (replace_native_id == 0 || replace_native_id == native_id))
      `uvm_fatal("OCP_PEER_REPLACE", "Missing distinct replacement native transfer B")
  endfunction
endclass
