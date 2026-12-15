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

// Demotes SVT's expected raw-packet probe reports (timeout or unrouted response)
// strictly inside each bounded probe window; DUT silence/state is checked independently.
class usb_data_pkt_val_catcher extends uvm_report_catcher;
  `uvm_object_utils(usb_data_pkt_val_catcher)

  localparam string LINK_TIMEOUT_ID = "register_fail:LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check";
  localparam string UNROUTED_RX_ID  = "register_fail:PROTOCOL TRANSACTOR:IN-LINE:rx_packet_routed_check";
  localparam string BAD_CRC16_ID    = "register_fail:LINK 20 TIMING CHECKS:COMMON:unexpected_response_check";

  bit active = 1'b0;
  bit catch_unrouted_only = 1'b0;

  function new(string name = "usb_data_pkt_val_catcher");
    super.new(name);
  endfunction

  virtual function action_e catch();
    if (active && get_severity() == UVM_ERROR) begin
      if (get_id() == LINK_TIMEOUT_ID || get_id() == UNROUTED_RX_ID) begin
        set_severity(UVM_INFO);
        set_verbosity(UVM_HIGH);
        return THROW;
      end
    end
    return THROW;
  endfunction
endclass

// Sends one native OUT or SETUP token followed by one controlled DATA packet on
// usb_20_pkt_sequencer (USB 2.0 8.4.4, 8.7.1, 8.7.3, 5.8.3, 8.5.3).
class usb_data_pkt_val_packet_seq extends svt_usb_packet_base_sequence;
  `uvm_object_utils(usb_data_pkt_val_packet_seq)

  typedef enum {
    EXC_NONE,
    EXC_BAD_CRC16,
    EXC_TRUNC_PID_ONLY,
    EXC_TRUNC_PID_PLUS_1B,
    EXC_BAD_DATA_PID_CHECK
  } data_exc_e;

  svt_usb_packet::pid_name_enum token_pid = svt_usb_packet::OUT;
  svt_usb_packet::pid_name_enum data_pid  = svt_usb_packet::DATA0;
  bit [6:0] device_address = 7'h01;
  bit [3:0] endpoint_number = 4'h1;
  svt_usb_types::speed_enum pkt_speed = svt_usb_types::HS;
  data_exc_e data_exc = EXC_NONE;
  bit [7:0] payload_bytes[];

  function new(string name = "usb_data_pkt_val_packet_seq");
    super.new(name);
  endfunction

  virtual task body();
    svt_usb_packet tok_pkt;
    svt_usb_packet data_pkt;
    svt_usb_packet_exception exception;
    svt_usb_payload exact_payload;
    int unsigned nbytes;

    tok_pkt = new_item({"raw_", token_pid.name()});
    tok_pkt.speed = pkt_speed;
    tok_pkt.payload = new("tok_payload");
    tok_pkt.payload_offset = 0;
    start_item(tok_pkt);
    if (!tok_pkt.randomize() with {
          pid_type == svt_usb_packet::TOKEN;
          pid_name == local::token_pid;
          device_address == local::device_address;
          ept_num == local::endpoint_number;
          payload.byte_count == 0;
        }) begin
      `uvm_fatal("USB_DATA_VAL", $sformatf("Failed to randomize %s token", token_pid.name()))
    end
    tok_pkt.et = (token_pid == svt_usb_packet::SETUP) ? 2'(svt_usb_types::CONTROL) : 2'(svt_usb_types::BULK);
    finish_item(tok_pkt);
    if (!tok_pkt.end_is_on()) begin
      tok_pkt.wait_end();
    end

    nbytes = payload_bytes.size();
    data_pkt = new_item({"raw_", data_pid.name()});
    data_pkt.speed = pkt_speed;
    data_pkt.payload = new("data_payload");
    data_pkt.payload_offset = 0;
    start_item(data_pkt);
    if (!data_pkt.randomize() with {
          pid_type == svt_usb_packet::DATA;
          pid_name == local::data_pid;
          device_address == local::device_address;
          ept_num == local::endpoint_number;
          payload.byte_count == 0;
        }) begin
      `uvm_fatal("USB_DATA_VAL", $sformatf("Failed to randomize %s packet", data_pid.name()))
    end
    if (nbytes != 0) begin
      exact_payload = new("exact_payload");
      if (!exact_payload.append_bytes(payload_bytes)) begin
        `uvm_fatal("USB_DATA_VAL", "Failed to populate DATA payload bytes")
      end
      data_pkt.payload = exact_payload;
    end

    if (data_exc != EXC_NONE) begin
      exception = new({"exc_", data_exc.name()});
      exception.cfg = data_pkt.cfg;
      exception.xact = data_pkt;
      exception.error_group = svt_usb_packet_exception::RANDOM_ERROR_GROUP;
      exception.no_exception = 1'b0;
      exception.recognized = 1'b0;
      case (data_exc)
        EXC_BAD_CRC16: begin
          exception.error_kind = svt_usb_packet_exception::CRC_ERROR;
          exception.crc_error = svt_usb_packet_exception::CRC16_ERROR;
        end
        EXC_TRUNC_PID_ONLY: begin
          // Remove 2 CRC16 bytes from a 0-byte DATA packet -> 1-byte packet (PID only + EOP).
          exception.error_kind = svt_usb_packet_exception::LENGTH_ERROR;
          exception.length_error = svt_usb_packet_exception::SHORT_PACKET_ERROR;
          exception.byte_offset = 2;
        end
        EXC_TRUNC_PID_PLUS_1B: begin
          // Remove 1 CRC16 byte from a 0-byte DATA packet -> 2-byte packet (PID + 1 byte + EOP).
          exception.error_kind = svt_usb_packet_exception::LENGTH_ERROR;
          exception.length_error = svt_usb_packet_exception::SHORT_PACKET_ERROR;
          exception.byte_offset = 1;
        end
        EXC_BAD_DATA_PID_CHECK: begin
          exception.error_kind = svt_usb_packet_exception::PID_CHECK_ERROR;
          exception.mask_or_value = 32'h1;
        end
        default: begin
        end
      endcase
      if (data_pkt.exception_list == null) begin
        data_pkt.exception_list = new("data_exceptions");
      end
      data_pkt.exception_list.add_exception(exception);
    end

    data_pkt.et = (token_pid == svt_usb_packet::SETUP) ? 2'(svt_usb_types::CONTROL) : 2'(svt_usb_types::BULK);
    finish_item(data_pkt);
    if (!data_pkt.end_is_on()) begin
      data_pkt.wait_end();
    end
  endtask
endclass

// Tests USB 2.0 8.4.4, 8.7.1, 8.7.3, 5.8.3, and 8.5.3 Data packet validation on Bulk OUT and Control SETUP.
class usb_data_packet_validation_seq extends usb_base_seq;
  `uvm_object_utils(usb_data_packet_validation_seq)

  localparam logic [31:0] BUF_OUT_OFFSET = 32'h0000_0400;
  localparam logic [31:0] SENTINEL_WORD  = 32'hA5A5_5A5A;
  localparam logic [3:0]  ERR_PID_ENC    = 4'h1;
  localparam logic [3:0]  ERR_PID_UNK    = 4'h2;
  // usb2 functionality that differs from USB 2.0 8.5.3; +usb_strict_usb2_behavior makes this check fail.
  localparam string USB2_BEHAVIOR_SETUP_DATA1 = "usb2 functionality: SETUP with a DATA1 data packet is accepted (USB 2.0 8.5.3)";
  localparam logic [3:0]  ERR_DATA_CRC   = 4'h5;
  localparam logic [3:0]  ERR_OVERRUN    = 4'hB;
  localparam logic [31:0] DEVCMDSTAT_SETUP_MASK = 32'h0000_0100;

  time transfer_timeout = 500us;
  bit completed = 1'b0;

  protected usb_endpoint_cfg ep1_out;
  protected int unsigned mps;
  protected svt_usb_types::speed_enum pkt_speed;
  protected usb_data_pkt_val_catcher catcher;

  function new(string name = "usb_data_packet_validation_seq");
    super.new(name);
  endfunction

  task read_err_code(output logic [3:0] code);
    logic [31:0] regval;
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, regval);
    code = regval[14:11];
  endtask

  task clear_info_err();
    ral_write32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, 32'h0);
  endtask

  task read_ep1_out_toggle(output bit tog);
    logic [31:0] regval;
    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, regval);
    tog = (regval & ep1_out.csr_bit_mask()) != 32'h0;
  endtask

  task clear_setup_bit();
    logic [31:0] regval;
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, regval);
    regval &= ~32'h0700_0000;
    regval |= DEVCMDSTAT_SETUP_MASK;
    ral_write32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, regval);
  endtask

  task read_setup_bit(output bit setup_seen);
    logic [31:0] regval;
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, regval);
    setup_seen = (regval & DEVCMDSTAT_SETUP_MASK) != 32'h0;
  endtask

  task pause_sof(output int saved_action);
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    saved_action = p_sequencer.host_sequencer.prot_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    p_sequencer.host_sequencer.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("sof_off");
    sof_off.start(p_sequencer.host_sequencer.prot_service_sequencer);
    #(p_sequencer.cfg.speed == USB_SPEED_FULL ? 25us : 3us);
  endtask

  task resume_sof(int saved_action);
    svt_usb_protocol_service_20_sof_on_sequence sof_on;
    sof_on = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("sof_on");
    sof_on.start(p_sequencer.host_sequencer.prot_service_sequencer);
    #(p_sequencer.cfg.speed == USB_SPEED_FULL ? 15us : 2us);
    p_sequencer.host_sequencer.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_action);
  endtask

  task send_silent_data_probe(
      string label,
      svt_usb_packet::pid_name_enum tok_pid,
      svt_usb_packet::pid_name_enum data_pid,
      bit [3:0] ep_num,
      usb_data_pkt_val_packet_seq::data_exc_e exc,
      bit [7:0] bytes[],
      output bit tx_activity_seen,
      // usb2 functionality this probe exercises: the handshake check is gated by usb2_known_behavior.
      input string usb2_behavior = "");
    usb_data_pkt_val_packet_seq pkt_seq;
    process watch_proc;
    int saved_action;

    pause_sof(saved_action);
    clear_info_err();
    tx_activity_seen = !(p_sequencer.usb_20_mac_if.utmi_dut_mac_if.TXValid === 1'b0);
    fork
      begin
        watch_proc = process::self();
        wait (!(p_sequencer.usb_20_mac_if.utmi_dut_mac_if.TXValid === 1'b0));
        tx_activity_seen = 1'b1;
      end
    join_none
    wait (watch_proc != null);
    catcher.active = 1'b1;

    pkt_seq = usb_data_pkt_val_packet_seq::type_id::create({"pkt_", label});
    pkt_seq.token_pid = tok_pid;
    pkt_seq.data_pid = data_pid;
    pkt_seq.device_address = p_sequencer.cfg.device_address;
    pkt_seq.endpoint_number = ep_num;
    pkt_seq.pkt_speed = pkt_speed;
    pkt_seq.data_exc = exc;
    pkt_seq.payload_bytes = bytes;
    pkt_seq.start(p_sequencer.host_sequencer.usb_20_pkt_sequencer, this);

    #(p_sequencer.cfg.speed == USB_SPEED_FULL ? 80us : 15us);
    if (!(p_sequencer.usb_20_mac_if.utmi_dut_mac_if.TXValid === 1'b0)) begin
      tx_activity_seen = 1'b1;
    end
    if (watch_proc != null && watch_proc.status() != process::FINISHED) begin
      watch_proc.kill();
    end
    catcher.active = 1'b0;
    resume_sof(saved_action);
    if (tx_activity_seen) begin
      if (usb2_behavior == "") begin
        `uvm_error("USB_DATA_VAL", $sformatf("%s: DUT drove UTMI TXValid high in response to invalid/overrun DATA packet", label))
      end else begin
        void'(usb2_known_behavior("USB_DATA_VAL", usb2_behavior, $sformatf("%s: DUT drove UTMI TXValid high in response to the DATA packet", label)));
      end
    end
  endtask

  task run_bulk_out_checked(string label, int unsigned byte_count, logic [7:0] base, bit already_armed = 1'b0);
    usb_ep_entry_t entry;
    usb_bulk_out_host_seq host_seq;

    if (!already_armed) begin
      if (byte_count != 0) begin
        fill_endpoint_buffer(BUF_OUT_OFFSET, byte_count, SENTINEL_WORD);
      end
      clear_endpoint_interrupt(ep1_out);
      arm_endpoint(ep1_out, byte_count, BUF_OUT_OFFSET, entry, 0);
    end
    host_seq = usb_bulk_out_host_seq::type_id::create({"out_", label});
    host_seq.target_endpoint = ep1_out;
    host_seq.device_address = p_sequencer.cfg.device_address;
    host_seq.payload_byte_count = byte_count;
    host_seq.payload_base = base;
    host_seq.bulk_transfer_timeout = transfer_timeout;
    host_seq.transfer_label = label;
    fork
      begin
        host_seq.start(p_sequencer.host_sequencer);
        if (!host_seq.completed) begin
          `uvm_fatal("USB_DATA_VAL", $sformatf("%s: Bulk OUT incomplete", label))
        end
      end
      begin
        wait_for_endpoint_interrupt(ep1_out, transfer_timeout);
      end
    join
    clear_endpoint_interrupt(ep1_out);
    read_endpoint_entry(ep1_out, entry, 0);
    if (entry.active !== 1'b0 || entry.nbytes !== 0) begin
      `uvm_error("USB_DATA_VAL", $sformatf("%s: EP1 OUT descriptor not retired: %s", label, describe_entry(entry)))
    end
    for (int unsigned i = 0; i < byte_count; i += 4) begin
      logic [31:0] got;
      logic [31:0] exp;
      exp = {base + 8'(i + 3), base + 8'(i + 2), base + 8'(i + 1), base + 8'(i)};
      read32(device_sram_target(), BUF_OUT_OFFSET + i, got);
      if (got !== exp) begin
        `uvm_error("USB_DATA_VAL", $sformatf("%s: OUT SRAM[0x%03h]=0x%08h exp 0x%08h", label, BUF_OUT_OFFSET + i, got, exp))
        break;
      end
    end
  endtask

  task check_out_rejected_case(
      string label,
      svt_usb_packet::pid_name_enum data_pid,
      usb_data_pkt_val_packet_seq::data_exc_e exc,
      int unsigned arm_bytes,
      int unsigned send_bytes,
      logic [3:0] exp_code,
      bit verify_recovery = 1'b1);
    usb_ep_entry_t entry;
    bit [7:0] raw_bytes[];
    bit tog_before;
    bit tog_after;
    bit tx_seen;
    logic [3:0] code;
    logic [31:0] intstat;

    raw_bytes = new[send_bytes];
    for (int unsigned i = 0; i < send_bytes; i++) begin
      raw_bytes[i] = 8'h30 + 8'(i);
    end

    fill_endpoint_buffer(BUF_OUT_OFFSET, arm_bytes, SENTINEL_WORD);
    clear_endpoint_interrupt(ep1_out);
    arm_endpoint(ep1_out, arm_bytes, BUF_OUT_OFFSET, entry, 0);
    read_ep1_out_toggle(tog_before);

    send_silent_data_probe(label, svt_usb_packet::OUT, data_pid, 4'(ep1_out.ep_number), exc, raw_bytes, tx_seen);

    read_endpoint_entry(ep1_out, entry, 0);
    read_ep1_out_toggle(tog_after);
    read_err_code(code);
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, intstat);
    `uvm_info("USB_DATA_VAL", $sformatf("%s: tx_seen=%0b active=%0b nbytes=%0d tog=%0b->%0b intstat=%0b code=0x%0h",
      label, tx_seen, entry.active, entry.nbytes, tog_before, tog_after,
      ((intstat & ep1_out.csr_bit_mask()) != 32'h0), code), UVM_LOW)

    if (entry.active !== 1'b1 || entry.nbytes !== arm_bytes) begin
      `uvm_error("USB_DATA_VAL", $sformatf("%s: DUT modified EP1 OUT descriptor (active=%0b nbytes=%0d exp active=1 nbytes=%0d)",
        label, entry.active, entry.nbytes, arm_bytes))
      clear_endpoint_interrupt(ep1_out);
    end
    if (tog_after !== tog_before) begin
      `uvm_error("USB_DATA_VAL", $sformatf("%s: DUT toggled EPTOGGLE %0b->%0b on rejected DATA packet",
        label, tog_before, tog_after))
    end
    if ((intstat & ep1_out.csr_bit_mask()) != 32'h0) begin
      `uvm_error("USB_DATA_VAL", $sformatf("%s: DUT raised EP1 OUT completion interrupt on rejected DATA packet", label))
      clear_endpoint_interrupt(ep1_out);
    end
    if (code !== exp_code) begin
      `uvm_error("USB_DATA_VAL", $sformatf("%s: INFO.ERR_CODE=0x%0h expected 0x%0h", label, code, exp_code))
    end

    if (verify_recovery && entry.active === 1'b1 && tog_after === tog_before) begin
      run_bulk_out_checked({label, "_RECOV"}, arm_bytes, 8'h70, 1'b1);
    end else if (entry.active === 1'b1) begin
      // Disarm leftover buffer cleanly if toggle mismatched.
      entry = '0;
      write_endpoint_entry(ep1_out, entry, 0);
    end
  endtask

  virtual task body();
    usb_init_seq init_sequence;
    bit tog;
    svt_usb_packet::pid_name_enum match_pid;
    bit [7:0] setup_bytes[8];
    bit setup_seen;
    bit tx_seen;
    logic [3:0] code;

    completed = 1'b0;
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_DATA_VAL", "Enumeration incomplete")
    end

    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    mps = ep1_out.max_packet_size;
    pkt_speed = (p_sequencer.cfg.speed == USB_SPEED_FULL) ? svt_usb_types::FS : svt_usb_types::HS;
    enable_endpoint_interrupt(ep1_out);

    catcher = usb_data_pkt_val_catcher::type_id::create("data_val_catcher");
    uvm_report_cb::add(null, catcher);

    // CP1: Valid Bulk OUT packets: 12-byte short and wMaxPacketSize full packet.
    run_bulk_out_checked("CP1a_SHORT_OUT", 12, 8'h10);
    run_bulk_out_checked("CP1b_MPS_OUT", mps, 8'h20);
    `uvm_info("USB_DATA_VAL", "CP1: valid short and MPS Bulk OUT passed", UVM_LOW)

    // CP2: Corrupted CRC16 on Bulk OUT -> silent ignore, code=0x5 (ERROR_DATA_CRC), buffer/toggle intact, recovery passes.
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP2_BAD_CRC16", match_pid, usb_data_pkt_val_packet_seq::EXC_BAD_CRC16, 12, 12, ERR_DATA_CRC);

    // CP3: Truncated 1-byte Data packet (PID only + EOP, missing CRC16, USB 2.0 8.4.4 / 8.7.3) -> silent ignore, code=0x5.
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP3_TRUNC_1B_DATA", match_pid, usb_data_pkt_val_packet_seq::EXC_TRUNC_PID_ONLY, 12, 0, ERR_DATA_CRC);

    // CP4: Truncated 2-byte Data packet (PID + 1 byte + EOP, incomplete CRC16, USB 2.0 8.4.4) -> silent ignore, code=0x5.
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP4_TRUNC_2B_DATA", match_pid, usb_data_pkt_val_packet_seq::EXC_TRUNC_PID_PLUS_1B, 12, 0, ERR_DATA_CRC);

    // CP5a & CP5b: Unexpected DATA2 and MDATA PIDs on Bulk OUT (USB 2.0 Table 8-1 / 8.4.4) -> silent ignore, code=0x2.
    check_out_rejected_case("CP5a_UNEXP_DATA2", svt_usb_packet::DATA2, usb_data_pkt_val_packet_seq::EXC_NONE, 12, 12, ERR_PID_UNK);
    check_out_rejected_case("CP5b_UNEXP_MDATA", svt_usb_packet::MDATA, usb_data_pkt_val_packet_seq::EXC_NONE, 12, 12, ERR_PID_UNK);

    // CP6: Bad Data PID check bits on Bulk OUT -> silent ignore, code=0x1 (ERROR_PID_ENCODING).
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP6_BAD_DATA_PID", match_pid, usb_data_pkt_val_packet_seq::EXC_BAD_DATA_PID_CHECK, 12, 12, ERR_PID_ENC);

    // CP7: Compliant Bulk OUT packet exceeding armed buffer NBytes (NBytes=16, host sends valid 32B <= wMaxPacketSize)
    // Must NOT ACK/NYET or retire descriptor with silently truncated data; must report ERROR_OVERRUN (0xB).
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP7_BUF_OVERRUN_32B_IN_16B", match_pid, usb_data_pkt_val_packet_seq::EXC_NONE, 16, 32, ERR_OVERRUN);

    // CP8: Babble Bulk OUT packet exceeding wMaxPacketSize (mps + 4 bytes, valid CRC16, USB 2.0 5.8.3 / 8.4.4)
    // Must NOT ACK/NYET or retire descriptor; must report ERROR_OVERRUN (0xB).
    read_ep1_out_toggle(tog);
    match_pid = tog ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
    check_out_rejected_case("CP8_BABBLE_OVER_MPS", match_pid, usb_data_pkt_val_packet_seq::EXC_NONE, mps, mps + 4, ERR_OVERRUN, 1'b0);

    // CP9: Control SETUP with DATA1 PID (USB 2.0 8.5.3: SETUP always uses DATA0)
    // Must NOT return ACK and must NOT assert DEVCMDSTAT.SETUP=1; must report ERROR_PID_UNKNOWN (0x2).
    setup_bytes = '{8'h80, 8'h00, 8'h00, 8'h00, 8'h00, 8'h00, 8'h02, 8'h00};
    clear_setup_bit();
    send_silent_data_probe("CP9_SETUP_WITH_DATA1", svt_usb_packet::SETUP, svt_usb_packet::DATA1, 4'h0,
      usb_data_pkt_val_packet_seq::EXC_NONE, setup_bytes, tx_seen, USB2_BEHAVIOR_SETUP_DATA1);
    read_setup_bit(setup_seen);
    read_err_code(code);
    `uvm_info("USB_DATA_VAL", $sformatf("CP9_SETUP_WITH_DATA1: tx_seen=%0b setup_bit=%0b code=0x%0h", tx_seen, setup_seen, code), UVM_LOW)
    if (setup_seen) begin
      void'(usb2_known_behavior("USB_DATA_VAL", USB2_BEHAVIOR_SETUP_DATA1, "CP9: DUT accepted SETUP with DATA1 PID and set DEVCMDSTAT.SETUP=1 (USB 2.0 8.5.3)"));
      clear_setup_bit();
    end
    if (code !== ERR_PID_UNK) begin
      void'(usb2_known_behavior("USB_DATA_VAL", USB2_BEHAVIOR_SETUP_DATA1, $sformatf("CP9: INFO.ERR_CODE=0x%0h expected 0x2 (PID unknown) on SETUP+DATA1", code)));
    end

    uvm_report_cb::delete(null, catcher);
    completed = 1'b1;
    `uvm_info("USB_DATA_VAL", "All USB2-8.4.4 data packet validation checks finished", UVM_LOW)
  endtask
endclass
