// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Records each OUT or PING to one device endpoint on the wire (host_agent.link_mon)
// as "OUT:<data PID>:<handshake>" or "PING:<handshake>". A token that gets no
// handshake before the next token is recorded with handshake NONE.
class usb_out_handshake_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_out_handshake_recorder)

  int unsigned device_address;
  int unsigned endpoint_number;
  string events[$];
  protected bit open;
  protected string current;

  function new(string name = "usb_out_handshake_recorder");
    super.new(name);
  endfunction

  function void clear();
    events.delete();
    open = 1'b0;
  endfunction

  function int unsigned count(string event_name);
    count = 0;
    foreach (events[index]) if (events[index] == event_name) count++;
  endfunction

  // Handshake of the first OUT data packet recorded, or "" if none yet.
  function string first_out_handshake();
    foreach (events[index]) begin
      if (events[index].substr(0, 2) == "OUT") begin
        for (int position = events[index].len() - 1; position >= 0; position--) begin
          if (events[index][position] == ":") return events[index].substr(position + 1, events[index].len() - 1);
        end
      end
    end
    return "";
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    pid = pkt.get_pid_name_val();
    // PING is a special PID (USB 2.0 Table 8-1), not a token PID type.
    if (pkt.pid_type == svt_usb_packet::TOKEN || pid == svt_usb_packet::PING) begin
      if (open) events.push_back({current, ":NONE"});
      if (pid == svt_usb_packet::SOF) begin
        open = 1'b0;
        return;
      end
      open = (pid == svt_usb_packet::OUT || pid == svt_usb_packet::PING) &&
             pkt.device_address == device_address && pkt.ept_num == endpoint_number;
      current = pid.name();
    end else if (pkt.pid_type == svt_usb_packet::DATA && open && current == "OUT") begin
      current = {current, ":", pid.name()};
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (pkt.pid_type == svt_usb_packet::HANDSHAKE && open) begin
      events.push_back({current, ":", pkt.get_pid_name_val().name()});
      open = 1'b0;
    end
  endfunction
endclass

// One bulk OUT transfer that may end in ACK or STALL. The caller checks the
// outcome; this sequence only submits the transfer and waits for its end.
class usb_out_handshake_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_out_handshake_host_seq)

  usb_endpoint_cfg target_endpoint;
  bit [6:0] device_address;
  int unsigned payload_byte_count;
  logic [7:0] payload_base;
  string transfer_label = "OUT";
  time transfer_timeout = 2ms;
  svt_usb_transfer transfer;

  function new(string name = "usb_out_handshake_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_OUT_HANDSHAKE_HOST";
  endfunction

  virtual task body();
    time remaining;
    bit [3:0] ep_number;

    completed = 1'b0;
    resolve_host_context();
    ep_number = 4'(target_endpoint.ep_number);
    transfer = svt_usb_transfer::type_id::create(transfer_label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, transfer_label, transfer_timeout, remaining);
    transfer.cfg = usb_cfg;
    transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
    transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    transfer.fix_anchors(device_anchor(device_address), target_endpoint.anchor_index, 0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::BULK_OUT_TRANSFER;
          device_address == local::device_address;
          endpoint_number == ep_number;
          payload_intended_byte_count == local::payload_byte_count;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", transfer_label))
    end
    for (int unsigned index = 0; index < payload_byte_count; index++) begin
      transfer.payload.data[index] = payload_base + index;
    end
    run_owned_transfer(transfer, transfer_label, remaining);
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s ended: status=%s results=0x%0h", transfer_label, transfer.status.name(), transfer.results_status), UVM_LOW)
  endtask
endclass

// USB 2.0 8.4.6.3, Table 8-6 "Function Responses to OUT Transactions in Order of
// Precedence", on DEV0 EP1 bulk OUT:
//   halt set                                  -> STALL (sequence bits and buffer N/A)
//   halt not set, sequence bits mismatch      -> ACK, data discarded (buffer N/A)
//   halt not set, match, can accept           -> ACK (HS: NYET also legal, 8.5.1)
//   halt not set, match, cannot accept        -> NAK
// The device "halt feature" is the endpoint word Stall bit with Active = 0, and
// "can accept" is Active = 1 (USB2 Programmer's Guide endpoint command/status).
// The SVT host data toggle is rewound with svt_usb_protocol_service_reset_ep_seqnum_sequence
// to create a mismatch; after a STALL the SVT host endpoint is resynchronized with
// svt_usb_protocol_service_clear_ep_halt_sequence. Each packet is one short packet.
class usb_out_handshake_seq extends usb_base_seq;
  `uvm_object_utils(usb_out_handshake_seq)

  typedef enum {
    ROW_HALT_MATCH,
    ROW_HALT_MISMATCH,
    ROW_MISMATCH_NOT_READY,
    ROW_MISMATCH_READY,
    ROW_MATCH_NOT_READY,
    ROW_MATCH_READY
  } row_e;

  localparam logic [31:0] BUFFER_1 = 32'h0000_0400;
  localparam logic [31:0] BUFFER_2 = 32'h0000_0800;
  localparam logic [31:0] SENTINEL = 32'hdede_dede;
  localparam int unsigned PACKET_BYTES = 32;
  localparam logic [3:0] ERROR_SENT_RECEIVED_NAK = 4'h9;
  localparam logic [3:0] ERROR_SENT_STALL = 4'hA;
  localparam logic [3:0] ERROR_DATA_IGNORED_WRONG_DATA01 = 4'hF;
  localparam int unsigned RESULTS_STALL_BIT = 4;

  bit completed;
  int unsigned failures;
  usb_endpoint_cfg ep1_out;
  int unsigned buffer_bytes;
  usb_out_handshake_recorder recorder;
  svt_usb_agent host_agent;
  typedef enum {HANDSHAKE_ACK, HANDSHAKE_NYET, HANDSHAKE_NAK, HANDSHAKE_STALL, HANDSHAKE_OTHER} handshake_e;

  row_e sampled_row;
  handshake_e sampled_handshake;

  // Each Table 8-6 row with the handshake the table requires (NYET is legal only
  // for accepted data at HS, so it is not a required bin).
  covergroup out_handshake_cg;
    option.per_instance = 1;
    row_cp: coverpoint sampled_row;
    handshake_cp: coverpoint sampled_handshake {
      bins ack = {HANDSHAKE_ACK};
      bins nak = {HANDSHAKE_NAK};
      bins stall = {HANDSHAKE_STALL};
      ignore_bins nyet = {HANDSHAKE_NYET};
      ignore_bins other = {HANDSHAKE_OTHER};
    }
    row_handshake_cx: cross row_cp, handshake_cp {
      bins halt_match_stall = binsof(row_cp) intersect {ROW_HALT_MATCH} && binsof(handshake_cp.stall);
      bins halt_mismatch_stall = binsof(row_cp) intersect {ROW_HALT_MISMATCH} && binsof(handshake_cp.stall);
      bins mismatch_not_ready_ack = binsof(row_cp) intersect {ROW_MISMATCH_NOT_READY} && binsof(handshake_cp.ack);
      bins mismatch_ready_ack = binsof(row_cp) intersect {ROW_MISMATCH_READY} && binsof(handshake_cp.ack);
      bins match_not_ready_nak = binsof(row_cp) intersect {ROW_MATCH_NOT_READY} && binsof(handshake_cp.nak);
      bins match_ready_ack = binsof(row_cp) intersect {ROW_MATCH_READY} && binsof(handshake_cp.ack);
      option.cross_auto_bin_max = 0;
    }
  endgroup

  function new(string name = "usb_out_handshake_seq");
    super.new(name);
    out_handshake_cg = new();
  endfunction

  function void covered(row_e row, string handshake);
    sampled_row = row;
    case (handshake)
      "ACK": sampled_handshake = HANDSHAKE_ACK;
      "NYET": sampled_handshake = HANDSHAKE_NYET;
      "NAK": sampled_handshake = HANDSHAKE_NAK;
      "STALL": sampled_handshake = HANDSHAKE_STALL;
      default: sampled_handshake = HANDSHAKE_OTHER;
    endcase
    out_handshake_cg.sample();
    `uvm_info("USB_OUT_HS", $sformatf("Covered %s: first handshake %s, wire %p", row.name(), handshake, recorder.events), UVM_LOW)
  endfunction

  function void fail(string message);
    failures++;
    `uvm_error("USB_OUT_HS", message)
  endfunction

  function usb_out_handshake_host_seq new_transfer(logic [7:0] base, string label);
    usb_out_handshake_host_seq host;
    host = usb_out_handshake_host_seq::type_id::create(label);
    host.target_endpoint = ep1_out;
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.payload_byte_count = PACKET_BYTES;
    host.payload_base = base;
    host.transfer_label = label;
    return host;
  endfunction

  task rewind_host_toggle();
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;
    int unsigned address;
    address = p_sequencer.cfg.init_device_address(0);
    reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("reset_ep1_out_seqnum");
    if (!reset_seqnum.randomize() with {
          dev_add == local::address;
          ep_number == 1;
          dir_seq == svt_usb_types::OUT;
        }) begin
      `uvm_fatal("USB_OUT_HS", "Unable to randomize the endpoint sequence number reset")
    end
    reset_seqnum.start(p_sequencer.host_sequencer.prot_service_sequencer);
    `uvm_info("USB_OUT_HS", "SVT host EP1 OUT sequence number reset to DATA0", UVM_LOW)
  endtask

  // The SVT host marks its endpoint halted after a STALL; clear it as a host does
  // after ClearFeature(ENDPOINT_HALT), then restart its toggle at DATA0.
  task clear_host_halt();
    svt_usb_protocol_service_clear_ep_halt_sequence clear_halt;
    int unsigned address;
    address = p_sequencer.cfg.init_device_address(0);
    clear_halt = svt_usb_protocol_service_clear_ep_halt_sequence::type_id::create("clear_ep1_out_halt");
    if (!clear_halt.randomize() with {
          dev_add == local::address;
          ep_number == 1;
          dir_seq == svt_usb_types::OUT;
        }) begin
      `uvm_fatal("USB_OUT_HS", "Unable to randomize the endpoint halt clear")
    end
    clear_halt.start(p_sequencer.host_sequencer.prot_service_sequencer);
    rewind_host_toggle();
  endtask

  task check_toggle(bit expected, string label);
    logic [31:0] toggles;
    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
    if (((toggles & ep1_out.csr_bit_mask()) != 0) !== expected) begin
      fail($sformatf("%s: EPTOGGLE.EP1OUT expected %0b, EPTOGGLE=0x%08h", label, expected, toggles));
    end
  endtask

  task check_error_code(logic [3:0] expected, string label);
    logic [31:0] info;
    uvm_reg_field field;
    logic [3:0] code;
    field = p_sequencer.reg_model.combo.dev0_csr.INFO.ERR_CODE;
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info);
    code = 4'((info & ral_field_mask(field)) >> field.get_lsb_pos());
    if (code !== expected) fail($sformatf("%s: INFO.ERR_CODE=0x%0h, expected 0x%0h", label, code, expected));
  endtask

  task check_bytes(logic [31:0] buffer, int unsigned count, logic [7:0] base, bit sentinel, string label);
    logic [31:0] word;
    logic [7:0] expected;
    for (int unsigned offset = 0; offset < count; offset += 4) begin
      read32(device_sram_target(), buffer + offset, word);
      for (int unsigned lane = 0; lane < 4 && offset + lane < count; lane++) begin
        expected = sentinel ? SENTINEL[8 * lane +: 8] : base + 8'(offset + lane);
        if (word[8 * lane +: 8] !== expected) begin
          fail($sformatf("%s: byte 0x%0h is 0x%02h, expected 0x%02h", label, buffer + offset + lane, word[8 * lane +: 8], expected));
          return;
        end
      end
    end
  endtask

  task check_entry(usb_ep_entry_t expected, string label);
    usb_ep_entry_t observed;
    read_endpoint_entry(ep1_out, observed);
    if (observed !== expected) fail($sformatf("%s: EP1 OUT word %s, expected %s", label, describe_entry(observed), describe_entry(expected)));
  endtask

  task check_no_interrupt(string label);
    logic [31:0] pending;
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
    if ((pending & endpoint_intstat_mask(ep1_out)) != 0) fail($sformatf("%s: EP1 OUT interrupt raised, INTSTAT=0x%08h", label, pending));
  endtask

  task clear_status();
    clear_endpoint_interrupt(ep1_out);
    ral_write32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, 32'h0);
    recorder.clear();
  endtask

  // Wait until the recorder has seen the given number of NAK handshakes.
  task wait_naks(int unsigned naks, string label);
    realtime deadline;
    deadline = $realtime + 500us;
    while (recorder.count("OUT:DATA0:NAK") + recorder.count("OUT:DATA1:NAK") + recorder.count("PING:NAK") < naks) begin
      if ($realtime >= deadline) `uvm_fatal("USB_OUT_HS", $sformatf("%s: no NAK within 500us, wire %p", label, recorder.events))
      #1us;
    end
  endtask

  // Halted endpoint: the OUT must end in STALL; no data, toggle, or word change.
  task run_halt_row(row_e row, logic [31:0] buffer, logic [7:0] base, bit toggle, string label);
    usb_out_handshake_host_seq host;
    usb_ep_entry_t halted;
    halted = endpoint_entry(1'b0, 1'b1, 0, buffer);
    write_endpoint_entry(ep1_out, halted);
    clear_status();
    host = new_transfer(base, label);
    host.start(p_sequencer.host_sequencer);
    if (host.transfer.status !== svt_sequence_item::ABORTED || host.transfer.results_status[RESULTS_STALL_BIT] !== 1'b1) begin
      fail($sformatf("%s: expected STALL, status=%s results=0x%0h wire %p", label, host.transfer.status.name(), host.transfer.results_status, recorder.events));
    end
    if (recorder.first_out_handshake() != "STALL") fail($sformatf("%s: first OUT handshake %s, expected STALL (Table 8-6)", label, recorder.first_out_handshake()));
    covered(row, recorder.first_out_handshake());
    check_error_code(ERROR_SENT_STALL, label);
    check_entry(halted, label);
    check_toggle(toggle, label);
    check_bytes(buffer, PACKET_BYTES, 0, 1'b1, {label, " no data stored"});
    check_no_interrupt(label);
    write_endpoint_entry(ep1_out, endpoint_entry(1'b0, 1'b0, buffer_bytes, buffer));
    clear_host_halt();
  endtask

  virtual task body();
    usb_out_handshake_host_seq host;
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    string handshake;
    bit armed_for_retry;

    completed = 1'b0;
    failures = 0;
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    buffer_bytes = 2 * ep1_out.max_packet_size;
    check_buffer_clear_of_endpoint_list("OUT handshake buffer 1", BUFFER_1, buffer_bytes);
    check_buffer_clear_of_endpoint_list("OUT handshake buffer 2", BUFFER_2, buffer_bytes);
    fill_endpoint_buffer(BUFFER_1, buffer_bytes, SENTINEL);
    fill_endpoint_buffer(BUFFER_2, buffer_bytes, SENTINEL);
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_OUT_HS", "Missing SVT host agent link monitor")
    end
    recorder = usb_out_handshake_recorder::type_id::create("out_handshake_recorder");
    recorder.device_address = p_sequencer.cfg.init_device_address(0);
    recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
    `uvm_info("USB_OUT_HS", $sformatf("EP1 OUT max packet %0d, buffers of %0d bytes, %0d-byte packets",
      ep1_out.max_packet_size, buffer_bytes, PACKET_BYTES), UVM_LOW)

    // 1. Halt set, sequence bits match (device and host at DATA0).
    check_toggle(1'b0, "Initial");
    run_halt_row(ROW_HALT_MATCH, BUFFER_1, 8'h10, 1'b0, "HALT_MATCH");

    // 2. Halt not set, match, cannot accept (Active = 0) -> NAK; then arm -> ACK.
    entry = endpoint_entry(1'b0, 1'b0, buffer_bytes, BUFFER_1);
    write_endpoint_entry(ep1_out, entry);
    clear_status();
    host = new_transfer(8'h20, "MATCH_NOT_READY");
    fork
      host.start(p_sequencer.host_sequencer);
      begin
        wait_naks(2, "MATCH_NOT_READY");
        check_error_code(ERROR_SENT_RECEIVED_NAK, "MATCH_NOT_READY");
        check_no_interrupt("MATCH_NOT_READY before arm");
        arm_endpoint(ep1_out, buffer_bytes, BUFFER_1, armed);
      end
    join
    handshake = recorder.first_out_handshake();
    if (handshake != "NAK") fail($sformatf("MATCH_NOT_READY: first OUT handshake %s, expected NAK (Table 8-6)", handshake));
    covered(ROW_MATCH_NOT_READY, handshake);
    if (host.transfer.status !== svt_sequence_item::ACCEPT) fail($sformatf("MATCH_NOT_READY: transfer status %s after arming", host.transfer.status.name()));
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    read_endpoint_entry(ep1_out, entry);
    `uvm_info("USB_OUT_HS", $sformatf("MATCH_NOT_READY: word after short packet %s", describe_entry(entry)), UVM_LOW)
    if (entry.active !== 1'b0) fail($sformatf("MATCH_NOT_READY: word not retired by the short packet %s", describe_entry(entry)));
    check_bytes(BUFFER_1, PACKET_BYTES, 8'h20, 1'b0, "MATCH_NOT_READY data");
    check_toggle(1'b1, "MATCH_NOT_READY");

    // 3. Halt set, sequence bits mismatch (device DATA1, host rewound to DATA0).
    rewind_host_toggle();
    run_halt_row(ROW_HALT_MISMATCH, BUFFER_2, 8'h30, 1'b1, "HALT_MISMATCH");

    // 4. Halt not set, mismatch, cannot accept -> ACK and discard (Table 8-6 row 3:
    //    "Function Can Accept Data" is N/A). If the device NAKs instead, arm a buffer
    //    so the transfer can end, and report the deviation.
    entry = endpoint_entry(1'b0, 1'b0, buffer_bytes, BUFFER_2);
    write_endpoint_entry(ep1_out, entry);
    clear_status();
    host = new_transfer(8'h40, "MISMATCH_NOT_READY");
    armed_for_retry = 1'b0;
    fork
      host.start(p_sequencer.host_sequencer);
      begin
        realtime deadline;
        deadline = $realtime + 500us;
        while (recorder.events.size() == 0 && $realtime < deadline) #1us;
        if (recorder.first_out_handshake() == "NAK") begin
          wait_naks(2, "MISMATCH_NOT_READY");
          arm_endpoint(ep1_out, buffer_bytes, BUFFER_2, armed);
          armed_for_retry = 1'b1;
        end
      end
    join
    handshake = recorder.first_out_handshake();
    // chipsalliance/usb2#183: the device NAKs this packet when no buffer is armed.
    if (handshake == "NAK") begin
      if (usb2_known_behavior("USB_OUT_HS", "chipsalliance/usb2#183",
            $sformatf("MISMATCH_NOT_READY: first OUT handshake NAK, Table 8-6 row 3 requires ACK, wire %p", recorder.events))) failures++;
    end else if (handshake != "ACK") begin
      fail($sformatf("MISMATCH_NOT_READY: first OUT handshake %s, expected ACK (Table 8-6 row 3), wire %p", handshake, recorder.events));
    end
    covered(ROW_MISMATCH_NOT_READY, handshake);
    if (host.transfer.status !== svt_sequence_item::ACCEPT) fail($sformatf("MISMATCH_NOT_READY: transfer status %s", host.transfer.status.name()));
    #5us;
    check_entry(armed_for_retry ? armed : entry, "MISMATCH_NOT_READY");
    check_toggle(1'b1, "MISMATCH_NOT_READY");
    check_bytes(BUFFER_2, PACKET_BYTES, 0, 1'b1, "MISMATCH_NOT_READY data discarded");
    check_no_interrupt("MISMATCH_NOT_READY");

    // 5. Halt not set, mismatch, can accept -> ACK and discard.
    if (!armed_for_retry) arm_endpoint(ep1_out, buffer_bytes, BUFFER_2, armed);
    rewind_host_toggle();
    clear_status();
    host = new_transfer(8'h50, "MISMATCH_READY");
    host.start(p_sequencer.host_sequencer);
    handshake = recorder.first_out_handshake();
    if (handshake != "ACK") fail($sformatf("MISMATCH_READY: first OUT handshake %s, expected ACK (Table 8-6 row 3)", handshake));
    covered(ROW_MISMATCH_READY, handshake);
    if (host.transfer.status !== svt_sequence_item::ACCEPT) fail($sformatf("MISMATCH_READY: transfer status %s", host.transfer.status.name()));
    #5us;
    check_error_code(ERROR_DATA_IGNORED_WRONG_DATA01, "MISMATCH_READY");
    check_entry(armed, "MISMATCH_READY");
    check_toggle(1'b1, "MISMATCH_READY");
    check_bytes(BUFFER_2, PACKET_BYTES, 0, 1'b1, "MISMATCH_READY data discarded");
    check_no_interrupt("MISMATCH_READY");

    // 6. Halt not set, match (DATA1), can accept -> ACK (or NYET at HS), data stored.
    clear_status();
    host = new_transfer(8'h60, "MATCH_READY");
    host.start(p_sequencer.host_sequencer);
    handshake = recorder.first_out_handshake();
    if (!(handshake inside {"ACK", "NYET"})) fail($sformatf("MATCH_READY: first OUT handshake %s, expected ACK or NYET", handshake));
    covered(ROW_MATCH_READY, handshake);
    if (host.transfer.status !== svt_sequence_item::ACCEPT) fail($sformatf("MATCH_READY: transfer status %s", host.transfer.status.name()));
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    read_endpoint_entry(ep1_out, entry);
    if (entry.active !== 1'b0) fail($sformatf("MATCH_READY: word not retired %s", describe_entry(entry)));
    check_bytes(BUFFER_2, PACKET_BYTES, 8'h60, 1'b0, "MATCH_READY data");
    check_toggle(1'b0, "MATCH_READY");

    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    completed = 1'b1;
    `uvm_info("USB_OUT_HS", $sformatf("Table 8-6 walk finished with %0d failed checks", failures), UVM_LOW)
  endtask
endclass
