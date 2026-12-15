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
//
// Interrupt IN transactions on DEV0 EP1 (USB 2.0 8.5.4, Figure 8-38; toggle
// rules of Figure 8-35 and 8.6.4):
//   1. No buffer armed: "the function returns a NAK handshake".
//   2. Halt set (entry S = 1, A = 0): "the function will return a STALL". The
//      halt is then cleared; the toggle has not moved since configuration, so it
//      is still DATA0 (checked in EPTOGGLE).
//   3. One 64-byte buffer is armed. The host's ACK to the DATA0 packet is lost
//      (SVT svt_usb_protocol_20_host_tx_ack_lost). The device must keep the
//      buffer (A, NBytes, offset), keep its toggle and not raise the endpoint
//      interrupt. On the next IN it must resend the same data with the same PID
//      (DATA0). This test then rewinds the host's sequence number so the retry
//      is accepted, which the device sees as the ACK it waited for.
//   4. After that ACK the buffer retires, the toggle flips, the interrupt is
//      raised, and the next buffer is sent as DATA1.
// +usb_int_in_scenario=halt_clear adds USB 2.0 9.4.5: after one more packet
// (toggle DATA1), the halt is cleared with a toggle reset (TR = 1, usb2#199);
// the next IN must get NAK and the next data must be DATA0.
// +usb_int_in_scenario=double_buffer repeats the lost-ACK check (8.6.4) with
// EP1 IN double-buffered (EPBUFCFG): the device must resend buffer 0 and keep
// EPINUSE until the ACK, then send buffer 1 as DATA1.
// +usb_int_in_scenario=double_buffer_response repeats Table 8-4 (8.4.6.1) with
// EP1 IN double-buffered; the device answers from the buffer in use (EPINUSE):
//   CP1. EPINUSE=0, buffer 0 halted, buffer 1 armed: STALL.
//   CP2. EPINUSE=1, buffer 1 halted, buffer 0 armed: STALL.
//   CP3. EPINUSE=1, buffer 1 not armed, buffer 0 armed: NAK ("function can't
//        transmit data"); after firmware arms buffer 1 its data goes out (DATA0),
//        EPINUSE moves to 0, and buffer 0 then goes out as DATA1.
//   No STALL or NAK changes a word, EPINUSE, EPTOGGLE or the interrupt.
// A link-monitor recorder checks every device response and host handshake.

// Records, for IN tokens to one device endpoint, the device response (DATAx with
// payload, NAK or STALL) and the host handshake that follows a data packet.
class usb_int_in_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_int_in_recorder)

  int unsigned device_address;
  int unsigned endpoint_number;
  bit target_in;
  bit data_open;
  string responses[$];
  string handshakes[$];
  byte unsigned payloads[$][$];

  function new(string name = "usb_int_in_recorder");
    super.new(name);
  endfunction

  function void close_data(string handshake);
    if (data_open) begin
      handshakes.push_back(handshake);
      data_open = 1'b0;
    end
  endfunction

  // Host packets: tokens and the host handshake.
  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    pid = pkt.get_pid_name_val();
    if (pkt.pid_type == svt_usb_packet::TOKEN) begin
      close_data("NONE");
      target_in = pid == svt_usb_packet::IN && pkt.device_address == device_address && pkt.ept_num == endpoint_number;
    end else if (pkt.pid_type == svt_usb_packet::HANDSHAKE && data_open) begin
      close_data(pid.name());
    end
  endfunction

  // Device packets: the response to a target IN token.
  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    byte unsigned data[$];

    if (!target_in) begin
      return;
    end
    target_in = 1'b0;
    responses.push_back(pkt.get_pid_name_val().name());
    if (pkt.pid_type == svt_usb_packet::DATA) begin
      if (pkt.payload != null) begin
        for (int unsigned i = 0; i < pkt.get_payload_byte_count(); i++) begin
          data.push_back(pkt.payload.get_byte_val(pkt.payload_offset + i));
        end
      end
      payloads.push_back(data);
      data_open = 1'b1;
    end
  endfunction
endclass

// Drops exactly one host ACK, the first one after arm(), and counts it.
class usb_int_in_single_ack_lost extends svt_usb_protocol_20_host_tx_ack_lost;
  `uvm_object_utils(usb_int_in_single_ack_lost)

  bit armed;
  int unsigned dropped;

  function new(string name = "usb_int_in_single_ack_lost");
    super.new(name);
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(svt_usb_protocol component, int chan_id, svt_usb_packet packet,
                                                       svt_usb_transaction transaction, int packet_ix, svt_usb_transfer transfer,
                                                       int transaction_ix, ref bit drop);
    if (!armed || packet.pid_name != svt_usb_packet::ACK) begin
      return;
    end
    super.pre_usb_20_packet_out_port_put(component, chan_id, packet, transaction, packet_ix, transfer, transaction_ix, drop);
    if (drop) begin
      dropped++;
      armed = 1'b0;
    end
  endfunction
endclass

// One interrupt IN transfer confined to one (micro)frame; returns its outcome
// instead of requiring success, so NAK and STALL windows can be probed.
class usb_int_in_probe_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_int_in_probe_host_seq)

  usb_endpoint_cfg target_endpoint;
  int unsigned payload_byte_count;
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  string transfer_label = "Interrupt IN probe";
  svt_sequence_item::status_enum status;
  bit [31:0] results;
  byte unsigned data[$];

  function new(string name = "usb_int_in_probe_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    svt_usb_transfer transfer;
    svt_usb_transfer completed_transfer;
    uvm_sequence_item response;
    uvm_object completed_object;
    string failure_reason;
    int unsigned microframe;
    bit [3:0] ep_number;

    data.delete();
    resolve_host_context(1'b1);
    ep_number = 4'(target_endpoint.ep_number);
    microframe = shared_status.local_host_status.micro_frame_count + 2;
    transfer = svt_usb_transfer::type_id::create(transfer_label);
    begin_transfer_watch(transfer_label, 500us);
    start_item(transfer, -1, p_sequencer.xfer_sequencer);
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(0, target_endpoint.anchor_index, 0);
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    transfer.reasonable_end_uframe_bus_interval.constraint_mode(0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
          device_address == local::device_address;
          endpoint_number == ep_number;
          payload_intended_byte_count == local::payload_byte_count;
          aligned_transfer_ends_with_zero_length == 0;
          start_uframe_bus_interval == int'(microframe);
          end_uframe_bus_interval == int'(microframe);
        }) begin
      `uvm_fatal("USB_INT_IN", $sformatf("Unable to randomize %s", transfer_label))
    end
    finish_item(transfer);
    get_response(response, transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != transfer.get_sequence_id()) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s received an invalid routed response", transfer_label))
    end
    end_transfer_watch(completed_object);
    check_transfer_correlation(transfer_label, transfer, completed_object);
    if (!cast_completed_transfer(completed_object, completed_transfer, failure_reason)) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s completion rejected: %s", transfer_label, failure_reason))
    end
    status = completed_transfer.status;
    results = completed_transfer.results_status;
    if (completed_transfer.payload != null) begin
      for (int unsigned i = 0; i < completed_transfer.completed_payload_bytes(); i++) begin
        data.push_back(completed_transfer.payload.data[i]);
      end
    end
    completed = 1'b1;
    `uvm_info("USB_INT_IN", $sformatf("%s: status=%s results=0x%0h bytes=%0d", transfer_label, status.name(), results, data.size()), UVM_LOW)
  endtask
endclass

class usb_interrupt_in_handshake_seq extends usb_base_seq;
  `uvm_object_utils(usb_interrupt_in_handshake_seq)

  localparam logic [31:0] BUFFER_OFFSET = 32'h0000_0400;
  localparam int unsigned PACKET_BYTES = 64;

  bit completed;
  // "handshake" (default), "halt_clear", "double_buffer" or "double_buffer_response"
  // (+usb_int_in_scenario=...).
  string scenario = "handshake";
  usb_endpoint_cfg ep1_in;
  usb_int_in_recorder recorder;
  usb_int_in_single_ack_lost ack_lost;

  function new(string name = "usb_interrupt_in_handshake_seq");
    super.new(name);
  endfunction

  task probe(string label, output usb_int_in_probe_host_seq probe_seq);
    probe_seq = usb_int_in_probe_host_seq::type_id::create(label);
    probe_seq.target_endpoint = ep1_in;
    probe_seq.payload_byte_count = PACKET_BYTES;
    probe_seq.device_address = p_sequencer.cfg.device_address;
    probe_seq.transfer_label = label;
    probe_seq.start(p_sequencer.host_sequencer);
  endtask

  // Fill one packet with base, base+1, ... and arm it as an interrupt IN buffer.
  task load_packet(logic [7:0] base, usb_ep_entry_t entry, output usb_ep_entry_t armed);
    logic [31:0] word;

    for (int unsigned offset = 0; offset < PACKET_BYTES; offset += 4) begin
      for (int unsigned lane = 0; lane < 4; lane++) begin
        word[8 * lane +: 8] = base + 8'(offset + lane);
      end
      write32(device_sram_target(), BUFFER_OFFSET + offset, word);
    end
    armed = entry;
    write_endpoint_entry(ep1_in, armed);
    `uvm_info("USB_INT_IN", $sformatf("Armed EP1 IN: %s", describe_entry(armed)), UVM_LOW)
  endtask

  task check_toggle(bit expected, string label);
    logic [31:0] toggles;

    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
    if (((toggles & ep1_in.csr_bit_mask()) != 0) !== expected) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: EPTOGGLE.EP1IN expected %0b, EPTOGGLE=0x%08h", label, expected, toggles))
    end
  endtask

  task check_no_interrupt(string label);
    logic [31:0] pending;

    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
    if ((pending & endpoint_intstat_mask(ep1_in)) != 0) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: EP1 IN interrupt raised, INTSTAT=0x%08h", label, pending))
    end
  endtask

  function void check_payload(int unsigned index, logic [7:0] base, string label);
    if (recorder.payloads.size() <= index || recorder.payloads[index].size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: data packet %0d missing or not %0d bytes", label, index, PACKET_BYTES))
    end
    foreach (recorder.payloads[index][i]) begin
      if (recorder.payloads[index][i] != base + 8'(i)) begin
        `uvm_fatal("USB_INT_IN", $sformatf("%s: byte %0d is 0x%02h, expected 0x%02h", label, i, recorder.payloads[index][i], base + 8'(i)))
      end
    end
  endfunction

  task rewind_host_toggle();
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;
    int unsigned address;

    address = p_sequencer.cfg.device_address;
    reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("reset_ep1_in_seqnum");
    if (!reset_seqnum.randomize() with {
          dev_add == local::address;
          ep_number == 1;
          dir_seq == svt_usb_types::IN;
        }) begin
      `uvm_fatal("USB_INT_IN", "Unable to randomize the endpoint sequence number reset")
    end
    reset_seqnum.start(p_sequencer.host_sequencer.prot_service_sequencer);
    `uvm_info("USB_INT_IN", "Host EP1 IN sequence number reset to DATA0", UVM_LOW)
  endtask

  // Wire record so far: DATA0 (no ACK), DATA0 (same data, ACK), DATA1 (ACK).
  function void check_wire_record();
    int unsigned responses;

    `uvm_info("USB_INT_IN", $sformatf("EP1 IN wire record: responses=%p handshakes=%p", recorder.responses, recorder.handshakes), UVM_LOW)
    if (recorder.handshakes.size() != 3 || recorder.payloads.size() != 3) begin
      `uvm_fatal("USB_INT_IN", $sformatf("Expected three EP1 IN data packets; responses=%p handshakes=%p", recorder.responses, recorder.handshakes))
    end
    responses = recorder.responses.size();
    if (recorder.responses[responses - 3] != "DATA0" || recorder.responses[responses - 2] != "DATA0" ||
        recorder.responses[responses - 1] != "DATA1") begin
      `uvm_fatal("USB_INT_IN", $sformatf("Data PIDs %p: the retry must repeat DATA0, the next packet must be DATA1", recorder.responses))
    end
    if (recorder.handshakes[0] != "NONE" || recorder.handshakes[1] != "ACK" || recorder.handshakes[2] != "ACK") begin
      `uvm_fatal("USB_INT_IN", $sformatf("Host handshakes %p, expected NONE, ACK, ACK", recorder.handshakes))
    end
    check_payload(0, 8'h20, "First DATA0");
    check_payload(1, 8'h20, "Retried DATA0");
    check_payload(2, 8'h60, "DATA1");
  endfunction

  // USB 2.0 9.4.5: ClearFeature(ENDPOINT_HALT) on an endpoint that uses data
  // toggles always reinitializes the toggle to DATA0. One more packet leaves the
  // toggle at DATA1; firmware then clears the halt with a toggle reset (TR = 1)
  // on the interrupt endpoint's entry, keeping its type bits (T = 1, RF = 1),
  // as PG 4.2.3 requires since usb2#199: TR always resets the toggle to DATA0
  // and bit 27 is only RF. The next IN with no buffer must get NAK and leave
  // EPTOGGLE at 0, and the next data packet must be DATA0.
  task run_halt_clear();
    usb_int_in_probe_host_seq probe_seq;
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    int unsigned responses;

    entry = endpoint_entry(1'b1, 1'b0, PACKET_BYTES, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    load_packet(8'h80, entry, armed);
    probe("IN_DATA0_BEFORE_HALT", probe_seq);
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_DATA0_BEFORE_HALT: status=%s bytes=%0d", probe_seq.status.name(), probe_seq.data.size()))
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    clear_endpoint_interrupt(ep1_in);
    check_toggle(1'b1, "Before halt clear");

    entry = endpoint_entry(1'b0, 1'b1, 0, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    write_endpoint_entry(ep1_in, entry);
    entry.stall = 1'b0;
    entry.toggle_reset = 1'b1;
    write_endpoint_entry(ep1_in, entry);
    `uvm_info("USB_INT_IN", $sformatf("Halt cleared with toggle reset: %s", describe_entry(entry)), UVM_LOW)
    rewind_host_toggle();
    probe("IN_AFTER_HALT_CLEAR", probe_seq);
    responses = recorder.responses.size();
    if (responses == 0 || recorder.responses[responses - 1] != "NAK") begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_AFTER_HALT_CLEAR: expected NAK, device responses %p, results=0x%0h", recorder.responses, probe_seq.results))
    end
    check_toggle(1'b0, "After halt clear");

    entry = endpoint_entry(1'b1, 1'b0, PACKET_BYTES, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    load_packet(8'hA0, entry, armed);
    probe("IN_DATA0_AFTER_HALT_CLEAR", probe_seq);
    responses = recorder.responses.size();
    if (probe_seq.status != svt_sequence_item::ACCEPT || recorder.responses[responses - 1] != "DATA0") begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_DATA0_AFTER_HALT_CLEAR: status=%s responses=%p", probe_seq.status.name(), recorder.responses))
    end
    check_payload(recorder.payloads.size() - 1, 8'hA0, "DATA0 after halt clear");
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    check_toggle(1'b1, "After DATA0 following halt clear");
  endtask

  // Fill one 64-byte packet at a buffer offset with base, base+1, ...
  task fill_packet(logic [31:0] offset, logic [7:0] base);
    logic [31:0] word;

    for (int unsigned i = 0; i < PACKET_BYTES; i += 4) begin
      for (int unsigned lane = 0; lane < 4; lane++) begin
        word[8 * lane +: 8] = base + 8'(i + lane);
      end
      write32(device_sram_target(), offset + i, word);
    end
  endtask

  task check_in_use(bit expected, string label);
    logic [31:0] in_use;

    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, in_use);
    if (((in_use & ep1_in.csr_bit_mask()) != 0) !== expected) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: EPINUSE.EP1IN expected %0b, EPINUSE=0x%08h", label, expected, in_use))
    end
  endtask

  // Double-buffered EP1 IN (PG EPBUFCFG/EPINUSE). The host ACK to buffer 0's
  // DATA0 is lost: the device must keep buffer 0 selected and armed and resend
  // the same data with the same PID (8.6.4, Figure 8-35); only the ACK may move
  // it to buffer 1, which then goes out as DATA1.
  task run_double_buffer();
    usb_int_in_probe_host_seq probe_seq;
    usb_ep_entry_t armed[2];
    usb_ep_entry_t retired;
    int unsigned first;
    int unsigned responses;

    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, ep1_in.csr_bit_mask());
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, 32'h0);
    check_toggle(1'b0, "Before double buffer");
    for (int unsigned b = 0; b < 2; b++) begin
      fill_packet(BUFFER_OFFSET + b * PACKET_BYTES, b == 0 ? 8'h20 : 8'h60);
      armed[b] = endpoint_entry(1'b1, 1'b0, PACKET_BYTES, BUFFER_OFFSET + b * PACKET_BYTES);
      armed[b].ep_type = 1'b1;
      armed[b].toggle_value = 1'b1;
      write_endpoint_entry(ep1_in, armed[b], b);
    end
    first = recorder.payloads.size();

    ack_lost.armed = 1'b1;
    probe("IN_BUFFER0_ACK_LOST", probe_seq);
    if (ack_lost.dropped != 1) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_BUFFER0_ACK_LOST: %0d host ACKs dropped, expected 1", ack_lost.dropped))
    end
    #5us;
    check_endpoint_entry_writeback(ep1_in, armed[0], "Buffer 0 after lost ACK", 0);
    check_endpoint_entry_writeback(ep1_in, armed[1], "Buffer 1 after lost ACK", 1);
    check_in_use(1'b0, "After lost ACK");
    check_toggle(1'b0, "After lost ACK");
    check_no_interrupt("After lost ACK");

    rewind_host_toggle();
    probe("IN_BUFFER0_RETRY", probe_seq);
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_BUFFER0_RETRY: status=%s bytes=%0d", probe_seq.status.name(), probe_seq.data.size()))
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    retired = armed[0];
    retired.active = 1'b0;
    retired.nbytes = 0;
    retired.buffer_offset += 1;
    check_endpoint_entry_writeback(ep1_in, retired, "Buffer 0 after retried packet ACK", 0);
    check_endpoint_entry_writeback(ep1_in, armed[1], "Buffer 1 after buffer 0 ACK", 1);
    check_in_use(1'b1, "After buffer 0 ACK");
    check_toggle(1'b1, "After buffer 0 ACK");
    clear_endpoint_interrupt(ep1_in);

    probe("IN_BUFFER1", probe_seq);
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_BUFFER1: status=%s bytes=%0d", probe_seq.status.name(), probe_seq.data.size()))
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    retired = armed[1];
    retired.active = 1'b0;
    retired.nbytes = 0;
    retired.buffer_offset += 1;
    check_endpoint_entry_writeback(ep1_in, retired, "Buffer 1 after ACK", 1);
    check_in_use(1'b0, "After buffer 1 ACK");
    check_toggle(1'b0, "After buffer 1 ACK");
    clear_endpoint_interrupt(ep1_in);

    `uvm_info("USB_INT_IN", $sformatf("EP1 IN wire record: responses=%p handshakes=%p", recorder.responses, recorder.handshakes), UVM_LOW)
    responses = recorder.responses.size();
    if (recorder.payloads.size() != first + 3 || recorder.responses[responses - 3] != "DATA0" ||
        recorder.responses[responses - 2] != "DATA0" || recorder.responses[responses - 1] != "DATA1" ||
        recorder.handshakes[first] != "NONE" || recorder.handshakes[first + 1] != "ACK" || recorder.handshakes[first + 2] != "ACK") begin
      `uvm_fatal("USB_INT_IN", $sformatf("Expected DATA0 (no ACK), DATA0 (ACK), DATA1 (ACK); responses=%p handshakes=%p",
        recorder.responses, recorder.handshakes))
    end
    check_payload(first, 8'h20, "Buffer 0 first DATA0");
    check_payload(first + 1, 8'h20, "Buffer 0 retried DATA0");
    check_payload(first + 2, 8'h60, "Buffer 1 DATA1");
    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, 32'h0);
  endtask

  function usb_ep_entry_t int_entry(bit active, bit stall, int unsigned buffer);
    int_entry = endpoint_entry(active, stall, active ? PACKET_BYTES : 0, BUFFER_OFFSET + buffer * PACKET_BYTES);
    int_entry.ep_type = 1'b1;
    int_entry.toggle_value = 1'b1;
  endfunction

  // One IN probe that must get a handshake (STALL or NAK) with no state change.
  task probe_handshake(string label, string expected, usb_ep_entry_t word0, usb_ep_entry_t word1, bit in_use, bit toggle);
    usb_int_in_probe_host_seq probe_seq;
    int unsigned responses;

    probe(label, probe_seq);
    responses = recorder.responses.size();
    if (responses == 0 || recorder.responses[responses - 1] != expected || probe_seq.data.size() != 0 ||
        (expected == "STALL" && probe_seq.results[4] !== 1'b1)) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: expected %s (Table 8-4), device responses %p, host bytes %0d, results=0x%0h",
        label, expected, recorder.responses, probe_seq.data.size(), probe_seq.results))
    end
    #5us;
    check_endpoint_entry_writeback(ep1_in, word0, {label, ": buffer 0"}, 0);
    check_endpoint_entry_writeback(ep1_in, word1, {label, ": buffer 1"}, 1);
    check_in_use(in_use, label);
    check_toggle(toggle, label);
    check_no_interrupt(label);
  endtask

  task probe_data(string label, logic [7:0] base, int unsigned buffer, string pid);
    usb_int_in_probe_host_seq probe_seq;
    int unsigned responses;

    probe(label, probe_seq);
    responses = recorder.responses.size();
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES ||
        recorder.responses[responses - 1] != pid) begin
      `uvm_fatal("USB_INT_IN", $sformatf("%s: expected %s from buffer %0d, status=%s bytes=%0d responses=%p",
        label, pid, buffer, probe_seq.status.name(), probe_seq.data.size(), recorder.responses))
    end
    foreach (probe_seq.data[i]) begin
      if (probe_seq.data[i] != base + 8'(i)) begin
        `uvm_fatal("USB_INT_IN", $sformatf("%s: byte %0d is 0x%02h, expected 0x%02h (buffer %0d)", label, i, probe_seq.data[i], base + 8'(i), buffer))
      end
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    clear_endpoint_interrupt(ep1_in);
  endtask

  // Table 8-4 with EP1 IN double-buffered (see the header).
  task run_double_buffer_response();
    usb_ep_entry_t retired;

    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, ep1_in.csr_bit_mask());
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, 32'h0);
    check_toggle(1'b0, "Before double buffer response");
    fill_packet(BUFFER_OFFSET, 8'h20);
    fill_packet(BUFFER_OFFSET + PACKET_BYTES, 8'h60);

    // CP1: buffer 0 in use and halted.
    write_endpoint_entry(ep1_in, int_entry(1'b0, 1'b1, 0), 0);
    write_endpoint_entry(ep1_in, int_entry(1'b1, 1'b0, 1), 1);
    probe_handshake("CP1_BUFFER0_HALTED", "STALL", int_entry(1'b0, 1'b1, 0), int_entry(1'b1, 1'b0, 1), 1'b0, 1'b0);
    rewind_host_toggle();

    // CP2: buffer 1 in use and halted.
    write_endpoint_entry(ep1_in, int_entry(1'b1, 1'b0, 0), 0);
    write_endpoint_entry(ep1_in, int_entry(1'b0, 1'b1, 1), 1);
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, ep1_in.csr_bit_mask());
    probe_handshake("CP2_BUFFER1_HALTED", "STALL", int_entry(1'b1, 1'b0, 0), int_entry(1'b0, 1'b1, 1), 1'b1, 1'b0);
    rewind_host_toggle();

    // CP3: buffer 1 in use and not armed, buffer 0 armed.
    write_endpoint_entry(ep1_in, int_entry(1'b0, 1'b0, 1), 1);
    probe_handshake("CP3_BUFFER1_NOT_ARMED", "NAK", int_entry(1'b1, 1'b0, 0), int_entry(1'b0, 1'b0, 1), 1'b1, 1'b0);
    write_endpoint_entry(ep1_in, int_entry(1'b1, 1'b0, 1), 1);
    probe_data("CP3_BUFFER1_DATA0", 8'h60, 1, "DATA0");
    retired = int_entry(1'b1, 1'b0, 1);
    retired.active = 1'b0;
    retired.nbytes = 0;
    retired.buffer_offset += 1;
    check_endpoint_entry_writeback(ep1_in, retired, "CP3 buffer 1 after ACK", 1);
    check_endpoint_entry_writeback(ep1_in, int_entry(1'b1, 1'b0, 0), "CP3 buffer 0 after buffer 1 ACK", 0);
    check_in_use(1'b0, "CP3 after buffer 1 ACK");
    check_toggle(1'b1, "CP3 after buffer 1 ACK");
    probe_data("CP3_BUFFER0_DATA1", 8'h20, 0, "DATA1");
    check_in_use(1'b1, "CP3 after buffer 0 ACK");
    check_toggle(1'b0, "CP3 after buffer 0 ACK");
    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, 32'h0);
  endtask

  virtual task body();
    usb_int_in_probe_host_seq probe_seq;
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    usb_ep_entry_t retired;
    svt_usb_agent host_agent;
    int unsigned responses;

    completed = 0;
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    if (ep1_in.transfer_type != USB_TRANSFER_TYPE_INTERRUPT || ep1_in.max_packet_size != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", "EP1 IN must be a 64-byte interrupt endpoint")
    end
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_INT_IN", "Missing SVT host agent link monitor")
    end
    check_buffer_clear_of_endpoint_list("Interrupt IN", BUFFER_OFFSET, 2 * PACKET_BYTES);
    clear_endpoint_interrupt(ep1_in);
    recorder = usb_int_in_recorder::type_id::create("int_in_recorder");
    recorder.device_address = p_sequencer.cfg.device_address;
    recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
    ack_lost = usb_int_in_single_ack_lost::type_id::create("int_in_ack_lost");
    uvm_callbacks#(svt_usb_protocol)::add(host_agent.prot, ack_lost);
    if (scenario == "double_buffer_response") begin
      run_double_buffer_response();
      uvm_callbacks#(svt_usb_protocol)::delete(host_agent.prot, ack_lost);
      uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
      completed = 1;
      `uvm_info("USB_INT_IN", "Interrupt IN scenario double_buffer_response complete", UVM_LOW)
      return;
    end
    if (scenario == "double_buffer") begin
      run_double_buffer();
      uvm_callbacks#(svt_usb_protocol)::delete(host_agent.prot, ack_lost);
      uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
      completed = 1;
      `uvm_info("USB_INT_IN", "Interrupt IN scenario double_buffer complete", UVM_LOW)
      return;
    end

    // 1. Nothing armed: NAK.
    write_endpoint_entry(ep1_in, endpoint_entry(1'b0, 1'b0, 0, BUFFER_OFFSET));
    probe("IN_NOT_ARMED", probe_seq);
    responses = recorder.responses.size();
    if (responses == 0 || recorder.responses[responses - 1] != "NAK" || probe_seq.data.size() != 0) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_NOT_ARMED: expected NAK, device responses %p, host bytes %0d", recorder.responses, probe_seq.data.size()))
    end

    // 2. Halt set: STALL. The device toggle has not moved since configuration.
    check_toggle(1'b0, "Before halt");
    entry = endpoint_entry(1'b0, 1'b1, 0, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    write_endpoint_entry(ep1_in, entry);
    probe("IN_HALTED", probe_seq);
    responses = recorder.responses.size();
    if (responses == 0 || recorder.responses[responses - 1] != "STALL" || probe_seq.results[4] !== 1'b1) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_HALTED: expected STALL, device responses %p, results=0x%0h", recorder.responses, probe_seq.results))
    end
    // Halt cleared. The toggle is still DATA0, so no TR is needed here.
    entry.stall = 1'b0;
    write_endpoint_entry(ep1_in, entry);
    rewind_host_toggle();
    check_toggle(1'b0, "After halt clear");

    // 3. One buffer, no TR; the host ACK to its first data packet is lost.
    entry = endpoint_entry(1'b1, 1'b0, PACKET_BYTES, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    load_packet(8'h20, entry, armed);
    ack_lost.armed = 1'b1;
    probe("IN_DATA0_ACK_LOST", probe_seq);
    if (ack_lost.dropped != 1) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_DATA0_ACK_LOST: %0d host ACKs dropped, expected 1", ack_lost.dropped))
    end
    #5us;
    check_endpoint_entry_writeback(ep1_in, armed, "After lost ACK");
    check_toggle(1'b0, "After lost ACK");
    check_no_interrupt("After lost ACK");

    // The retry: same data, same PID (DATA0). The host sequence number is
    // rewound so the host accepts it and sends ACK.
    rewind_host_toggle();
    probe("IN_DATA0_RETRY", probe_seq);
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_DATA0_RETRY: host did not receive the retried packet: status=%s bytes=%0d", probe_seq.status.name(), probe_seq.data.size()))
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    retired = armed;
    retired.active = 1'b0;
    retired.nbytes = 0;
    retired.buffer_offset += 1;
    check_endpoint_entry_writeback(ep1_in, retired, "After retried packet ACK");
    check_toggle(1'b1, "After retried packet ACK");
    clear_endpoint_interrupt(ep1_in);

    // 4. Next buffer goes out as DATA1.
    entry = endpoint_entry(1'b1, 1'b0, PACKET_BYTES, BUFFER_OFFSET);
    entry.ep_type = 1'b1;
    entry.toggle_value = 1'b1;
    load_packet(8'h60, entry, armed);
    probe("IN_DATA1", probe_seq);
    if (probe_seq.status != svt_sequence_item::ACCEPT || probe_seq.data.size() != PACKET_BYTES) begin
      `uvm_fatal("USB_INT_IN", $sformatf("IN_DATA1: status=%s bytes=%0d", probe_seq.status.name(), probe_seq.data.size()))
    end
    wait_for_endpoint_interrupt(ep1_in, p_sequencer.cfg.link_timeout);
    check_toggle(1'b0, "After DATA1 packet");
    clear_endpoint_interrupt(ep1_in);
    check_wire_record();
    if (scenario == "halt_clear") begin
      run_halt_clear();
    end
    uvm_callbacks#(svt_usb_protocol)::delete(host_agent.prot, ack_lost);
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);

    completed = 1;
    `uvm_info("USB_INT_IN", $sformatf("Interrupt IN scenario %s complete", scenario), UVM_LOW)
  endtask
endclass

// USB 2.0 8.5.4 interrupt IN on DEV0 EP1 (usb_interrupt_in_handshake_seq).
class usb_interrupt_in_handshake_test extends usb_init_test;
  `uvm_component_utils(usb_interrupt_in_handshake_test)

  function new(string name = "usb_interrupt_in_handshake_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  // EP1 interrupt IN and OUT, 64-byte packets, interval 1 (as usb_periodic_test).
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.endpoint_cfgs.delete();
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_interrupt_in", 1, USB_DIRECTION_IN, USB_TRANSFER_TYPE_INTERRUPT, 64, 1, 1'b1, 0, 0)));
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_interrupt_out", 1, USB_DIRECTION_OUT, USB_TRANSFER_TYPE_INTERRUPT, 64, 1, 1'b1, 0, 0)));
  endfunction

  task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_interrupt_in_handshake_seq scenario;

    phase.raise_objection(this);
    env.wait_for_reset();
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_INT_IN_TEST", "INIT did not complete")
    end
    scenario = usb_interrupt_in_handshake_seq::type_id::create("scenario");
    void'($value$plusargs("usb_int_in_scenario=%s", scenario.scenario));
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    phase.drop_objection(this);
  endtask
endclass
