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

// USB 2.0 8.5.1 PING flow control on DEV0 EP1 bulk OUT at high speed, with the device
// state machines of Figure 8-28 (Dev_HS_ping) and Figure 8-29 (Dev_HS_BCO) and the
// December 2000 errata that adds STALL to the allowed PING responses:
//   1. OUT accepted with no room left for another wMaxPacketSize -> NYET; the host
//      then PINGs; no space -> NAK; after firmware arms a buffer -> ACK, and the
//      next OUT/DATA is accepted.
//   2. A PINGed endpoint that firmware halts (S = 1, A = 0) answers the next PING
//      with STALL; the transfer ends STALLed with no data stored.
//   3. After the halt is cleared (endpoint word and SVT clear_ep_halt service),
//      the next OUT is accepted.
class usb_ping_flow_seq extends usb_out_handshake_seq;
  `uvm_object_utils(usb_ping_flow_seq)

  typedef enum {
    PING_STEP_NYET,
    PING_STEP_NAK,
    PING_STEP_ACK_THEN_OUT,
    PING_STEP_STALL,
    PING_STEP_RECOVERY
  } ping_step_e;

  ping_step_e sampled_step;

  covergroup ping_cg;
    option.per_instance = 1;
    step_cp: coverpoint sampled_step;
  endgroup

  function new(string name = "usb_ping_flow_seq");
    super.new(name);
    ping_cg = new();
  endfunction

  function void covered_step(ping_step_e step);
    sampled_step = step;
    ping_cg.sample();
    `uvm_info("USB_PING", $sformatf("Covered %s, wire %p", step.name(), recorder.events), UVM_LOW)
  endfunction

  function int unsigned index_of(string event_name, int unsigned start = 0);
    for (int unsigned index = start; index < recorder.events.size(); index++) begin
      if (recorder.events[index] == event_name) return index;
    end
    return recorder.events.size();
  endfunction

  virtual task body();
    usb_out_handshake_host_seq host;
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    int unsigned mps;
    int unsigned nyet_index;
    int unsigned nak_index;
    int unsigned ack_index;
    int unsigned out_index;

    completed = 1'b0;
    failures = 0;
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    mps = ep1_out.max_packet_size;
    buffer_bytes = 2 * mps;
    check_buffer_clear_of_endpoint_list("PING buffer 1", BUFFER_1, buffer_bytes);
    check_buffer_clear_of_endpoint_list("PING buffer 2", BUFFER_2, buffer_bytes);
    fill_endpoint_buffer(BUFFER_1, buffer_bytes, SENTINEL);
    fill_endpoint_buffer(BUFFER_2, buffer_bytes, SENTINEL);
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_PING", "Missing SVT host agent link monitor")
    end
    recorder = usb_out_handshake_recorder::type_id::create("ping_recorder");
    recorder.device_address = p_sequencer.cfg.init_device_address(0);
    recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
    check_toggle(1'b0, "Initial");

    // 1. One wMaxPacketSize buffer, then a (wMaxPacketSize + 32)-byte transfer.
    arm_endpoint(ep1_out, mps, BUFFER_1, armed);
    clear_status();
    host = new_transfer(8'h11, "NYET_THEN_PING");
    host.payload_byte_count = mps + PACKET_BYTES;
    fork
      host.start(p_sequencer.host_sequencer);
      begin
        realtime deadline;
        deadline = $realtime + 500us;
        while (recorder.count("PING:NAK") < 2 && $realtime < deadline) #1us;
        if (recorder.count("PING:NAK") < 2) begin
          `uvm_fatal("USB_PING", $sformatf("NYET_THEN_PING: expected repeated PING:NAK with no buffer, wire %p", recorder.events))
        end
        read_endpoint_entry(ep1_out, entry);
        if (entry.active !== 1'b0 || entry.nbytes !== 0) fail($sformatf("NYET_THEN_PING: full buffer not retired %s", describe_entry(entry)));
        check_bytes(BUFFER_1, mps, 8'h11, 1'b0, "NYET_THEN_PING first packet");
        arm_endpoint(ep1_out, buffer_bytes, BUFFER_2, armed);
      end
    join
    nyet_index = index_of("OUT:DATA0:NYET");
    nak_index = index_of("PING:NAK", nyet_index);
    ack_index = index_of("PING:ACK", nak_index);
    out_index = index_of("OUT:DATA1:ACK", ack_index);
    if (nyet_index != 0) fail($sformatf("NYET_THEN_PING: first packet not answered NYET (8.5.1: accepted, no room for wMaxPacketSize), wire %p", recorder.events));
    else covered_step(PING_STEP_NYET);
    if (nak_index >= recorder.events.size()) fail($sformatf("NYET_THEN_PING: no PING:NAK after NYET, wire %p", recorder.events));
    else covered_step(PING_STEP_NAK);
    if (ack_index >= recorder.events.size() || out_index >= recorder.events.size() || out_index != ack_index + 1 ||
        out_index != recorder.events.size() - 1) begin
      fail($sformatf("NYET_THEN_PING: expected PING:ACK then OUT:DATA1:ACK at the end, wire %p", recorder.events));
    end else begin
      covered_step(PING_STEP_ACK_THEN_OUT);
    end
    foreach (recorder.events[index]) begin
      if (index > nyet_index && index < out_index && recorder.events[index].substr(0, 2) == "OUT") begin
        fail($sformatf("NYET_THEN_PING: OUT/DATA sent before PING:ACK (Figure 8-27), wire %p", recorder.events));
      end
    end
    if (host.transfer.status !== svt_sequence_item::ACCEPT) fail($sformatf("NYET_THEN_PING: transfer status %s", host.transfer.status.name()));
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    check_bytes(BUFFER_2, PACKET_BYTES, 8'h11, 1'b0, "NYET_THEN_PING second packet");
    check_toggle(1'b0, "NYET_THEN_PING");

    // 2. Host PINGs an endpoint with no buffer; firmware halts it; PING -> STALL.
    fill_endpoint_buffer(BUFFER_1, buffer_bytes, SENTINEL);
    write_endpoint_entry(ep1_out, endpoint_entry(1'b0, 1'b0, buffer_bytes, BUFFER_1));
    clear_status();
    host = new_transfer(8'h22, "PING_STALL");
    fork
      host.start(p_sequencer.host_sequencer);
      begin
        wait_naks(2, "PING_STALL");
        entry = endpoint_entry(1'b0, 1'b1, 0, BUFFER_1);
        write_endpoint_entry(ep1_out, entry);
        `uvm_info("USB_PING", "EP1 OUT halted while the host is PINGing", UVM_LOW)
      end
    join
    if (recorder.events.size() == 0 || recorder.events[recorder.events.size() - 1] != "PING:STALL") begin
      fail($sformatf("PING_STALL: last handshake is not PING:STALL (Figure 8-28 ep_trouble), wire %p", recorder.events));
    end else begin
      covered_step(PING_STEP_STALL);
    end
    if (host.transfer.status !== svt_sequence_item::ABORTED || host.transfer.results_status[RESULTS_STALL_BIT] !== 1'b1) begin
      fail($sformatf("PING_STALL: expected STALL, status=%s results=0x%0h", host.transfer.status.name(), host.transfer.results_status));
    end
    check_error_code(ERROR_SENT_STALL, "PING_STALL");
    check_entry(entry, "PING_STALL");
    check_toggle(1'b0, "PING_STALL");
    check_bytes(BUFFER_1, PACKET_BYTES, 0, 1'b1, "PING_STALL no data stored");
    check_no_interrupt("PING_STALL");

    // 3. Clear the halt on both sides; the next OUT is accepted.
    arm_endpoint(ep1_out, buffer_bytes, BUFFER_1, armed);
    clear_host_halt();
    clear_status();
    host = new_transfer(8'h33, "RECOVERY");
    host.start(p_sequencer.host_sequencer);
    if (host.transfer.status !== svt_sequence_item::ACCEPT || recorder.count("OUT:DATA0:ACK") != 1) begin
      fail($sformatf("RECOVERY: status %s, wire %p", host.transfer.status.name(), recorder.events));
    end else begin
      covered_step(PING_STEP_RECOVERY);
    end
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    check_bytes(BUFFER_1, PACKET_BYTES, 8'h33, 1'b0, "RECOVERY data");
    check_toggle(1'b1, "RECOVERY");

    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    completed = 1'b1;
    `uvm_info("USB_PING", $sformatf("PING flow walk finished with %0d failed checks", failures), UVM_LOW)
  endtask
endclass
