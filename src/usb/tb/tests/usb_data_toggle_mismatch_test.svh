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
// Receiver side of data toggle resynchronization (USB 2.0 8.6.4, Figure 8-47):
// "The receiver's sequence bit and the data PID will not match, so the receiver
// knows that it has previously accepted this data. Consequently, it discards the
// incoming data packet and does not toggle its sequence bit. The receiver then
// issues ACK".
//
// DEV0 arms one EP1 bulk OUT word for two max-size packets. The host sends
// packet A (DATA0). The SVT host's endpoint sequence number is then reset with
// svt_usb_protocol_service_reset_ep_seqnum_sequence, so packet B is sent as
// DATA0 while the device expects DATA1 (a retry, as after a lost ACK). The host
// must see ACK; the device must not store B, must keep its toggle (EPTOGGLE),
// NBytes, Active and offset, and must not raise the endpoint interrupt. Packet
// C (DATA1) is then accepted and retires the word, so packet RAM holds A then C.
// A link-monitor recorder checks the wire PIDs (DATA0, DATA0, DATA1) and the
// handshakes. HS answers NYET for packet B today (usb2#184), which is logged;
// +usb_toggle_check_retry_ack requires ACK (not NYET) for packet B.
// Records each OUT data PID to one device endpoint and the device handshake
// that follows it (host_agent.link_mon wire packets).
class usb_toggle_out_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_toggle_out_recorder)

  int unsigned device_address;
  int unsigned endpoint_number;
  bit target_out;
  bit data_open;
  svt_usb_packet::pid_name_enum data_pids[$];
  svt_usb_packet::pid_name_enum handshakes[$];

  function new(string name = "usb_toggle_out_recorder");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    pid = pkt.get_pid_name_val();
    if (pkt.pid_type == svt_usb_packet::TOKEN) begin
      if (pid != svt_usb_packet::SOF) begin
        target_out = pid == svt_usb_packet::OUT && pkt.device_address == device_address && pkt.ept_num == endpoint_number;
        data_open = 1'b0;
      end
    end else if (pkt.pid_type == svt_usb_packet::DATA && target_out) begin
      data_pids.push_back(pid);
      data_open = 1'b1;
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (pkt.pid_type == svt_usb_packet::HANDSHAKE && target_out && data_open) begin
      handshakes.push_back(pkt.get_pid_name_val());
      target_out = 1'b0;
      data_open = 1'b0;
    end
  endfunction
endclass

class usb_data_toggle_mismatch_seq extends usb_base_seq;
  `uvm_object_utils(usb_data_toggle_mismatch_seq)

  localparam logic [31:0] BUFFER_OFFSET = 32'h0000_0400;
  localparam logic [31:0] SENTINEL = 32'hdede_dede;

  bit completed;
  usb_endpoint_cfg ep1_out;
  int unsigned packet_bytes;
  usb_toggle_out_recorder recorder;

  function new(string name = "usb_data_toggle_mismatch_seq");
    super.new(name);
  endfunction

  // One exact max-size OUT packet with an incrementing pattern from base.
  task send_packet(logic [7:0] base, string label);
    usb_bulk_out_host_seq host;

    host = usb_bulk_out_host_seq::type_id::create(label);
    host.target_endpoint = ep1_out;
    host.payload_byte_count = packet_bytes;
    host.payload_base = base;
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.transfer_label = label;
    host.start(p_sequencer.host_sequencer);
    if (!host.completed) begin
      `uvm_fatal("USB_TOGGLE_RX", $sformatf("%s did not complete with ACK", label))
    end
  endtask

  // Reset the SVT host's data toggle for DEV0 EP1 OUT to DATA0.
  task rewind_host_toggle();
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;
    int unsigned address;

    // Inside randomize-with, p_sequencer names the VIP sequence's sequencer.
    address = p_sequencer.cfg.init_device_address(0);
    reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("reset_ep1_out_seqnum");
    if (!reset_seqnum.randomize() with {
          dev_add == local::address;
          ep_number == 1;
          dir_seq == svt_usb_types::OUT;
        }) begin
      `uvm_fatal("USB_TOGGLE_RX", "Unable to randomize the endpoint sequence number reset")
    end
    reset_seqnum.start(p_sequencer.host_sequencer.prot_service_sequencer);
    `uvm_info("USB_TOGGLE_RX", "Host EP1 OUT sequence number reset to DATA0", UVM_LOW)
  endtask

  // The host transfer ends on its handshake, before the DUT descriptor
  // writeback, so poll for the expected word (bounded).
  task wait_entry(usb_ep_entry_t expected, string label);
    usb_ep_entry_t observed;
    realtime deadline;

    deadline = $realtime + 50us;
    forever begin
      read_endpoint_entry(ep1_out, observed);
      if (observed === expected) begin
        break;
      end
      if ($realtime >= deadline) begin
        `uvm_fatal("USB_TOGGLE_RX", $sformatf("%s: EP1 OUT word %s, expected %s", label, describe_entry(observed), describe_entry(expected)))
      end
      #200ns;
    end
  endtask

  task check_toggle(bit expected, string label);
    logic [31:0] toggles;

    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
    if (((toggles & ep1_out.csr_bit_mask()) != 0) !== expected) begin
      `uvm_fatal("USB_TOGGLE_RX", $sformatf("%s: EPTOGGLE.EP1OUT expected %0b, EPTOGGLE=0x%08h", label, expected, toggles))
    end
  endtask

  // USB 2.0 8.6.4 / Figure 8-47: the receiver ACKs the mismatched packet.
  // 8.5.1: NYET is HS-only; it reports accepted data with no room for another
  // wMaxPacketSize packet. Packet C fills the word: accept ACK or NYET at HS,
  // but require ACK at FS.
  function void check_wire(bit strict_retry_ack);
    svt_usb_packet::pid_name_enum expected_data[3];
    string summary;

    expected_data = '{svt_usb_packet::DATA0, svt_usb_packet::DATA0, svt_usb_packet::DATA1};
    summary = $sformatf("data=%p handshakes=%p", recorder.data_pids, recorder.handshakes);
    `uvm_info("USB_TOGGLE_RX", {"EP1 OUT wire record: ", summary}, UVM_LOW)
    if (recorder.data_pids.size() != 3 || recorder.handshakes.size() != 3) begin
      `uvm_fatal("USB_TOGGLE_RX", {"Expected three EP1 OUT data packets with handshakes; ", summary})
    end
    foreach (expected_data[index]) begin
      if (recorder.data_pids[index] != expected_data[index]) begin
        `uvm_fatal("USB_TOGGLE_RX", $sformatf("Packet %0d data PID %s, expected %s", index, recorder.data_pids[index].name(), expected_data[index].name()))
      end
      if (recorder.handshakes[index] != svt_usb_packet::ACK &&
          !(p_sequencer.cfg.speed == USB_SPEED_HIGH && recorder.handshakes[index] == svt_usb_packet::NYET)) begin
        `uvm_fatal("USB_TOGGLE_RX", $sformatf("Packet %0d handshake %s, expected ACK%s", index, recorder.handshakes[index].name(), p_sequencer.cfg.speed == USB_SPEED_HIGH ? " or NYET" : ""))
      end
    end
    if (recorder.handshakes[0] != svt_usb_packet::ACK) begin
      `uvm_fatal("USB_TOGGLE_RX", $sformatf("Packet A handshake %s, expected ACK (room for packet B)", recorder.handshakes[0].name()))
    end
    if (recorder.handshakes[1] != svt_usb_packet::ACK) begin
      if (strict_retry_ack) begin
        `uvm_fatal("USB_TOGGLE_RX", $sformatf("Discarded packet B handshake %s, expected ACK: the data was not accepted and the word still has room", recorder.handshakes[1].name()))
      end
      `uvm_info("USB_TOGGLE_RX", $sformatf("Discarded packet B handshake %s (strict check +usb_toggle_check_retry_ack expects ACK)", recorder.handshakes[1].name()), UVM_LOW)
    end
  endfunction

  task check_bytes(int unsigned first, int unsigned count, logic [7:0] base, bit sentinel, string label);
    logic [31:0] word;
    logic [7:0] expected;

    for (int unsigned offset = first; offset < first + count; offset += 4) begin
      read32(device_sram_target(), BUFFER_OFFSET + offset, word);
      for (int unsigned lane = 0; lane < 4; lane++) begin
        expected = sentinel ? SENTINEL[8 * lane +: 8] : base + 8'(offset - first + lane);
        if (word[8 * lane +: 8] !== expected) begin
          `uvm_fatal("USB_TOGGLE_RX", $sformatf("%s: byte %0d is 0x%02h, expected 0x%02h", label, offset + lane, word[8 * lane +: 8], expected))
        end
      end
    end
  endtask

  virtual task body();
    usb_ep_entry_t armed;
    usb_ep_entry_t after_a;
    usb_ep_entry_t observed;
    logic [31:0] pending;
    svt_usb_agent host_agent;

    completed = 0;
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    packet_bytes = ep1_out.max_packet_size;
    check_buffer_clear_of_endpoint_list("Toggle OUT", BUFFER_OFFSET, 2 * packet_bytes);
    fill_endpoint_buffer(BUFFER_OFFSET, 2 * packet_bytes, SENTINEL);
    clear_endpoint_interrupt(ep1_out);
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_TOGGLE_RX", "Missing SVT host agent link monitor")
    end
    recorder = usb_toggle_out_recorder::type_id::create("toggle_out_recorder");
    recorder.device_address = p_sequencer.cfg.init_device_address(0);
    recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
    arm_endpoint(ep1_out, 2 * packet_bytes, BUFFER_OFFSET, armed);

    send_packet(8'h10, "PACKET_A_DATA0");
    after_a = armed;
    after_a.nbytes = packet_bytes;
    after_a.buffer_offset += packet_bytes / 64;
    wait_entry(after_a, "After packet A");
    check_toggle(1'b1, "After packet A");
    check_bytes(0, packet_bytes, 8'h10, 1'b0, "Packet A data");

    // Packet B: DATA0 while the device expects DATA1.
    rewind_host_toggle();
    send_packet(8'h80, "PACKET_B_DATA0_RETRY");
    // Absence check: allow any (wrong) writeback of packet B time to appear.
    #5us;
    check_toggle(1'b1, "After ignored packet B");
    check_endpoint_entry_writeback(ep1_out, after_a, "After ignored packet B");
    check_bytes(packet_bytes, packet_bytes, 8'h00, 1'b1, "Ignored packet B not stored");
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
    if ((pending & endpoint_intstat_mask(ep1_out)) != 0) begin
      `uvm_fatal("USB_TOGGLE_RX", $sformatf("Ignored packet B raised the EP1 OUT interrupt: INTSTAT=0x%08h", pending))
    end

    // Packet C: the host toggled on B's ACK, so it sends DATA1 and is accepted.
    send_packet(8'h40, "PACKET_C_DATA1");
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    observed = armed;
    observed.active = 1'b0;
    observed.nbytes = 0;
    observed.buffer_offset += 2 * packet_bytes / 64;
    check_endpoint_entry_writeback(ep1_out, observed, "After packet C");
    check_toggle(1'b0, "After packet C");
    check_bytes(0, packet_bytes, 8'h10, 1'b0, "Packet A data kept");
    check_bytes(packet_bytes, packet_bytes, 8'h40, 1'b0, "Packet C data");
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    check_wire($test$plusargs("usb_toggle_check_retry_ack"));
    completed = 1;
    `uvm_info("USB_TOGGLE_RX", $sformatf("Toggle mismatch handled: %0d-byte packet B answered %s and discarded, buffer holds A then C", packet_bytes, recorder.handshakes[1].name()), UVM_LOW)
  endtask
endclass

// USB 2.0 8.6.4 receiver behavior on DEV0 EP1 bulk OUT (usb_data_toggle_mismatch_seq).
class usb_data_toggle_mismatch_test extends usb_init_test;
  `uvm_component_utils(usb_data_toggle_mismatch_test)

  function new(string name = "usb_data_toggle_mismatch_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  // Each packet is its own exact-length transfer (USB 2.0 5.8.3), without a ZLP.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    foreach (cfg.endpoint_cfgs[index]) begin
      if (cfg.endpoint_cfgs[index].transfer_type == USB_TRANSFER_TYPE_BULK &&
          cfg.endpoint_cfgs[index].direction == USB_DIRECTION_OUT) begin
        cfg.endpoint_cfgs[index].allow_aligned_transfer_without_zero_length = 1'b1;
      end
    end
  endfunction

  task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_data_toggle_mismatch_seq scenario;

    phase.raise_objection(this);
    env.wait_for_reset();
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_TOGGLE_RX_TEST", "INIT did not complete")
    end
    scenario = usb_data_toggle_mismatch_seq::type_id::create("scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    phase.drop_objection(this);
  endtask
endclass
