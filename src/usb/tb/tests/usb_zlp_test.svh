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
// Zero-length packets on DEV0 EP1 bulk endpoints (USB 2.0 5.8.3, 8.4.4, 8.6):
//   - IN entry armed with NBytes = 0: the device answers IN with a zero-length
//     DATA0 packet, the entry retires (Active = 0) and the toggle advances, so the
//     next IN packet is DATA1.
//   - OUT entry armed for one max packet receives a zero-length DATA packet: it is
//     ACKed, ends the transfer (short packet), stores nothing and advances the toggle.
//   - An MPS-aligned IN transfer is terminated by a zero-length packet that firmware
//     arms after the full packet retires (5.8.3: "transfers a zero-length packet").
// Each wire data PID is checked with a link-monitor recorder.
class usb_zlp_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_zlp_recorder)

  int unsigned device_address;
  int unsigned endpoint_number;
  bit open;
  svt_usb_packet::pid_name_enum token;
  string events[$];
  svt_usb_packet::pid_name_enum in_data[$];
  svt_usb_packet::pid_name_enum out_data[$];

  function new(string name = "usb_zlp_recorder");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    pid = pkt.get_pid_name_val();
    if (pkt.pid_type == svt_usb_packet::TOKEN && pid != svt_usb_packet::SOF) begin
      open = (pid == svt_usb_packet::IN || pid == svt_usb_packet::OUT) && pkt.device_address == device_address && pkt.ept_num == endpoint_number;
      token = pid;
    end else if (open && token == svt_usb_packet::OUT && pkt.pid_type == svt_usb_packet::DATA) begin
      out_data.push_back(pid);
      events.push_back($sformatf("OUT -> host %s @%0t", pid.name(), $time));
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    if (!open) begin
      return;
    end
    pid = pkt.get_pid_name_val();
    if (token == svt_usb_packet::IN && pkt.pid_type == svt_usb_packet::DATA) begin
      in_data.push_back(pid);
    end
    events.push_back($sformatf("%s -> device %s @%0t", token.name(), pid.name(), $time));
    if (pkt.pid_type == svt_usb_packet::HANDSHAKE) begin
      open = 1'b0;
    end
  endfunction
endclass

class usb_zlp_seq extends usb_base_seq;
  `uvm_object_utils(usb_zlp_seq)

  localparam logic [31:0] IN_BUFFER = 32'h0000_0400;
  localparam logic [31:0] OUT_BUFFER = 32'h0000_0c00;
  localparam logic [31:0] SENTINEL = 32'h5aa5_c33c;

  bit completed;
  usb_endpoint_cfg ep1_in;
  usb_endpoint_cfg ep1_out;
  usb_zlp_recorder in_recorder;
  usb_zlp_recorder out_recorder;

  function new(string name = "usb_zlp_seq");
    super.new(name);
  endfunction

  function bit toggle_of(logic [31:0] toggles, usb_endpoint_cfg endpoint);
    return (toggles & endpoint.csr_bit_mask()) != 0;
  endfunction

  task read_toggles(output logic [31:0] toggles);
    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
  endtask

  task host_in(int unsigned bytes, logic [7:0] base, bit zlp_end, string label);
    usb_bulk_in_host_seq host;

    host = usb_bulk_in_host_seq::type_id::create(label);
    host.target_endpoint = ep1_in;
    host.payload_byte_count = bytes;
    host.payload_base = base;
    host.allow_zero_length = bytes == 0;
    // The SVT host reports a received zero-length packet in results_status[5].
    host.expect_zero_length_termination = zlp_end || bytes == 0;
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.transfer_label = label;
    host.start(p_sequencer.host_sequencer);
  endtask

  task host_out(int unsigned bytes, logic [7:0] base, string label);
    usb_bulk_out_host_seq host;

    host = usb_bulk_out_host_seq::type_id::create(label);
    host.target_endpoint = ep1_out;
    host.payload_byte_count = bytes;
    host.payload_base = base;
    host.allow_zero_length = bytes == 0;
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.transfer_label = label;
    host.start(p_sequencer.host_sequencer);
    if (!host.completed) begin
      `uvm_fatal("USB_ZLP", $sformatf("%s did not complete with ACK", label))
    end
  endtask

  task fill_pattern(logic [31:0] offset, int unsigned bytes, logic [7:0] base);
    for (int unsigned i = 0; i < bytes; i += 4) begin
      write32(device_sram_target(), offset + i, {base + 8'(i + 3), base + 8'(i + 2), base + 8'(i + 1), base + 8'(i)});
    end
  endtask

  // Wait for the endpoint interrupt and check the retired word.
  task check_retired(usb_endpoint_cfg endpoint, usb_ep_entry_t armed, int unsigned remaining, int unsigned consumed_bytes, string label);
    usb_ep_entry_t expected;

    wait_for_endpoint_interrupt(endpoint, p_sequencer.cfg.link_timeout);
    expected = armed;
    expected.active = 1'b0;
    expected.nbytes = remaining;
    expected.buffer_offset += (consumed_bytes + 63) / 64;
    check_endpoint_entry_writeback(endpoint, expected, label);
    clear_endpoint_interrupt(endpoint);
  endtask

  task expect_pids(svt_usb_packet::pid_name_enum observed[$], svt_usb_packet::pid_name_enum expected[$], string label);
    if (observed.size() != expected.size()) begin
      `uvm_fatal("USB_ZLP", $sformatf("%s: data PIDs %p, expected %p", label, observed, expected))
    end
    foreach (expected[i]) begin
      if (observed[i] != expected[i]) begin
        `uvm_fatal("USB_ZLP", $sformatf("%s: data PIDs %p, expected %p", label, observed, expected))
      end
    end
  endtask

  virtual task body();
    usb_ep_entry_t armed;
    logic [31:0] toggles;
    logic [31:0] word;
    int unsigned mps;
    svt_usb_agent host_agent;

    completed = 0;
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    mps = ep1_in.max_packet_size;
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_ZLP", "Missing SVT host agent link monitor")
    end
    in_recorder = usb_zlp_recorder::type_id::create("zlp_in_recorder");
    in_recorder.device_address = p_sequencer.cfg.init_device_address(0);
    in_recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, in_recorder);
    clear_endpoint_interrupt(ep1_in);
    clear_endpoint_interrupt(ep1_out);
    read_toggles(toggles);
    if (toggle_of(toggles, ep1_in) || toggle_of(toggles, ep1_out)) begin
      `uvm_fatal("USB_ZLP", $sformatf("EP1 toggles must start at DATA0: EPTOGGLE=0x%08h", toggles))
    end

    // 1. IN entry with NBytes = 0 -> zero-length DATA0.
    check_buffer_clear_of_endpoint_list("ZLP IN", IN_BUFFER, mps + 64);
    arm_endpoint(ep1_in, 0, IN_BUFFER, armed);
    host_in(0, 8'h00, 1'b0, "IN_ZLP");
    check_retired(ep1_in, armed, 0, 0, "IN_ZLP");
    read_toggles(toggles);
    if (!toggle_of(toggles, ep1_in)) begin
      `uvm_fatal("USB_ZLP", $sformatf("IN toggle did not advance after the zero-length packet: EPTOGGLE=0x%08h", toggles))
    end

    // 2. The next IN packet is DATA1.
    fill_pattern(IN_BUFFER, 16, 8'h20);
    arm_endpoint(ep1_in, 16, IN_BUFFER, armed);
    host_in(16, 8'h20, 1'b0, "IN_16_AFTER_ZLP");
    check_retired(ep1_in, armed, 0, 16, "IN_16_AFTER_ZLP");

    // 3. MPS-aligned IN transfer ended by a firmware-armed zero-length packet.
    fill_pattern(IN_BUFFER, mps, 8'h60);
    arm_endpoint(ep1_in, mps, IN_BUFFER, armed);
    fork
      host_in(mps, 8'h60, 1'b1, "IN_MPS_PLUS_ZLP");
      begin
        check_retired(ep1_in, armed, 0, mps, "IN_MPS_FULL_PACKET");
        arm_endpoint(ep1_in, 0, IN_BUFFER + mps, armed);
        check_retired(ep1_in, armed, 0, 0, "IN_MPS_TERMINATING_ZLP");
      end
    join
    expect_pids(in_recorder.in_data, '{svt_usb_packet::DATA0, svt_usb_packet::DATA1, svt_usb_packet::DATA0, svt_usb_packet::DATA1}, "EP1 IN");
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, in_recorder);

    // 4. OUT entry for one max packet receives a zero-length packet.
    out_recorder = usb_zlp_recorder::type_id::create("zlp_out_recorder");
    out_recorder.device_address = p_sequencer.cfg.init_device_address(0);
    out_recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, out_recorder);
    check_buffer_clear_of_endpoint_list("ZLP OUT", OUT_BUFFER, mps);
    fill_endpoint_buffer(OUT_BUFFER, mps, SENTINEL);
    arm_endpoint(ep1_out, mps, OUT_BUFFER, armed);
    host_out(0, 8'h00, "OUT_ZLP");
    check_retired(ep1_out, armed, mps, 0, "OUT_ZLP");
    for (int unsigned offset = 0; offset < mps; offset += 4) begin
      read32(device_sram_target(), OUT_BUFFER + offset, word);
      if (word !== SENTINEL) begin
        `uvm_fatal("USB_ZLP", $sformatf("Zero-length OUT wrote packet memory at +%0d: 0x%08h", offset, word))
      end
    end
    read_toggles(toggles);
    if (!toggle_of(toggles, ep1_out)) begin
      `uvm_fatal("USB_ZLP", $sformatf("OUT toggle did not advance after the zero-length packet: EPTOGGLE=0x%08h", toggles))
    end
    // 5. The next OUT packet is DATA1 and is stored.
    arm_endpoint(ep1_out, 16, OUT_BUFFER, armed);
    host_out(16, 8'h90, "OUT_16_AFTER_ZLP");
    check_retired(ep1_out, armed, 0, 16, "OUT_16_AFTER_ZLP");
    read32(device_sram_target(), OUT_BUFFER, word);
    if (word !== 32'h9392_9190) begin
      `uvm_fatal("USB_ZLP", $sformatf("OUT data after the zero-length packet: 0x%08h", word))
    end
    expect_pids(out_recorder.out_data, '{svt_usb_packet::DATA0, svt_usb_packet::DATA1}, "EP1 OUT");
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, out_recorder);

    foreach (in_recorder.events[i]) begin
      `uvm_info("USB_ZLP", $sformatf("EP1 IN wire %0d: %s", i, in_recorder.events[i]), UVM_LOW)
    end
    foreach (out_recorder.events[i]) begin
      `uvm_info("USB_ZLP", $sformatf("EP1 OUT wire %0d: %s", i, out_recorder.events[i]), UVM_LOW)
    end
    completed = 1;
    `uvm_info("USB_ZLP", $sformatf("Zero-length packet checks complete (max packet %0d)", mps), UVM_LOW)
  endtask
endclass

// USB 2.0 5.8.3 / 8.4.4 zero-length packets on DEV0 EP1 bulk IN and OUT (usb_zlp_seq).
class usb_zlp_test extends usb_init_test;
  `uvm_component_utils(usb_zlp_test)

  function new(string name = "usb_zlp_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  // Exact-length OUT transfers (including the zero-length one) end without an extra ZLP.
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
    usb_zlp_seq scenario;

    phase.raise_objection(this);
    env.wait_for_reset();
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_ZLP_TEST", "INIT did not complete")
    end
    scenario = usb_zlp_seq::type_id::create("scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    phase.drop_objection(this);
  endtask
endclass
