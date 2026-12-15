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
// Hub topology with both device controllers configured. Three scenarios:
//
// TRAFFIC
//   A. Each device firmware arms one 1000-byte bulk OUT and one bulk IN word on
//      EP1, so all four endpoints are Active together. The host moves the data
//      one packet at a time in turn: DEV0 OUT, DEV1 OUT, DEV0 IN, DEV1 IN.
//      After the first round all four words must be Active and mid-transfer.
//      Every payload is checked, and on the wire each stream must have exactly
//      one ACKed data packet per payload packet (no toggle retransmissions).
//   B. DEV1 firmware skips an armed EP1 OUT buffer (EPSKIP) while a DEV0
//      multi-packet bulk OUT is in progress, then DEV0 skips an armed EP1 OUT
//      buffer while a DEV1 bulk IN is in progress. Each skip must clear only
//      Active and raise the endpoint interrupt; the skipped endpoint and the
//      other device's transfer must both complete afterwards.
//
// TOGGLE (USB 2.0 8.6, 8.6.1, 9.4.5, 9.4.9, 11.12.4, 11.24.2.7.2.3)
//   For DEV0 then DEV1 EP1 IN and OUT: move the data toggle to DATA1, halt the
//   endpoint (SetFeature(ENDPOINT_HALT)), prove STALL on both directions and
//   GetStatus Halt = 1, clear the halt (firmware TR = 1), prove
//   GetStatus Halt = 0 and that the next IN and OUT data packets are DATA0.
//   GetStatus data stages are DATA1; SETUP sets the EP0 toggle to DATA1.
//   Then the hub status-change endpoint (EP1 IN): suspend/resume port 2 to set
//   C_PORT_SUSPEND, poll three times (DATA0, DATA1, DATA0), halt EP 0x81,
//   prove STALL and GetStatus Halt = 1, clear the halt and prove the next poll
//   is DATA0. C_PORT_SUSPEND is cleared at the end.
//
// TOGGLE_EXPLICIT (USB 2.0 8.6.2, Programmer's Guide 4.2.3 TR)
//   Explicit firmware toggle reset on a generic bulk endpoint (EP1 IN; DEV0
//   buffer 0, DEV1 buffer 1 with double buffering). PG 4.2.3 defines only TR
//   (bit 28, reset the toggle to 0); bit 27 is RF (chipsalliance/usb2#168,
//   #199). With host and device at DATA1, the host restarts its EP1 IN toggle
//   at DATA0 and firmware writes TR = 1 to the inactive word. A NAKed IN
//   consumes it (EPTOGGLE = 0). The armed data must then be DATA0, the ACK
//   must advance the toggle to 1, and the next IN must be DATA1.
class usb_hub_dual_dev_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_dual_dev_seq)

  typedef enum {SCENARIO_TRAFFIC, SCENARIO_TOGGLE, SCENARIO_TOGGLE_EXPLICIT} scenario_e;

  scenario_e scenario = SCENARIO_TRAFFIC;
  bit completed;

  // Packet-memory byte offsets from DATABUFSTART, outside EP0's 0x100-0x1ff.
  logic [31:0] out_buffer_offset = 32'h0000_0400;
  logic [31:0] in_buffer_offset = 32'h0000_0c00;
  logic [31:0] skip_buffer_offset = 32'h0000_1400;
  // Sizes are not max-packet multiples, so IN transfers end on a short packet,
  // and stay within the SVT endpoint's 16-packet transfer limit (FS: 1024).
  int unsigned concurrent_bytes = 1000;
  int unsigned skip_peer_bytes = 2000;
  time device_timeout = 2ms;

  usb_hub_init_seq hub_initialization;
  usb_dual_dev_init_seq controllers[2];
  usb_toggle_recorder recorder;
  svt_usb_agent host_agent;
  usb_endpoint_cfg ep1_in;
  usb_endpoint_cfg ep1_out;
  byte unsigned last_port_status[$];

  function new(string name = "usb_hub_dual_dev_seq");
    super.new(name);
  endfunction

  function bit [6:0] device_address(int unsigned index);
    return p_sequencer.cfg.init_device_address(index);
  endfunction

  function int unsigned device_anchor(int unsigned index);
    return p_sequencer.cfg.init_device_anchor(index);
  endfunction

  function logic [7:0] payload_base(int unsigned index, usb_direction_e direction);
    return 8'h10 + 8'(index * 8'h40) + (direction == USB_DIRECTION_IN ? 8'h20 : 8'h00);
  endfunction

  // ---------------------------------------------------------------------------
  // Setup
  // ---------------------------------------------------------------------------

  // Hub INIT with the endpoint-request-capable controller for both devices,
  // the same composition usb_initialize_seq builds.
  task run_initialization();
    hub_initialization = usb_hub_init_seq::type_id::create("initialization", null, get_full_name());
    for (int unsigned index = 0; index < 2; index++) begin
      controllers[index] = usb_dual_dev_init_seq::type_id::create($sformatf("dev%0d_init", index), null, {get_full_name(), ".initialization"});
      controllers[index].device_index = index;
      controllers[index].copy_fixture_configuration(hub_initialization);
      hub_initialization.controller_initializers[index] = controllers[index];
    end
    hub_initialization.start(p_sequencer, this);
    if (!hub_initialization.completed) begin
      `uvm_fatal("USB_DUAL_DEV", "Hub INIT returned incomplete")
    end
    if (hub_initialization.initialized_devices !== 2'b11) begin
      `uvm_fatal("USB_DUAL_DEV", "Both device controllers must be initialized")
    end
  endtask

  task attach_recorder();
    if (p_sequencer.host_sequencer == null || !$cast(host_agent, p_sequencer.host_sequencer.get_parent()) ||
        host_agent == null || host_agent.link_mon == null) begin
      `uvm_fatal("USB_DUAL_DEV", "The SVT host link monitor is required for the wire recorder")
    end
    recorder = usb_toggle_recorder::type_id::create("recorder");
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
  endtask

  task detach_recorder();
    if (recorder != null) begin
      uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    end
  endtask

  // ---------------------------------------------------------------------------
  // Device firmware helpers (run on the selected controller context)
  // ---------------------------------------------------------------------------

  // Fill an IN buffer with the host-checked pattern and hand it to hardware.
  // A pending firmware toggle reset (TR) is preserved, as Guide 4.2.3
  // requires TR to stay set until hardware consumes it.
  task arm_in(int unsigned index, int unsigned byte_count, logic [31:0] buffer_offset, int unsigned first_byte = 0);
    usb_dual_dev_init_seq fw;
    logic [7:0] base;

    fw = controllers[index];
    base = payload_base(index, USB_DIRECTION_IN);
    for (int unsigned offset = 0; offset < byte_count; offset += 4) begin
      logic [31:0] word;

      word = 0;
      for (int unsigned lane = 0; lane < 4 && offset + lane < byte_count; lane++) begin
        word[8 * lane +: 8] = usb_dual_dev_ep_host_seq::stream_byte(base, first_byte + offset + lane);
      end
      fw.write32(fw.device_sram_target(), buffer_offset + offset, word);
    end
    arm_preserving_toggle_reset(index, ep1_in, byte_count, buffer_offset);
  endtask

  task arm_out(int unsigned index, int unsigned byte_count, logic [31:0] buffer_offset);
    controllers[index].fill_endpoint_buffer(buffer_offset, byte_count, 32'hdede_dede);
    arm_preserving_toggle_reset(index, ep1_out, byte_count, buffer_offset);
  endtask

  task arm_preserving_toggle_reset(int unsigned index, usb_endpoint_cfg endpoint, int unsigned byte_count, logic [31:0] buffer_offset);
    usb_ep_entry_t current;
    usb_ep_entry_t armed;

    controllers[index].read_endpoint_entry(endpoint, current);
    if (current.active !== 1'b0 || current.stall !== 1'b0 || current.disabled !== 1'b0) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("DEV%0d %s is not idle and enabled before arming: %s",
        index, endpoint.short_name(), controllers[index].describe_entry(current)))
    end
    armed = controllers[index].endpoint_entry(1'b1, 1'b0, byte_count, buffer_offset);
    armed.toggle_reset = current.toggle_reset;
    controllers[index].write_endpoint_entry(endpoint, armed);
    `uvm_info("USB_DUAL_DEV", $sformatf("DEV%0d armed %s: %s", index, endpoint.short_name(), controllers[index].describe_entry(armed)), UVM_LOW)
  endtask

  // Wait for the EPTOGGLE debug bit (Programmer's Guide register 0x34) of one
  // endpoint to reach a value; the DMA update crosses into the register clock.
  task wait_toggle(int unsigned index, usb_endpoint_cfg endpoint, bit value, string label);
    logic [31:0] toggles;
    realtime deadline;

    deadline = $realtime + 50us;
    forever begin
      controllers[index].ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
      if (((toggles & endpoint.csr_bit_mask()) != 0) == value) begin
        break;
      end
      if ($realtime >= deadline) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: DEV%0d EPTOGGLE.%s never became %0b: EPTOGGLE=0x%08h", label, index, endpoint.short_name(), value, toggles))
      end
      #200ns;
    end
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: DEV%0d EPTOGGLE.%s = %0b", label, index, endpoint.short_name(), value), UVM_LOW)
  endtask

  // Wait until hardware returns the word with Active = 0 and NBytes = 0.
  task wait_retired(int unsigned index, usb_endpoint_cfg endpoint, string label, int unsigned buffer_select = 0);
    usb_ep_entry_t entry;
    realtime deadline;

    deadline = $realtime + device_timeout;
    forever begin
      controllers[index].read_endpoint_entry(endpoint, entry, buffer_select);
      if (entry.active === 1'b0 && entry.nbytes === 0) begin
        break;
      end
      if ($realtime >= deadline) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: DEV%0d %s buffer %0d did not retire: %s", label, index, endpoint.short_name(),
          buffer_select, controllers[index].describe_entry(entry)))
      end
      #1us;
    end
  endtask

  // Compare an OUT buffer with the host payload pattern.
  task check_out_payload(int unsigned index, logic [31:0] buffer_offset, int unsigned byte_count, string label);
    logic [7:0] base;
    logic [31:0] observed;

    base = payload_base(index, USB_DIRECTION_OUT);
    for (int unsigned offset = 0; offset < byte_count; offset += 4) begin
      logic [31:0] expected;
      logic [31:0] mask;

      expected = 0;
      for (int unsigned lane = 0; lane < 4; lane++) begin
        expected[8 * lane +: 8] = usb_dual_dev_ep_host_seq::stream_byte(base, offset + lane);
      end
      mask = controllers[index].byte_lane_mask(byte_count - offset);
      controllers[index].read32(controllers[index].device_sram_target(), buffer_offset + offset, observed);
      if ((observed & mask) !== (expected & mask)) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: DEV%0d OUT byte offset 0x%0h is 0x%08h, expected 0x%08h",
          label, index, offset, observed & mask, expected & mask))
      end
    end
  endtask

  // ---------------------------------------------------------------------------
  // Host helpers
  // ---------------------------------------------------------------------------

  function usb_dual_dev_ep_host_seq device_transfer(int unsigned index, usb_endpoint_cfg endpoint, int unsigned byte_count, string label);
    usb_dual_dev_ep_host_seq transfer;

    transfer = usb_dual_dev_ep_host_seq::type_id::create(label);
    transfer.transfer_label = label;
    transfer.device_anchor_index = device_anchor(index);
    transfer.device_address = device_address(index);
    transfer.set_endpoint(endpoint);
    transfer.payload_byte_count = byte_count;
    transfer.payload_base = payload_base(index, endpoint.direction);
    transfer.transfer_timeout = device_timeout;
    return transfer;
  endfunction

  task run_host(usb_dual_dev_ep_host_seq transfer);
    transfer.start(p_sequencer.host_sequencer);
    if (!transfer.completed) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s returned incomplete", transfer.transfer_label))
    end
  endtask

  // One control request; device firmware services it concurrently when the
  // target is a device (the hub answers its own requests in hardware). No
  // device traffic is in flight while a control request runs.
  task endpoint_request(int index, usb_dual_dev_request_host_seq::request_e request, bit [7:0] endpoint_address,
                        bit expected_halt = 1'b0, bit [15:0] port_feature = 0, bit [7:0] port_number = 0);
    usb_dual_dev_request_host_seq host_request;

    host_request = usb_dual_dev_request_host_seq::type_id::create($sformatf("%s_%0d", request.name(), index));
    host_request.topology = p_sequencer.cfg;
    host_request.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host_request.request = request;
    host_request.endpoint_address = endpoint_address;
    host_request.expected_halt = expected_halt;
    host_request.port_feature = port_feature;
    host_request.port_number = port_number;
    host_request.target_anchor_index = index < 0 ? 0 : device_anchor(index);
    host_request.target_address = index < 0 ? p_sequencer.cfg.device_address : device_address(index);
    fork
      begin
        host_request.start(p_sequencer.host_sequencer);
      end
      begin
        if (index >= 0) begin
          controllers[index].service_more(1);
        end
      end
    join
    if (!host_request.completed) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s returned incomplete", request.name()))
    end
    last_port_status = host_request.discovered_payload;
  endtask

  // Hub port Set/ClearFeature (USB 2.0 Table 11-17 selectors).
  task hub_port_request(bit set, bit [15:0] feature, bit [7:0] port);
    endpoint_request(-1, set ? usb_dual_dev_request_host_seq::HUB_PORT_SET_FEATURE :
                               usb_dual_dev_request_host_seq::HUB_PORT_CLEAR_FEATURE, 0, 0, feature, port);
  endtask

  // Wait for a wPortStatus bit (USB 2.0 Table 11-21) to reach a value.
  task wait_port_status(bit [7:0] port, int unsigned status_bit, bit value, string label);
    realtime deadline;

    deadline = $realtime + p_sequencer.cfg.link_timeout;
    forever begin
      endpoint_request(-1, usb_dual_dev_request_host_seq::HUB_GET_PORT_STATUS, 0, 0, 0, port);
      if (last_port_status.size() == 4 && last_port_status[0][status_bit] === value) begin
        break;
      end
      if ($realtime >= deadline) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: port %0d status bit %0d never became %0b: %p", label, port, status_bit, value, last_port_status))
      end
      #20us;
    end
  endtask

  // Wait for a wPortChange bit (USB 2.0 Table 11-22) with bounded polling.
  task wait_port_change(bit [7:0] port, int unsigned change_bit, string label);
    realtime deadline;

    deadline = $realtime + p_sequencer.cfg.link_timeout;
    forever begin
      endpoint_request(-1, usb_dual_dev_request_host_seq::HUB_GET_PORT_STATUS, 0, 0, 0, port);
      if (last_port_status.size() == 4 && last_port_status[2][change_bit] === 1'b1) begin
        break;
      end
      if ($realtime >= deadline) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: port %0d change bit %0d never set: %p", label, port, change_bit, last_port_status))
      end
      #20us;
    end
  endtask

  // ---------------------------------------------------------------------------
  // Recorder checks
  // ---------------------------------------------------------------------------

  // First data packet PID on an endpoint since a mark.
  function svt_usb_packet::pid_name_enum first_data_pid(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                                                       svt_usb_packet::pid_name_enum token, string label);
    usb_toggle_record found[$];

    recorder.data_records(since, address, endpoint, token, found);
    if (found.size() == 0) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: no %s data packet to addr=%0d ep=%0d was recorded", label, token.name(), address, endpoint))
    end
    return found[0].data_pid;
  endfunction

  function svt_usb_packet::pid_name_enum last_data_pid(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                                                      svt_usb_packet::pid_name_enum token, string label);
    usb_toggle_record found[$];

    recorder.data_records(since, address, endpoint, token, found);
    if (found.size() == 0) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: no %s data packet to addr=%0d ep=%0d was recorded", label, token.name(), address, endpoint))
    end
    return found[$].data_pid;
  endfunction

  function void expect_pid(svt_usb_packet::pid_name_enum observed, svt_usb_packet::pid_name_enum expected, string label);
    if (observed !== expected) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: data PID is %s, expected %s", label, observed.name(), expected.name()))
    end
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: data PID %s as expected", label, observed.name()), UVM_LOW)
  endfunction

  // A STALL handshake must have been recorded for the endpoint since a mark.
  function void expect_stall_recorded(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                                      svt_usb_packet::pid_name_enum token, string label);
    usb_toggle_record found[$];

    recorder.token_records(since, address, endpoint, token, found);
    foreach (found[index]) begin
      if (found[index].has_handshake && found[index].handshake_pid == svt_usb_packet::STALL) begin
        return;
      end
    end
    `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: no STALL handshake recorded for %s addr=%0d ep=%0d", label, token.name(), address, endpoint))
  endfunction

  // ---------------------------------------------------------------------------
  // TRAFFIC scenario
  // ---------------------------------------------------------------------------

  // One packet of a Phase A stream: an exact-length one-packet host transfer
  // (USB 2.0 5.8.3) carrying bytes offset..offset+count-1 of the pattern.
  task host_packet(int unsigned index, usb_endpoint_cfg endpoint, int unsigned offset, int unsigned total);
    usb_dual_dev_ep_host_seq transfer;
    int unsigned count;

    count = (total - offset < endpoint.max_packet_size) ? total - offset : endpoint.max_packet_size;
    transfer = device_transfer(index, endpoint, count,
      $sformatf("DEV%0d concurrent %s bytes %0d-%0d", index, endpoint.short_name(), offset, offset + count - 1));
    transfer.payload_offset = offset;
    run_host(transfer);
  endtask

  // After the first round both devices must still own partly used OUT and IN
  // words: Active = 1 and NBytes reduced by exactly one packet.
  task check_mid_transfer(int unsigned total);
    usb_endpoint_cfg endpoints[2];

    endpoints = '{ep1_out, ep1_in};
    for (int unsigned index = 0; index < 2; index++) begin
      foreach (endpoints[e]) begin
        usb_ep_entry_t entry;

        controllers[index].read_endpoint_entry(endpoints[e], entry);
        if (entry.active !== 1'b1 || entry.nbytes !== 15'(total - endpoints[e].max_packet_size)) begin
          `uvm_fatal("USB_DUAL_DEV", $sformatf("Phase A: DEV%0d %s is not mid-transfer after one packet: %s",
            index, endpoints[e].short_name(), controllers[index].describe_entry(entry)))
        end
      end
    end
    `uvm_info("USB_DUAL_DEV", "Phase A: DEV0 and DEV1 EP1 OUT and IN words are all Active and mid-transfer", UVM_LOW)
  endtask

  task traffic_concurrent();
    string labels[4];
    bit [6:0] addresses[4];
    svt_usb_packet::pid_name_enum tokens[4];
    realtime first[4];
    realtime last[4];
    int unsigned count[4];
    int unsigned since;
    int unsigned expected_packets;
    string windows;

    `uvm_info("USB_DUAL_DEV", $sformatf("Phase A: bulk OUT and IN on both devices, %0d bytes each, one packet per device in turn",
      concurrent_bytes), UVM_LOW)
    // One Active word per endpoint for the whole phase: all four endpoints on
    // both devices are owned by hardware at the same time.
    for (int unsigned index = 0; index < 2; index++) begin
      controllers[index].check_buffer_clear_of_endpoint_list("Dual OUT", out_buffer_offset, concurrent_bytes);
      controllers[index].check_buffer_clear_of_endpoint_list("Dual IN", in_buffer_offset, concurrent_bytes);
      arm_out(index, concurrent_bytes, out_buffer_offset);
      arm_in(index, concurrent_bytes, in_buffer_offset);
    end
    // The SVT host is free to serve concurrent transfers in any order, so the
    // host issues one packet per stream in a fixed round-robin:
    // DEV0 OUT, DEV1 OUT, DEV0 IN, DEV1 IN.
    since = recorder.mark();
    for (int unsigned offset = 0; offset < concurrent_bytes; offset += ep1_out.max_packet_size) begin
      host_packet(0, ep1_out, offset, concurrent_bytes);
      host_packet(1, ep1_out, offset, concurrent_bytes);
      host_packet(0, ep1_in, offset, concurrent_bytes);
      host_packet(1, ep1_in, offset, concurrent_bytes);
      if (offset == 0) begin
        check_mid_transfer(concurrent_bytes);
      end
    end
    for (int unsigned index = 0; index < 2; index++) begin
      wait_retired(index, ep1_out, "Phase A");
      wait_retired(index, ep1_in, "Phase A");
      check_out_payload(index, out_buffer_offset, concurrent_bytes, "Phase A");
    end

    // Each stream must show exactly one ACKed data packet per packet of
    // payload. A packet that the receiver ACKs but discards for a data-toggle
    // mismatch (USB 2.0 8.6.4) is retransmitted and would add one more.
    labels = '{"DEV0 EP1 OUT", "DEV0 EP1 IN", "DEV1 EP1 OUT", "DEV1 EP1 IN"};
    addresses = '{device_address(0), device_address(0), device_address(1), device_address(1)};
    tokens = '{svt_usb_packet::OUT, svt_usb_packet::IN, svt_usb_packet::OUT, svt_usb_packet::IN};
    expected_packets = (concurrent_bytes + ep1_out.max_packet_size - 1) / ep1_out.max_packet_size;
    windows = "";
    foreach (labels[index]) begin
      recorder.data_window(since, addresses[index], 1, tokens[index], first[index], last[index], count[index]);
      windows = {windows, $sformatf(" %s=[%0t..%0t,%0d pkts]", labels[index], first[index], last[index], count[index])};
      if (count[index] != expected_packets) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("Phase A: %s recorded %0d ACKed data packets, expected %0d:%s",
          labels[index], count[index], expected_packets, windows))
      end
    end
    `uvm_info("USB_DUAL_DEV", $sformatf("Phase A passed: %0d ACKed data packets per stream, %0d DEV0/DEV1 data switches:%s",
      expected_packets, recorder.address_switches(since, device_address(0), device_address(1)), windows), UVM_LOW)
  endtask

  // Skip an armed OUT word on skip_index while peer_index moves data.
  task traffic_skip_during_peer(int unsigned skip_index, int unsigned peer_index, usb_endpoint_cfg peer_endpoint);
    usb_dual_dev_init_seq fw;
    usb_dual_dev_ep_host_seq peer_transfer;
    usb_dual_dev_ep_host_seq recovery;
    usb_ep_entry_t armed;
    usb_ep_entry_t expected;
    logic [31:0] status;
    logic [31:0] peer_offset;
    string label;

    fw = controllers[skip_index];
    label = $sformatf("Phase B DEV%0d skip during DEV%0d %s", skip_index, peer_index, peer_endpoint.short_name());
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: starting", label), UVM_LOW)
    peer_offset = peer_endpoint.direction == USB_DIRECTION_OUT ? out_buffer_offset : in_buffer_offset;
    controllers[peer_index].check_buffer_clear_of_endpoint_list("Peer", peer_offset, skip_peer_bytes);
    fw.check_buffer_clear_of_endpoint_list("Skip", skip_buffer_offset, 64);
    if (peer_endpoint.direction == USB_DIRECTION_OUT) begin
      arm_out(peer_index, skip_peer_bytes, peer_offset);
    end else begin
      arm_in(peer_index, skip_peer_bytes, peer_offset);
    end
    fw.enable_endpoint_interrupt(ep1_out);
    fw.clear_endpoint_interrupt(ep1_out);
    arm_out(skip_index, 64, skip_buffer_offset);
    fw.read_endpoint_entry(ep1_out, armed);
    expected = armed;
    expected.active = 1'b0;
    peer_transfer = device_transfer(peer_index, peer_endpoint, skip_peer_bytes, $sformatf("DEV%0d peer %s", peer_index, peer_endpoint.short_name()));
    fork
      begin
        run_host(peer_transfer);
      end
      begin
        usb_ep_entry_t peer_entry;

        // Skip only after the peer transfer has started moving data.
        do begin
          controllers[peer_index].read_endpoint_entry(peer_endpoint, peer_entry);
          if (peer_entry.active === 1'b0) begin
            `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: peer finished before the skip was requested", label))
          end
        end while (peer_entry.nbytes === 15'(skip_peer_bytes));
        fw.request_endpoint_skip(ep1_out);
        fw.wait_for_endpoint_skip_clear(ep1_out, 100us, 100ns);
        // Read after the skip completed: the peer must still be mid-transfer,
        // so the skip was serviced while the other device moved data.
        controllers[peer_index].read_endpoint_entry(peer_endpoint, peer_entry);
        if (peer_entry.active !== 1'b1 || peer_entry.nbytes === 0) begin
          `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: peer was no longer Active when EPSKIP completed: %s", label,
            controllers[peer_index].describe_entry(peer_entry)))
        end
        `uvm_info("USB_DUAL_DEV", $sformatf("%s: EPSKIP self-cleared while peer word was %s", label,
          controllers[peer_index].describe_entry(peer_entry)), UVM_LOW)
        fw.check_endpoint_entry_writeback(ep1_out, expected, "Skip writeback altered more than the Active bit");
        fw.ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
        if (!(status & fw.endpoint_intstat_mask(ep1_out))) begin
          `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: skip did not raise INTSTAT.%s: 0x%08h", label, ep1_out.short_name(), status))
        end
        fw.clear_endpoint_interrupt(ep1_out);
      end
    join
    wait_retired(peer_index, peer_endpoint, label);
    if (peer_endpoint.direction == USB_DIRECTION_OUT) begin
      check_out_payload(peer_index, peer_offset, skip_peer_bytes, label);
    end

    // The skipped endpoint must still accept data.
    arm_out(skip_index, 64, skip_buffer_offset);
    recovery = device_transfer(skip_index, ep1_out, 64, $sformatf("DEV%0d post-skip bulk OUT", skip_index));
    run_host(recovery);
    wait_retired(skip_index, ep1_out, label);
    check_out_payload(skip_index, skip_buffer_offset, 64, label);
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: passed", label), UVM_LOW)
  endtask

  // ---------------------------------------------------------------------------
  // TOGGLE scenario
  // ---------------------------------------------------------------------------

  // Move one endpoint direction to DATA1 with checked single-packet transfers.
  task prime_to_data1(int unsigned index, usb_endpoint_cfg endpoint);
    svt_usb_packet::pid_name_enum last;
    svt_usb_packet::pid_name_enum token;
    int unsigned since;
    logic [31:0] offset;

    token = endpoint.direction == USB_DIRECTION_IN ? svt_usb_packet::IN : svt_usb_packet::OUT;
    offset = endpoint.direction == USB_DIRECTION_IN ? in_buffer_offset : out_buffer_offset;
    for (int unsigned attempt = 0; attempt < 2; attempt++) begin
      since = recorder.mark();
      if (endpoint.direction == USB_DIRECTION_IN) begin
        arm_in(index, 8, offset);
      end else begin
        arm_out(index, 8, offset);
      end
      run_host(device_transfer(index, endpoint, 8, $sformatf("DEV%0d %s prime %0d", index, endpoint.short_name(), attempt)));
      wait_retired(index, endpoint, "Toggle prime");
      if (endpoint.direction == USB_DIRECTION_OUT) begin
        check_out_payload(index, offset, 8, "Toggle prime");
      end
      last = last_data_pid(since, device_address(index), 4'(endpoint.ep_number), token, "Toggle prime");
      if (last == svt_usb_packet::DATA0) begin
        `uvm_info("USB_DUAL_DEV", $sformatf("DEV%0d %s toggle is now DATA1", index, endpoint.short_name()), UVM_LOW)
        return;
      end
    end
    `uvm_fatal("USB_DUAL_DEV", $sformatf("DEV%0d %s did not alternate DATA0/DATA1", index, endpoint.short_name()))
  endtask

  task toggle_device(int unsigned index);
    int unsigned since;
    bit [6:0] address;
    usb_dual_dev_ep_host_seq stalled;
    string label;

    address = device_address(index);
    label = $sformatf("DEV%0d halt", index);
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: starting endpoint halt and toggle-reset checks", label), UVM_LOW)
    prime_to_data1(index, ep1_in);
    prime_to_data1(index, ep1_out);
    // The OUT toggle is device state that the wire does not show; read it.
    wait_toggle(index, ep1_in, 1'b1, {label, " before halt"});
    wait_toggle(index, ep1_out, 1'b1, {label, " before halt"});

    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_SET_HALT, 8'h81);
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_SET_HALT, 8'h01);
    since = recorder.mark();
    stalled = device_transfer(index, ep1_in, 8, $sformatf("DEV%0d halted bulk IN", index));
    stalled.expected_outcome = usb_dual_dev_ep_host_seq::EXPECT_STALL;
    run_host(stalled);
    stalled = device_transfer(index, ep1_out, 8, $sformatf("DEV%0d halted bulk OUT", index));
    stalled.expected_outcome = usb_dual_dev_ep_host_seq::EXPECT_STALL;
    run_host(stalled);
    expect_stall_recorded(since, address, 1, svt_usb_packet::IN, label);
    expect_stall_recorded(since, address, 1, svt_usb_packet::OUT, label);

    since = recorder.mark();
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_GET_STATUS, 8'h81, 1'b1);
    expect_pid(first_data_pid(since, address, 0, svt_usb_packet::IN, label), svt_usb_packet::DATA1,
               $sformatf("%s GetStatus data stage", label));
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_CLEAR_HALT, 8'h81);
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_CLEAR_HALT, 8'h01);
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_GET_STATUS, 8'h81, 1'b0);
    endpoint_request(index, usb_dual_dev_request_host_seq::ENDPOINT_GET_STATUS, 8'h01, 1'b0);

    since = recorder.mark();
    arm_in(index, 8, in_buffer_offset);
    run_host(device_transfer(index, ep1_in, 8, $sformatf("DEV%0d bulk IN after clear halt", index)));
    wait_retired(index, ep1_in, label);
    arm_out(index, 8, out_buffer_offset);
    run_host(device_transfer(index, ep1_out, 8, $sformatf("DEV%0d bulk OUT after clear halt", index)));
    wait_retired(index, ep1_out, label);
    // TR = 1 is applied when the DMA reads the word; one accepted
    // DATA0 packet then advances the toggle to 1 again.
    wait_toggle(index, ep1_in, 1'b1, {label, " after one DATA0 IN"});
    wait_toggle(index, ep1_out, 1'b1, {label, " after one DATA0 OUT"});
    check_out_payload(index, out_buffer_offset, 8, label);
    expect_pid(first_data_pid(since, address, 1, svt_usb_packet::IN, label), svt_usb_packet::DATA0,
               $sformatf("%s first IN after ClearFeature(ENDPOINT_HALT)", label));
    expect_pid(first_data_pid(since, address, 1, svt_usb_packet::OUT, label), svt_usb_packet::DATA0,
               $sformatf("%s first OUT after ClearFeature(ENDPOINT_HALT)", label));
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: passed", label), UVM_LOW)
  endtask

  // Restart the SVT host data toggle of one device endpoint at DATA0.
  task reset_host_toggle(int unsigned index, usb_endpoint_cfg endpoint, string label);
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;
    int unsigned address;
    int unsigned ep_number;
    svt_usb_types::ep_direction_enum ep_direction;

    address = device_address(index);
    ep_number = endpoint.ep_number;
    ep_direction = endpoint.direction == USB_DIRECTION_IN ? svt_usb_types::IN : svt_usb_types::OUT;
    reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("reset_host_toggle");
    if (!reset_seqnum.randomize() with {
          dev_add == local::address;
          ep_number == local::ep_number;
          dir_seq == local::ep_direction;
        }) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: unable to randomize the endpoint sequence number reset", label))
    end
    reset_seqnum.start(p_sequencer.host_sequencer.prot_service_sequencer);
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: SVT host %s toggle restarted at DATA0", label, endpoint.short_name()), UVM_LOW)
  endtask

  // Explicit firmware toggle reset on EP1 IN, on the given buffer word (buffer 1
  // uses double buffering with EPINUSE selecting it). Precondition: host and
  // device are both at DATA1. The host restarts its toggle at DATA0. TR = 1 on an
  // inactive word is applied when the DMA reads the word for a NAKed IN (device
  // now DATA0). Firmware then arms the word without TR. If the reset were lost the
  // device would send DATA1, which the host must discard (USB 2.0 8.6.4) and the
  // transfer would not complete.
  task explicit_toggle_check(int unsigned index, int unsigned buffer_select);
    usb_dual_dev_init_seq fw;
    usb_dual_dev_ep_host_seq transfer;
    usb_ep_entry_t entry;
    logic [31:0] mask;
    logic [31:0] value;
    logic [7:0] base;
    int unsigned since;
    string label;

    fw = controllers[index];
    label = $sformatf("DEV%0d explicit toggle reset buffer %0d", index, buffer_select);
    prime_to_data1(index, ep1_in);
    wait_toggle(index, ep1_in, 1'b1, {label, " before reset"});
    mask = ep1_in.csr_bit_mask();
    if (buffer_select == 1) begin
      fw.ral_read32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, value);
      fw.ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, value | mask);
      fw.ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, value);
      fw.ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, value | mask);
    end
    base = payload_base(index, USB_DIRECTION_IN);
    for (int unsigned offset = 0; offset < 8; offset += 4) begin
      logic [31:0] word;

      for (int unsigned lane = 0; lane < 4; lane++) begin
        word[8 * lane +: 8] = usb_dual_dev_ep_host_seq::stream_byte(base, offset + lane);
      end
      fw.write32(fw.device_sram_target(), in_buffer_offset + offset, word);
    end
    reset_host_toggle(index, ep1_in, label);
    entry = fw.endpoint_entry(1'b0, 1'b0, 0, in_buffer_offset);
    entry.toggle_reset = 1'b1;
    fw.write_endpoint_entry(ep1_in, entry, buffer_select);
    since = recorder.mark();
    transfer = device_transfer(index, ep1_in, 8, label);
    fork
      begin
        run_host(transfer);
      end
      begin
        realtime deadline;

        deadline = $realtime + device_timeout;
        while (!recorder.nak_recorded(since, device_address(index), 1, svt_usb_packet::IN)) begin
          if ($realtime >= deadline) begin
            `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: no NAKed IN consumed the TR = 1 word", label))
          end
          #1us;
        end
        wait_toggle(index, ep1_in, 1'b0, {label, " after TR = 1"});
        entry = fw.endpoint_entry(1'b1, 1'b0, 8, in_buffer_offset);
        fw.write_endpoint_entry(ep1_in, entry, buffer_select);
        `uvm_info("USB_DUAL_DEV", $sformatf("%s: TR = 1 consumed on a NAK; armed: %s", label, fw.describe_entry(entry)), UVM_LOW)
      end
    join
    expect_pid(first_data_pid(since, device_address(index), 1, svt_usb_packet::IN, label), svt_usb_packet::DATA0, label);
    wait_retired(index, ep1_in, label, buffer_select);
    wait_toggle(index, ep1_in, 1'b1, {label, " after DATA0 was sent"});
    // The next IN (buffer 0 in both modes: single buffer, or EPINUSE flipped
    // back after buffer 1) must carry DATA1 and be accepted by the host.
    since = recorder.mark();
    entry = fw.endpoint_entry(1'b1, 1'b0, 8, in_buffer_offset);
    fw.write_endpoint_entry(ep1_in, entry, 0);
    run_host(device_transfer(index, ep1_in, 8, {label, " follow-up"}));
    wait_retired(index, ep1_in, label, 0);
    expect_pid(first_data_pid(since, device_address(index), 1, svt_usb_packet::IN, label), svt_usb_packet::DATA1,
               {label, " follow-up IN"});
    if (buffer_select == 1) begin
      fw.ral_read32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, value);
      fw.ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, value & ~mask);
      fw.ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, value);
      fw.ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, value & ~mask);
    end
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: passed", label), UVM_LOW)
  endtask

  function usb_dual_dev_ep_host_seq hub_poll(string label);
    usb_dual_dev_ep_host_seq poll;

    poll = usb_dual_dev_ep_host_seq::type_id::create(label);
    poll.transfer_label = label;
    poll.device_anchor_index = 0;
    poll.device_address = p_sequencer.cfg.device_address;
    // The hub status endpoint is anchor 1 on the hub anchor (usb_hub_init_host_seq).
    poll.endpoint_anchor_index = 1;
    poll.ep_number = 1;
    poll.direction = USB_DIRECTION_IN;
    poll.transfer_type = USB_TRANSFER_TYPE_INTERRUPT;
    poll.max_packet_size = 1;
    poll.payload_byte_count = 1;
    poll.payload_base = 8'h00;
    // USB 2.0 11.12.4 / Figure 11-22: bit N is port N; port 2 is DEV1.
    poll.expected_in = '{8'h04};
    poll.transfer_timeout = device_timeout;
    return poll;
  endfunction

  task toggle_hub();
    int unsigned since;
    svt_usb_packet::pid_name_enum expected;
    usb_dual_dev_ep_host_seq stalled;
    bit [6:0] hub_address;
    string label;

    label = "Hub EP1 halt";
    hub_address = p_sequencer.cfg.device_address;
    `uvm_info("USB_DUAL_DEV", "Hub status-change endpoint: suspend and resume port 2 to set C_PORT_SUSPEND", UVM_LOW)
    // Table 11-17: PORT_SUSPEND = 2, C_PORT_SUSPEND = 18.
    hub_port_request(1'b1, 2, 2);
    #100us;
    // Table 11-21 bit 2 PORT_SUSPEND. Without a real suspend, usb2#169 can set
    // C_PORT_SUSPEND on the clear alone.
    wait_port_status(2, 2, 1'b1, {label, " suspend"});
    hub_port_request(1'b0, 2, 2);
    // 11.24.2.7.2.3: C_PORT_SUSPEND is set when the resume completes.
    wait_port_change(2, 2, label);
    if (last_port_status[0][2] !== 1'b0) begin
      `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: port 2 still suspended with C_PORT_SUSPEND set: %p", label, last_port_status))
    end
    since = recorder.mark();
    for (int unsigned poll_index = 0; poll_index < 3; poll_index++) begin
      run_host(hub_poll($sformatf("Hub status poll %0d", poll_index)));
    end
    expected = svt_usb_packet::DATA0;
    begin
      usb_toggle_record found[$];

      recorder.data_records(since, hub_address, 1, svt_usb_packet::IN, found);
      if (found.size() < 3) begin
        `uvm_fatal("USB_DUAL_DEV", $sformatf("%s: expected 3 status data packets, recorded %0d", label, found.size()))
      end
      foreach (found[index]) begin
        if (index >= 3) begin
          break;
        end
        expect_pid(found[index].data_pid, expected, $sformatf("Hub status poll %0d", index));
        expected = expected == svt_usb_packet::DATA0 ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0;
      end
    end
    endpoint_request(-1, usb_dual_dev_request_host_seq::ENDPOINT_SET_HALT, 8'h81);
    since = recorder.mark();
    stalled = hub_poll("Hub halted status poll");
    stalled.expected_outcome = usb_dual_dev_ep_host_seq::EXPECT_STALL;
    run_host(stalled);
    expect_stall_recorded(since, hub_address, 1, svt_usb_packet::IN, label);
    endpoint_request(-1, usb_dual_dev_request_host_seq::ENDPOINT_GET_STATUS, 8'h81, 1'b1);
    endpoint_request(-1, usb_dual_dev_request_host_seq::ENDPOINT_CLEAR_HALT, 8'h81);
    endpoint_request(-1, usb_dual_dev_request_host_seq::ENDPOINT_GET_STATUS, 8'h81, 1'b0);
    since = recorder.mark();
    run_host(hub_poll("Hub status poll after clear halt"));
    expect_pid(first_data_pid(since, hub_address, 1, svt_usb_packet::IN, label), svt_usb_packet::DATA0,
               "Hub status poll after ClearFeature(ENDPOINT_HALT)");
    hub_port_request(1'b0, 18, 2);
    `uvm_info("USB_DUAL_DEV", $sformatf("%s: passed", label), UVM_LOW)
  endtask

  virtual task body();
    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled || p_sequencer.cfg.active_devices !== 2'b11) begin
      `uvm_fatal("USB_DUAL_DEV", "Dual-device scenarios require hub mode with DEV0 and DEV1 active")
    end
    p_sequencer.cfg.validate_init_fixture();
    `uvm_info("USB_DUAL_DEV", $sformatf("Starting dual-device scenario %s at %s", scenario.name(), p_sequencer.cfg.speed.name()), UVM_LOW)
    if (p_sequencer.cfg.speed == USB_SPEED_FULL) begin
      if (skip_peer_bytes > 1000) begin
        skip_peer_bytes = 1000;
      end
      // device_timeout bounds each host transfer and each firmware wait, not a
      // whole phase. At FS (about 1.5 bytes/us) the Phase B peer transfer
      // alone takes about 0.7 ms, plus NAKs while the other device is served.
      if (device_timeout < 10ms) begin
        device_timeout = 10ms;
      end
    end
    run_initialization();
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    attach_recorder();
    case (scenario)
      SCENARIO_TRAFFIC: begin
        traffic_concurrent();
        traffic_skip_during_peer(1, 0, ep1_out);
        traffic_skip_during_peer(0, 1, ep1_in);
      end
      SCENARIO_TOGGLE: begin
        toggle_device(0);
        toggle_device(1);
        toggle_hub();
      end
      SCENARIO_TOGGLE_EXPLICIT: begin
        explicit_toggle_check(0, 0);
        explicit_toggle_check(1, 1);
      end
      default: begin
        `uvm_fatal("USB_DUAL_DEV", "Unknown scenario")
      end
    endcase
    detach_recorder();
    completed = 1'b1;
    `uvm_info("USB_DUAL_DEV", $sformatf("Dual-device scenario %s completed", scenario.name()), UVM_LOW)
  endtask
endclass
