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

// Firmware-side endpoint sweep for one configured controller (device_index).
// Every generic endpoint runs one lane; up to max_lanes lanes overlap, in a
// random order. Each lane, using its own endpoint bits only:
//   A. 3-packet transfer: toggle 0->1->0->1, retire, INTSTAT set then W1C.
//   B. SET_FEATURE(HALT): STALL on the endpoint, GET_STATUS reports Halt;
//      CLEAR_FEATURE(HALT) resets the toggle on device (TR) and host (VIP).
//   C. 2-packet transfer starting at DATA0: TR applied, toggle ends at 0.
//   D. EPSKIP on an armed buffer: Active cleared, skip-done INTSTAT then W1C.
// Lanes finish with the endpoint idle: toggle 0, skip 0, status 0, Halt 0.
class usb_ep_sweep_dev_seq extends usb_packet_buffer_seq;
  `uvm_object_utils(usb_ep_sweep_dev_seq)

  // Lane buffers start clear of the EP list and the INIT EP0 buffers.
  localparam logic [31:0] LANE_BUFFER_BASE = 32'h0000_0400;
  localparam int unsigned TRANSFER_PACKETS = 3;
  localparam int unsigned RECOVERY_PACKETS = 2;
  // Per-packet pattern offset: 512-byte HS packets would otherwise repeat the
  // 256-byte incrementing pattern, hiding repeated or reordered packets.
  localparam logic [7:0] PACKET_STRIDE = 8'h11;

  usb_ep_sweep_host_seq host;
  int unsigned slot;
  bit [6:0] address;
  int unsigned max_lanes = 4;
  time lane_timeout = 1ms;
  int unsigned completed_lanes;
  bit completed;
  // Optional 3-party phase barrier with the owner and the other controller:
  // (1) all lanes and the hub thread end, (2) post-sweep checks end,
  // (3) the owner has re-admitted a child and stopped the EP0 services.
  uvm_barrier phase_barrier;
  // usbhsd.rdl EPSKIP is sw=rw: a write replaces every pending skip bit, so
  // one skip request may be outstanding per controller.
  protected semaphore skip_lock;

  function new(string name = "usb_ep_sweep_dev_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_EP_SWEEP_DEV";
  endfunction

  // USB 2.0 9.6.6 bEndpointAddress: bit 7 direction, bits 3:0 number.
  function logic [7:0] endpoint_address(usb_endpoint_cfg endpoint);
    return 8'(endpoint.ep_number) | (endpoint.direction == USB_DIRECTION_IN ? 8'h80 : 8'h00);
  endfunction

  // Distinct per-controller, per-endpoint, per-phase payload pattern base.
  function logic [7:0] pattern_base(usb_endpoint_cfg endpoint, int unsigned phase);
    return 8'(endpoint.physical_index() * 8 + device_index * 101 + phase * 37);
  endfunction

  // Arm a software-owned entry by read-modify-write so firmware-set Stall,
  // TR and TV from a halt request are kept (PG 4.2.3).
  task arm_owned(usb_endpoint_cfg endpoint, int unsigned bytes, logic [31:0] buffer, output usb_ep_entry_t armed);
    usb_ep_entry_t entry;

    read_endpoint_entry(endpoint, entry);
    if (entry.active !== 1'b0 || entry.disabled !== 1'b0 || entry.stall !== 1'b0) begin
      `uvm_fatal(report_id(), $sformatf("%s is not an idle enabled endpoint: %s", endpoint.short_name(), describe_entry(entry)))
    end
    entry.active = 1'b1;
    entry.ep_type = 1'b0;
    entry.nbytes = bytes;
    entry.buffer_offset = buffer >> 6;
    write_endpoint_entry(endpoint, entry);
    armed = entry;
  endtask

  // EPTOGGLE is a read-only view of the hardware data toggle.
  task check_toggle(usb_endpoint_cfg endpoint, bit expected, string label);
    logic [31:0] toggles;

    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
    if ((toggles & endpoint.csr_bit_mask()) !== (expected ? endpoint.csr_bit_mask() : 32'h0)) begin
      `uvm_fatal(report_id(), $sformatf("%s: %s toggle expected %0b, EPTOGGLE=0x%08h", label, endpoint.short_name(), expected, toggles))
    end
  endtask

  // INTSTAT is write-one-to-clear; require this endpoint's bit to read back 0.
  task check_interrupt_cleared(usb_endpoint_cfg endpoint, string label);
    logic [31:0] status;

    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    if ((status & endpoint.csr_bit_mask()) !== 32'h0) begin
      `uvm_fatal(report_id(), $sformatf("%s: %s INTSTAT bit did not clear: INTSTAT=0x%08h", label, endpoint.short_name(), status))
    end
  endtask

  // Recheck every generic endpoint once all traffic has ended, so later lanes
  // cannot disturb an earlier lane's final state without detection.
  task check_idle_state(string when);
    usb_ep_entry_t entry;
    logic [31:0] mask;
    logic [31:0] toggles;
    logic [31:0] status;
    logic [31:0] skips;

    mask = 32'h0;
    foreach (p_sequencer.cfg.endpoint_cfgs[i]) begin
      mask |= p_sequencer.cfg.endpoint_cfgs[i].csr_bit_mask();
    end
    ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    ral_read32("EPSKIP", p_sequencer.reg_model.combo.dev0_csr.EPSKIP, skips);
    if (((toggles | status | skips) & mask) !== 32'h0) begin
      `uvm_fatal(report_id(), $sformatf("DEV%0d endpoint state not idle %s: EPTOGGLE=0x%08h INTSTAT=0x%08h EPSKIP=0x%08h mask=0x%08h",
        device_index, when, toggles, status, skips, mask))
    end
    foreach (p_sequencer.cfg.endpoint_cfgs[i]) begin
      for (int unsigned buffer_select = 0; buffer_select < 2; buffer_select++) begin
        read_endpoint_entry(p_sequencer.cfg.endpoint_cfgs[i], entry, buffer_select);
        if (entry.active !== 1'b0 || entry.disabled !== 1'b0 || entry.stall !== 1'b0 || entry.toggle_reset !== 1'b0) begin
          `uvm_fatal(report_id(), $sformatf("DEV%0d %s buffer %0d entry not idle %s: %s", device_index,
            p_sequencer.cfg.endpoint_cfgs[i].short_name(), buffer_select, when, describe_entry(entry)))
        end
      end
    end
    `uvm_info(report_id(), $sformatf("DEV%0d endpoint state idle %s on all %0d endpoints", device_index, when,
      p_sequencer.cfg.endpoint_cfgs.size()), UVM_LOW)
  endtask

  // One checked transfer of packets maximum-size packets on an armed buffer.
  task run_transfer(usb_endpoint_cfg endpoint, logic [31:0] buffer, int unsigned packets, int unsigned phase, string label);
    usb_ep_entry_t armed;
    usb_ep_entry_t writeback;
    byte unsigned out_data[$];
    byte unsigned in_data[$];
    int unsigned bytes;
    logic [7:0] base;
    bit in_direction;

    in_direction = endpoint.direction == USB_DIRECTION_IN;
    bytes = packets * endpoint.max_packet_size;
    base = pattern_base(endpoint, phase);
    prepare_packet_region(buffer, bytes, bytes, base, in_direction, USB_PACKET_PAYLOAD_ONLY,
                          endpoint.max_packet_size, PACKET_STRIDE);
    for (int unsigned i = 0; i < bytes && !in_direction; i++) begin
      out_data.push_back(packet_pattern_byte(base, i, endpoint.max_packet_size, PACKET_STRIDE));
    end
    arm_owned(endpoint, bytes, buffer, armed);
    // usb_dma.m.vhdl writes TR back as 0 after applying it.
    writeback = armed;
    writeback.toggle_reset = 1'b0;
    fork
      host.bulk(slot, address, endpoint, bytes, out_data, 1'b0, label, in_data);
      check_packet_retired_until(endpoint, writeback, bytes, $realtime + lane_timeout, label);
    join
    wait_for_endpoint_interrupt(endpoint, lane_timeout);
    check_interrupt_cleared(endpoint, label);
    if (in_direction) begin
      foreach (in_data[i]) begin
        if (in_data[i] !== packet_pattern_byte(base, i, endpoint.max_packet_size, PACKET_STRIDE)) begin
          `uvm_fatal(report_id(), $sformatf("%s IN byte %0d: host received 0x%02h, expected 0x%02h",
            label, i, in_data[i], packet_pattern_byte(base, i, endpoint.max_packet_size, PACKET_STRIDE)))
        end
      end
    end else begin
      check_packet_region(buffer, bytes, bytes, base, 1'b0, label, USB_PACKET_PAYLOAD_ONLY,
                          endpoint.max_packet_size, PACKET_STRIDE);
    end
  endtask

  task run_halt(usb_endpoint_cfg endpoint, string label);
    byte unsigned none[$];
    byte unsigned ignored[$];
    bit halted;

    host.set_endpoint_halt(slot, address, endpoint_address(endpoint), 1'b1, {label, "_SET_HALT"});
    host.endpoint_halted(slot, address, endpoint_address(endpoint), {label, "_STATUS_HALTED"}, halted);
    if (halted !== 1'b1) begin
      `uvm_fatal(report_id(), $sformatf("%s GET_STATUS did not report Halt", label))
    end
    if (endpoint.direction == USB_DIRECTION_OUT) begin
      repeat (endpoint.max_packet_size) begin
        none.push_back(8'h5a);
      end
    end
    host.bulk(slot, address, endpoint, endpoint.max_packet_size, none, 1'b1, {label, "_STALL"}, ignored);
    host.reset_host_endpoint(address, endpoint.ep_number, endpoint.direction);
    host.set_endpoint_halt(slot, address, endpoint_address(endpoint), 1'b0, {label, "_CLEAR_HALT"});
    host.endpoint_halted(slot, address, endpoint_address(endpoint), {label, "_STATUS_CLEAR"}, halted);
    if (halted !== 1'b0) begin
      `uvm_fatal(report_id(), $sformatf("%s GET_STATUS still reports Halt", label))
    end
  endtask

  task run_skip(usb_endpoint_cfg endpoint, logic [31:0] buffer, string label);
    usb_ep_entry_t armed;
    usb_ep_entry_t observed;
    usb_ep_entry_t expected;
    usb_ep_entry_t active_mask;
    logic [31:0] observed_word;
    int unsigned bytes;

    bytes = endpoint.max_packet_size;
    prepare_packet_region(buffer, bytes, bytes, pattern_base(endpoint, 3),
      endpoint.direction == USB_DIRECTION_IN, USB_PACKET_PAYLOAD_ONLY);
    arm_owned(endpoint, bytes, buffer, armed);
    skip_lock.get();
    request_endpoint_skip(endpoint);
    wait_for_endpoint_skip_clear(endpoint, lane_timeout);
    skip_lock.put();
    // EPSKIP self-clears before the DMA writeback is granted, so wait for Active=0.
    active_mask = '0;
    active_mask.active = 1'b1;
    poll_csr_bits(
      .label({label, " skip writeback"}),
      .register_handle(null),
      .mask(active_mask),
      .want_set(1'b0),
      .timeout(lane_timeout),
      .final_value(observed_word),
      .endpoint(endpoint),
      .buffer_select(0)
    );
    // PG 4.2.1: skip clears only Active; the buffer word is otherwise unchanged.
    observed = observed_word;
    expected = armed;
    expected.active = 1'b0;
    if (observed !== expected) begin
      `uvm_fatal(report_id(), $sformatf("%s skip writeback: observed=%s expected=%s", label,
        describe_entry(observed), describe_entry(expected)))
    end
    wait_for_endpoint_interrupt(endpoint, lane_timeout);
    check_interrupt_cleared(endpoint, label);
  endtask

  task run_lane(usb_endpoint_cfg endpoint, logic [31:0] buffer);
    string label;

    label = $sformatf("DEV%0d_%s", device_index, endpoint.short_name());
    `uvm_info(report_id(), $sformatf("%s lane start: buffer=0x%05h MPS=%0d", label, buffer, endpoint.max_packet_size), UVM_LOW)
    check_toggle(endpoint, 1'b0, {label, "_START"});
    run_transfer(endpoint, buffer, TRANSFER_PACKETS, 0, {label, "_A"});
    check_toggle(endpoint, 1'b1, {label, "_A"});
    run_halt(endpoint, {label, "_B"});
    run_transfer(endpoint, buffer, RECOVERY_PACKETS, 1, {label, "_C"});
    check_toggle(endpoint, 1'b0, {label, "_C"});
    run_skip(endpoint, buffer, {label, "_D"});
    check_toggle(endpoint, 1'b0, {label, "_END"});
    completed_lanes++;
    `uvm_info(report_id(), $sformatf("%s lane complete", label), UVM_LOW)
  endtask

  virtual task body();
    usb_endpoint_cfg endpoints[$];
    semaphore lanes;
    logic [31:0] initial_enables;
    logic [31:0] enables;
    int unsigned region_bytes;
    int unsigned region_count;

    completed = 1'b0;
    completed_lanes = 0;
    if (host == null || max_lanes == 0) begin
      `uvm_fatal(report_id(), "Endpoint sweep requires a host service and at least one lane")
    end
    skip_lock = new(1);
    lanes = new(max_lanes);
    endpoints = p_sequencer.cfg.endpoint_cfgs;
    // Enable every generic endpoint interrupt in one write; lanes never RMW INTEN.
    ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, initial_enables);
    enables = initial_enables;
    foreach (endpoints[i]) begin
      enables |= endpoints[i].csr_bit_mask();
    end
    ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, enables);
    region_bytes = 0;
    region_count = 0;
    foreach (endpoints[i]) begin
      region_bytes = packet_allocation_bytes(TRANSFER_PACKETS * endpoints[i].max_packet_size) > region_bytes ?
                     packet_allocation_bytes(TRANSFER_PACKETS * endpoints[i].max_packet_size) : region_bytes;
      // Lane buffers are indexed by physical endpoint, so the span ends after
      // the highest physical index, not after endpoints.size() regions.
      region_count = endpoints[i].physical_index() + 1 > region_count ? endpoints[i].physical_index() + 1 : region_count;
    end
    if (LANE_BUFFER_BASE + region_count * region_bytes > USB_DEV0_RAM_DEPTH * (USB_PACKET_RAM_DATA_WIDTH / 8)) begin
      `uvm_fatal(report_id(), $sformatf("Lane buffers do not fit packet memory: base=0x%05h regions=%0d region_bytes=%0d",
        LANE_BUFFER_BASE, region_count, region_bytes))
    end
    endpoints.shuffle();
    `uvm_info(report_id(), $sformatf("DEV%0d sweeping %0d endpoints with up to %0d concurrent lanes",
      device_index, endpoints.size(), max_lanes), UVM_LOW)
    foreach (endpoints[i]) begin
      automatic usb_endpoint_cfg endpoint = endpoints[i];
      automatic logic [31:0] buffer = LANE_BUFFER_BASE + endpoint.physical_index() * region_bytes;
      fork
        begin
          lanes.get();
          #($urandom_range(0, 2000) * 1ns);
          run_lane(endpoint, buffer);
          lanes.put();
        end
      join_none
    end
    wait fork;
    // Restore the interrupt enables INIT left; every lane has retired its status.
    ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, initial_enables);
    if (completed_lanes != endpoints.size()) begin
      `uvm_fatal(report_id(), $sformatf("DEV%0d completed %0d of %0d lanes", device_index, completed_lanes, endpoints.size()))
    end
    if (phase_barrier != null) begin
      phase_barrier.wait_for();
    end
    check_idle_state("after the sweep");
    if (phase_barrier != null) begin
      phase_barrier.wait_for();
      phase_barrier.wait_for();
      // Re-admission changed only Disabled on one controller and its bus reset
      // cleared that controller's toggles; every endpoint must still be idle.
      check_idle_state("at shutdown");
    end
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("DEV%0d endpoint sweep complete: %0d lanes", device_index, completed_lanes), UVM_LOW)
  endtask
endclass
