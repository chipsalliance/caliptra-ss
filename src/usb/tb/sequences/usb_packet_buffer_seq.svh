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

// Shared packet-memory ownership checks, supplementing native continuous USB
// checking. Reuses the endpoint/RAL byte-lane utilities for bulk and periodic IO.
class usb_packet_buffer_seq extends usb_base_seq;
  `uvm_object_utils(usb_packet_buffer_seq)

  localparam logic [31:0] BUFFER_SENTINEL = 32'heeee_eeee;
  localparam int unsigned PACKET_POINTER_BYTES = 64;
  localparam int unsigned GUARD_BYTES = 64;
  localparam time PACKET_POLL_INTERVAL = 500ns;
  localparam time PACKET_PROGRESS_INTERVAL = 500us;

  typedef enum {USB_PACKET_GUARDED, USB_PACKET_PAYLOAD_ONLY, USB_PACKET_HOST_CHECKED} usb_packet_scope_e;

  // Construct reusable packet-memory operations through the factory.
  function new(string name = "usb_packet_buffer_seq");
    super.new(name);
  endfunction

  // Align bench-owned storage/guards to the compound address-field granularity,not hardware cursor progression.
  function int unsigned packet_allocation_bytes(int unsigned bytes);
    return ((bytes + PACKET_POINTER_BYTES - 1) / PACKET_POINTER_BYTES) * PACKET_POINTER_BYTES;
  endfunction

  // Preserve the memory-helper API while sharing its oracle with the passive periodic checker and OUT stimulus.
  function logic [7:0] packet_pattern_byte(logic [7:0] base, int unsigned index,
                                           int unsigned packet_bytes = 0, logic [7:0] stride = 0);
    return usb_packet_pattern_byte(base, index, packet_bytes, stride);
  endfunction

  // Prepare only the declared memory scope. Legacy payload-only buffers may abut;
  // host-checked IN intentionally has no additional SRAM preservation assertions.
  task prepare_packet_region(logic [31:0] address, int unsigned capacity, int unsigned bytes,
                             logic [7:0] base, bit in_direction, usb_packet_scope_e check_scope,
                             int unsigned packet_bytes = 0, logic [7:0] stride = 0, int unsigned stream_offset = 0);
    if (bytes > capacity) `uvm_fatal("USB_PACKET_BUFFER", "Initialization exceeds packet buffer capacity")
    if (check_scope === USB_PACKET_GUARDED) begin
      capacity = packet_allocation_bytes(capacity);
      check_buffer_clear_of_endpoint_list("Packet buffer and guards", address - GUARD_BYTES, capacity + 2 * GUARD_BYTES);
      fill_endpoint_buffer(address - GUARD_BYTES, capacity + 2 * GUARD_BYTES, BUFFER_SENTINEL);
    end else begin
      check_buffer_clear_of_endpoint_list("Packet payload", address, capacity);
      if (!in_direction) fill_endpoint_buffer(address, capacity, BUFFER_SENTINEL);
    end
    if (in_direction) begin
      for (int unsigned offset = 0; offset < bytes; offset += 4) begin
        logic [31:0] word_value;
        for (int unsigned lane = 0; lane < 4; lane++) begin
          word_value[8*lane +: 8] = packet_pattern_byte(base, stream_offset + offset + lane, packet_bytes, stride);
        end
        write_sram_bytes(USB_DEV0_SRAM, address + offset, word_value, bytes - offset);
      end
    end
  endtask

  // Require known, stable software ownership after explicit reclaim without predicting oversized residual/status/cursor arithmetic.
  task check_reclaimed_packet_entry(usb_endpoint_cfg endpoint, usb_ep_entry_t reclaimed, int unsigned buffer_select, string label);
    usb_ep_entry_t stable;
    logic [31:0] memory_bytes;
    logic [31:0] cursor;

    read_endpoint_entry(endpoint, stable, buffer_select);
    memory_bytes = sram_implemented_bytes(USB_DEV0_SRAM);
    cursor = entry_buffer_byte_offset(reclaimed);
    if ($isunknown({reclaimed, stable, memory_bytes}) || !(reclaimed.active === 1'b0) || !(stable === reclaimed) ||
        memory_bytes === 0 || cursor >= memory_bytes || 32'(reclaimed.nbytes) > memory_bytes - cursor) begin
      `uvm_fatal("USB_CAPACITY_RECLAIM", {label, " reclaimed descriptor must be known, inactive, in-RAM and stable without rearm"})
      return;
    end
    `uvm_info("USB_CAPACITY_RECLAIM", $sformatf("%s selected buffer=%0d ownership/range/two-read stability checked; oversized residual/status unasserted",
      label, buffer_select), UVM_LOW)
  endtask

  // Check only forbidden OUT writes after the caller fences the service and reclaims the selected buffer; payload/error policy is unasserted.
  task check_capacity_redzone(logic [31:0] address, int unsigned armed_bytes, int unsigned footprint_bytes, string label);
    logic [31:0] observed;
    int unsigned checked_words;

    if ($isunknown({address, armed_bytes, footprint_bytes}) || armed_bytes === 0 || armed_bytes >= footprint_bytes ||
        armed_bytes % PACKET_POINTER_BYTES != 0 ||
        footprint_bytes % PACKET_POINTER_BYTES != 0 || address < GUARD_BYTES) begin
      `uvm_fatal("USB_CAPACITY_REDZONE", "Forbidden-write oracle requires distinct full-footprint storage and an aligned capacity boundary")
      return;
    end
    checked_words = 0;
    `uvm_info("USB_CAPACITY_REDZONE", $sformatf("%s checking leading guard and byte-exact forbidden range [0x%08h,0x%08h)",
      label, address + armed_bytes, address + footprint_bytes + GUARD_BYTES), UVM_LOW)
    for (int unsigned offset = 0; offset < GUARD_BYTES; offset += 4) begin
      read32(USB_DEV0_SRAM, address - GUARD_BYTES + offset, observed);
      if (!(observed === BUFFER_SENTINEL)) `uvm_fatal("USB_CAPACITY_REDZONE", "Oversized OUT changed the leading guard")
      checked_words++;
    end
    for (int unsigned offset = armed_bytes; offset < footprint_bytes + GUARD_BYTES; offset += 4) begin
      read32(USB_DEV0_SRAM, address + offset, observed);
      if (!(observed === BUFFER_SENTINEL)) begin
        `uvm_fatal("USB_CAPACITY_REDZONE", $sformatf("%s forbidden write at 0x%08h: actual=%08h expected=%08h",
          label, address + offset, observed, BUFFER_SENTINEL))
      end
      checked_words++;
    end
    `uvm_info("USB_CAPACITY_REDZONE", $sformatf("%s no-write boundary checked: armed=%0d footprint=%0d verified_bytes=%0d; payload/status unasserted",
      label, armed_bytes, footprint_bytes, checked_words * 4), UVM_LOW)
  endtask

  // Preserve the existing guarded helper interface and defaults for all consumers.
  task prepare_packet_buffer(logic [31:0] address, int unsigned capacity, int unsigned bytes, logic [7:0] base, bit in_direction);
    prepare_packet_region(address, capacity, bytes, base, in_direction, USB_PACKET_GUARDED);
  endtask

  // Compare exact payload and guards; IN stays strict. Without a finer tail
  // contract, retain the conservative OUT nonpayload exclusion in its final bench allocation.
  task check_packet_region(logic [31:0] address, int unsigned capacity, int unsigned bytes,
                           logic [7:0] base, bit in_direction, string label, usb_packet_scope_e check_scope,
                           int unsigned packet_bytes = 0, logic [7:0] stride = 0, int unsigned stream_offset = 0);
    logic [31:0] observed;
    logic [31:0] expected;
    logic [31:0] compare_mask;
    int unsigned receive_allocation;
    int unsigned unchecked_tail;
    int first_offset;
    int last_offset;

    if (bytes > capacity) `uvm_fatal("USB_PACKET_BUFFER", "Payload exceeds packet buffer capacity")
    if (check_scope === USB_PACKET_HOST_CHECKED) begin
      if (!in_direction) `uvm_fatal("USB_PACKET_BUFFER", "OUT payload cannot use host-only checking")
      `uvm_info("USB_PACKET_BUFFER", {label, " IN bytes require native host completion; SRAM nonpayload is intentionally unasserted"}, UVM_LOW)
      return;
    end
    receive_allocation = packet_allocation_bytes(bytes);
    unchecked_tail = (!in_direction && check_scope === USB_PACKET_GUARDED) ? receive_allocation - bytes : 0;
    if (check_scope === USB_PACKET_GUARDED) capacity = packet_allocation_bytes(capacity);
    first_offset = check_scope === USB_PACKET_GUARDED ? -int'(GUARD_BYTES) : 0;
    last_offset = check_scope === USB_PACKET_GUARDED ? int'(capacity + GUARD_BYTES) : int'(bytes);
    `uvm_info("USB_PACKET_BUFFER", $sformatf("%s checking %s scope=%s payload=%0d allocation=%0d unasserted_OUT_tail=%0d",
      label, in_direction ? "IN" : "OUT", check_scope.name(), bytes, capacity, unchecked_tail), UVM_LOW)
    for (int offset = first_offset; offset < last_offset; offset += 4) begin
      expected = BUFFER_SENTINEL;
      compare_mask = '1;
      for (int lane = 0; lane < 4; lane++) begin
        if (offset + lane >= 0 && offset + lane < int'(bytes)) begin
          expected[8*lane +: 8] = packet_pattern_byte(base, stream_offset + offset + lane, packet_bytes, stride);
        end
      end
      // Compound documentation does not define partial OUT allocation-tail preservation.
      // Preserve the existing exclusion; payload and outer guards remain checked.
      if (check_scope === USB_PACKET_PAYLOAD_ONLY || (!in_direction && offset >= 0 && offset < int'(receive_allocation))) begin
        compare_mask = byte_lane_mask(bytes > offset ? bytes - offset : 0);
      end
      if (compare_mask === 32'b0) continue;
      read32(USB_DEV0_SRAM, address + offset, observed);
      if (!((observed & compare_mask) === (expected & compare_mask))) begin
        `uvm_fatal("USB_PACKET_BUFFER", $sformatf("%s byte/guard mismatch at 0x%08h: actual=%08h expected=%08h mask=%08h",
          label, address + offset, observed, expected, compare_mask))
      end
    end
    `uvm_info("USB_PACKET_BUFFER", $sformatf("%s verified payload=%0d preserved_nonpayload=%0d guard_bytes=%0d unasserted_OUT_tail=%0d",
      label, bytes, check_scope === USB_PACKET_GUARDED ? capacity - bytes - unchecked_tail : 0,
      check_scope === USB_PACKET_GUARDED ? 2 * GUARD_BYTES : 0, unchecked_tail), UVM_LOW)
  endtask

  // Retain strict guards and the existing receive-tail exclusion by default.
  task check_packet_buffer(logic [31:0] address, int unsigned capacity, int unsigned bytes,
                           logic [7:0] base, bit in_direction, string label);
    check_packet_region(address, capacity, bytes, base, in_direction, label, USB_PACKET_GUARDED);
  endtask

  // Predict compound4.2.3 ownership/residual/status only; address bits are excluded from this expectation.
  function usb_ep_entry_t retired_packet_status(usb_ep_entry_t armed, int unsigned bytes);
    usb_ep_entry_t expected;

    if (bytes > armed.nbytes) `uvm_fatal("USB_PACKET_BUFFER", "Consumed bytes exceed armed NBytes")
    expected = armed;
    expected.active = 1'b0;
    expected.nbytes -= bytes;
    expected.buffer_offset = '0;
    return expected;
  endfunction

  // All pending slots share an absolute deadline while the public base poll owns
  // reads/progress. The outer guard prevents time-argument rounding extending it.
  task check_packet_retired_until(usb_endpoint_cfg endpoint, usb_ep_entry_t armed, int unsigned bytes,
                                 realtime deadline, string label, int unsigned buffer_select = 0);
    usb_ep_entry_t observed;
    usb_ep_entry_t expected;
    usb_ep_entry_t status_mask;
    usb_ep_entry_t stable;
    usb_ep_entry_t active_mask;
    logic [31:0] observed_word;
    realtime remaining;
    bit poll_completed;
    logic [31:0] memory_bytes;
    logic [31:0] observed_address;
    longint signed observed_delta;

    memory_bytes = sram_implemented_bytes(USB_DEV0_SRAM);
    if ($isunknown({armed, memory_bytes}) || memory_bytes === 0) begin
      `uvm_fatal("USB_PACKET_BUFFER", {label, " requires known command fields and an assigned packet RAM"})
      return;
    end
    expected = retired_packet_status(armed, bytes);
    // Compound documentation defines the address representation,but not its retirement rounding policy.
    status_mask = '1;
    status_mask.buffer_offset = '0;
    active_mask = '0;
    active_mask.active = 1'b1;
    remaining = deadline - $realtime;
    if (remaining <= 0) `uvm_fatal("USB_PACKET_BUFFER", {label, " retirement deadline already expired"})
    poll_completed = 1'b0;
    observed_word = 'x;
    stable = 'x;
    `uvm_info("USB_PACKET_BUFFER", $sformatf("Waiting for %s buffer=%0d bytes=%0d deadline=%0t",
      label, buffer_select, bytes, deadline), UVM_LOW)
    fork
      begin
        fork
          begin
            poll_csr_bits(
              .label($sformatf("%s buffer %0d retirement", label, buffer_select)),
              .register_handle(null),
              .mask(active_mask),
              .want_set(1'b0),
              .timeout(time'(remaining)),
              .final_value(observed_word),
              .poll_interval(PACKET_POLL_INTERVAL),
              .progress_interval(PACKET_PROGRESS_INTERVAL),
              .endpoint(endpoint),
              .buffer_select(buffer_select)
            );
            // Active0 returns ownership; no firmware write/rearm occurs between these architectural samples.
            read_endpoint_entry(endpoint, stable, buffer_select);
            poll_completed = usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin
            #(remaining);
          end
        join_any
        disable fork;
      end
    join
    observed = observed_word;
    if (!poll_completed || $isunknown({observed, stable}) ||
        !((observed & status_mask) === (expected & status_mask))) begin
      `uvm_fatal("USB_PACKET_BUFFER", $sformatf("%s compound status/knownness/deadline mismatch: observed=%s expected_status=%08h mask=%08h",
        label, describe_entry(observed), expected, status_mask))
      return;
    end
    observed_address = entry_buffer_byte_offset(observed);
    if (observed_address >= memory_bytes || 32'(observed.nbytes) > memory_bytes - observed_address) begin
      `uvm_fatal("USB_PACKET_BUFFER", $sformatf("%s retired cursor/residual span exceeds DEV0 RAM: cursor=%08h remaining=%0d RAM=%0d",
        label, observed_address, observed.nbytes, memory_bytes))
      return;
    end
    if (!(stable === observed)) begin
      `uvm_fatal("USB_PACKET_BUFFER", $sformatf("%s unowned descriptor changed without firmware rearm: first=%s second=%s",
        label, describe_entry(observed), describe_entry(stable)))
      return;
    end
    observed_delta = longint'(observed_address) - longint'(entry_buffer_byte_offset(armed));
    `uvm_info("USB_PACKET_BUFFER",
      $sformatf({"%s buffer=%0d compound status/residual/RAM range and two-read unowned stability checked: ",
                 "cursor=%08h observed_delta=%0d; exact cursor progression unspecified"},
        label, buffer_select, observed_address, observed_delta), UVM_LOW)
  endtask

  // Preserve the relative-time API while using compound status/range and retired-word consistency checks.
  task check_packet_retired(usb_endpoint_cfg endpoint, usb_ep_entry_t armed, int unsigned bytes,
                           time timeout, string label, int unsigned buffer_select = 0);
    check_packet_retired_until(endpoint, armed, bytes, $realtime + timeout, label, buffer_select);
  endtask
endclass
