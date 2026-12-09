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
// Controller-selected endpoint utilities for usb_base_seq, defaulting to DEV0.
// Canonical DEV0 field geometry is checked when routing RAL operations to DEV1.
// This file is included inside the
// usb_base_seq class body and is not compiled on its own.
//
// Every routine addresses an endpoint through a usb_endpoint_cfg resolved from
// the environment, never a literal index, so the endpoint layout can be
// reordered or extended in usb_env_cfg without editing any sequence. Endpoint
// list words use the usb_ep_entry_t layout declared in usb_tb_pkg.

  // ---------------------------------------------------------------------------
  // Endpoint-list entry encoding and decoding
  // ---------------------------------------------------------------------------

  // Encode one DEV0 endpoint-list word from ownership, stall, byte-count, and
  // 64-byte-aligned packet-buffer fields. Values the hardware field cannot hold
  // are fatal rather than silently truncated.
  function usb_ep_entry_t endpoint_entry(bit active, bit stall, int unsigned byte_count, logic [31:0] buffer_offset);
    usb_ep_entry_t entry;

    if (byte_count >= (1 << $bits(entry.nbytes))) begin
      `uvm_fatal("USB_EP", $sformatf("Byte count %0d does not fit the %0d-bit NBytes field", byte_count, $bits(entry.nbytes)))
    end
    if (buffer_offset[5:0] !== 6'h0 || (buffer_offset >> 6) >= (1 << $bits(entry.buffer_offset))) begin
      `uvm_fatal("USB_EP", $sformatf("Buffer offset 0x%08h is not a 64-byte-aligned address the entry can encode", buffer_offset))
    end
    entry = '0;
    entry.active = active;
    entry.stall = stall;
    entry.nbytes = byte_count;
    entry.buffer_offset = buffer_offset >> 6;
    return entry;
  endfunction

  // Packet-memory byte offset of the buffer an entry points at.
  function logic [31:0] entry_buffer_byte_offset(usb_ep_entry_t entry);
    return 32'(entry.buffer_offset) << 6;
  endfunction

  // Validate complete half-open allocations before comparing any interval ends.
  function void validate_packet_intervals(
    input logic [63:0] starts[], input logic [63:0] sizes[], input string labels[],
    input logic [63:0] memory_bytes, input bit window_enabled = 1'b0,
    input logic [63:0] window_start = 0, input logic [63:0] window_bytes = 0
  );
    if ($isunknown(memory_bytes) || memory_bytes === 0 ||
        starts.size() != sizes.size() || starts.size() != labels.size()) begin
      `uvm_fatal("USB_LENGTH", "Packet-memory interval geometry is invalid")
    end
    if (window_enabled) begin
      if ($isunknown({window_start, window_bytes}) || window_bytes === 0 ||
          window_bytes > memory_bytes || window_start > memory_bytes - window_bytes) begin
        `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Selected local window exceeds packet RAM")
      end
    end
    foreach (starts[index]) begin
      if ($isunknown({starts[index], sizes[index]}) || sizes[index] === 0 ||
          sizes[index] > memory_bytes || starts[index] > memory_bytes - sizes[index]) begin
        `uvm_fatal("USB_LENGTH", $sformatf("%s range [0x%0h,+%0d) exceeds DEV0 SRAM size=%0d",
          labels[index], starts[index], sizes[index], memory_bytes))
      end
      if (window_enabled) begin
        if (sizes[index] > window_bytes || starts[index] < window_start ||
            starts[index] - window_start > window_bytes - sizes[index]) begin
          `uvm_fatal("USB_LOCAL_LAYOUT_CFG", $sformatf("%s range [0x%0h,+%0d) exceeds selected window [0x%0h,+0x%0h)",
            labels[index], starts[index], sizes[index], window_start, window_bytes))
        end
      end
    end
    foreach (starts[index]) begin
      for (int other = index + 1; other < starts.size(); other++) begin
        if (starts[index] < starts[other] + sizes[other] && starts[other] < starts[index] + sizes[index]) begin
          `uvm_fatal("USB_LENGTH", $sformatf("Packet-memory ranges overlap: %s and %s", labels[index], labels[other]))
        end
      end
    end
    if (window_enabled) begin
      foreach (starts[index]) begin
        `uvm_info("USB_LOCAL_LAYOUT", $sformatf("Validated disjoint %s [0x%0h,0x%0h)",
          labels[index], starts[index], starts[index] + sizes[index]), UVM_LOW)
      end
    end
  endfunction

  // Settle the existing raw USB_AXI_X assertion before accepting one frontdoor value.
  task read_packet_layout_register(string label, uvm_reg register_handle, output logic [31:0] observed);
    uvm_report_server server;
    logic [31:0] read_value;
    time timeout;
    realtime deadline;
    bit settled;
    bit reset_seen;

    observed = 'x;
    timeout = transfer_timeout();
    deadline = $realtime + timeout;
    settled = 1'b0;
    reset_seen = 1'b0;
    if (p_sequencer.cfg.bus_vif == null) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": layout read requires the configured bus interface"})
      return;
    end
    if (p_sequencer.cfg.bus_in_reset()) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": layout read requires a known deasserted bus reset"})
      return;
    end
    server = uvm_report_server::get_server();
    if (!(server.get_severity_count(UVM_ERROR) === 0) || !(server.get_severity_count(UVM_FATAL) === 0)) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": layout read requires zero prior UVM errors/fatals"})
      return;
    end
    `uvm_info("USB_LOCAL_LAYOUT", $sformatf("%s: starting frontdoor read and raw USB_AXI_X checkpoint; bound=%0t", label, timeout), UVM_LOW)
    fork
      begin
        fork
          begin
            ral_read32(label, register_handle, read_value);
            `uvm_info("USB_LOCAL_LAYOUT", {label, ": read returned; awaiting bus posedge/negedge for raw checker reporting"}, UVM_LOW)
            // Concurrent assertion actions run after the sampled rising edge.
            p_sequencer.cfg.wait_bus_posedge();
            p_sequencer.cfg.wait_bus_negedge();
            settled = usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin
            #(timeout);
          end
          begin
            wait (p_sequencer.cfg.bus_vif.ARESETn !== 1'b1);
            reset_seen = 1'b1;
          end
        join_any
        disable fork;
      end
    join
    if (reset_seen || p_sequencer.cfg.bus_in_reset()) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": bus reset interrupted layout read/raw-checker checkpoint"})
      return;
    end
    if (!settled) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", $sformatf("%s: frontdoor read/raw-checker checkpoint did not complete before %0t", label, timeout))
      return;
    end
    if (!(server.get_severity_count(UVM_ERROR) === 0) || !(server.get_severity_count(UVM_FATAL) === 0)) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": UVM errors/fatals prohibit layout acceptance after raw USB_AXI_X checkpoint"})
      return;
    end
    observed = read_value;
    `uvm_info("USB_LOCAL_LAYOUT", {label, ": raw-checker checkpoint settled with zero UVM errors/fatals; accepting returned value"}, UVM_LOW)
  endtask

  // Compare full returned words; knownness is enforced by the settled raw checker.
  task check_packet_layout_registers(
    input string label, input logic [31:0] expected_list, input logic [31:0] expected_data,
    output logic [31:0] observed_list, output logic [31:0] observed_data
  );
    if ($isunknown({expected_list, expected_data})) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", {label, ": expected layout values must be known"})
      return;
    end
    `uvm_info("USB_LOCAL_LAYOUT", {label, ": reading actual EPLISTSTART/DATABUFSTART with raw-checker checkpoints"}, UVM_LOW)
    read_packet_layout_register("EPLISTSTART", p_sequencer.reg_model.combo.dev0_csr.EPLISTSTART, observed_list);
    read_packet_layout_register("DATABUFSTART", p_sequencer.reg_model.combo.dev0_csr.DATABUFSTART, observed_data);
    if (!(observed_list === expected_list) || !(observed_data === expected_data)) begin
      `uvm_fatal("USB_LOCAL_LAYOUT", $sformatf("%s layout readback mismatch: list=0x%08h expected=0x%08h data=0x%08h expected=0x%08h",
        label, observed_list, expected_list, observed_data, expected_data))
    end
    `uvm_info("USB_LOCAL_LAYOUT", $sformatf("%s frontdoor layout matched: EPLISTSTART=0x%08h DATABUFSTART=0x%08h",
      label, observed_list, observed_data), UVM_LOW)
  endtask

  // Fail if a packet-memory buffer would overlap the DEV0 endpoint list.
  // Buffer offsets are relative to DATABUFSTART, which the bench keeps at 0.
  function void check_buffer_clear_of_endpoint_list(string label, logic [31:0] buffer_offset, int unsigned byte_count);
    longint unsigned list_start;
    longint unsigned list_end;

    list_start = endpoint_list_base();
    list_end = list_start + p_sequencer.cfg.endpoint_list_bytes();
    if (buffer_offset < list_end && 64'(buffer_offset) + byte_count > list_start) begin
      `uvm_fatal("USB_EP", $sformatf("%s buffer [0x%08h, +%0d) overlaps the endpoint list [0x%08h, 0x%08h)", label, buffer_offset, byte_count, list_start, list_end))
    end
  endfunction

  // Decoded one-line view of an entry for diagnostics.
  function string describe_entry(usb_ep_entry_t entry);
    return $sformatf("0x%08h (active=%0b disabled=%0b stall=%0b nbytes=%0d buffer=0x%03h)", entry, entry.active, entry.disabled, entry.stall, entry.nbytes, entry_buffer_byte_offset(entry));
  endfunction

  // ---------------------------------------------------------------------------
  // Endpoint resolution
  // ---------------------------------------------------------------------------

  // Integration Guide 4.2.2, p37: public Speed is 01 FS, 10 HS.
  // Supplement native continuous PHY checks with an architectural speed check.
  task check_device_speed(string label);
    logic [31:0] command;
    logic [1:0] expected_speed;
    uvm_reg_field speed_field;

    expected_speed = p_sequencer.cfg.speed == USB_SPEED_FULL ? 2'b01 : 2'b10;
    speed_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.Speed;
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if (2'((command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos()) !== expected_speed) begin
      `uvm_fatal("USB_SPEED", $sformatf("%s expected %s; DEVCMDSTAT=0x%08h", label, p_sequencer.cfg.speed.name(), command))
    end
    `uvm_info("USB_SPEED", $sformatf("%s verified live DUT %s", label, p_sequencer.cfg.speed.name()), UVM_LOW)
  endtask

  // Resolve an endpoint by protocol identity through the environment
  // configuration. A sequence never names an anchor or physical index directly.
  function usb_endpoint_cfg get_endpoint(int unsigned ep_number, usb_direction_e direction);
    if (p_sequencer == null || p_sequencer.cfg == null) begin
      `uvm_fatal("USB_EP", "The USB environment configuration is unavailable, so endpoints cannot be resolved")
    end
    return p_sequencer.cfg.get_endpoint(ep_number, direction);
  endfunction

  // ---------------------------------------------------------------------------
  // Endpoint-list access
  // ---------------------------------------------------------------------------

  // For EP0 OUT, buffer_select 1 addresses the SETUP entry; for generic
  // endpoints it addresses the second buffer.
  function logic [31:0] endpoint_entry_address(usb_endpoint_cfg endpoint, int unsigned buffer_select = 0);
    return endpoint_list_base() + endpoint.entry_offset(buffer_select);
  endfunction

  task write_endpoint_entry(usb_endpoint_cfg endpoint, usb_ep_entry_t entry, int unsigned buffer_select = 0);
    write32(device_sram_target(), endpoint_entry_address(endpoint, buffer_select), entry);
  endtask

  task read_endpoint_entry(usb_endpoint_cfg endpoint, output usb_ep_entry_t entry, input int unsigned buffer_select = 0);
    logic [31:0] word;

    read32(device_sram_target(), endpoint_entry_address(endpoint, buffer_select), word);
    entry = word;
  endtask

  // Hand the endpoint to hardware over the given buffer and byte count, and
  // return the entry that was written so a caller can compare against it.
  task arm_endpoint(usb_endpoint_cfg endpoint, int unsigned byte_count, logic [31:0] buffer_offset, output usb_ep_entry_t entry, input int unsigned buffer_select = 0);
    entry = endpoint_entry(1'b1, 1'b0, byte_count, buffer_offset);
    entry.ep_type =
        endpoint.transfer_type == USB_TRANSFER_TYPE_ISOCHRONOUS;
    if (endpoint.transfer_type == USB_TRANSFER_TYPE_INTERRUPT) begin
      entry.ep_type = 1'b1;
      entry.toggle_value = 1'b1;
    end
    write_endpoint_entry(endpoint, entry, buffer_select);
    `uvm_info("USB_EP", $sformatf("Armed %s buffer %0d: entry=%s", endpoint.convert2string(), buffer_select, describe_entry(entry)), UVM_LOW)
  endtask

  // Fill a packet-memory buffer with a repeating sentinel so a later comparison
  // can prove every byte was overwritten by real traffic. Bytes past
  // byte_count in a partial final word are written as zero.
  task fill_endpoint_buffer(logic [31:0] buffer_offset, int unsigned byte_count, logic [31:0] fill_word);
    for (int unsigned offset = 0; offset < byte_count; offset += 4) begin
      write32(device_sram_target(), buffer_offset + offset, fill_word & byte_lane_mask(byte_count - offset));
    end
    `uvm_info("USB_EP", $sformatf("Filled %0d bytes at buffer 0x%03h with 0x%08h", byte_count, buffer_offset, fill_word), UVM_HIGH)
  endtask

  // ---------------------------------------------------------------------------
  // Per-endpoint interrupt and skip control
  // ---------------------------------------------------------------------------

  // INTSTAT places endpoint status at the physical index for every endpoint,
  // but the generated RAL names fields only through EP5IN, so the bit is taken
  // from the endpoint configuration rather than looked up by field name.
  function logic [31:0] endpoint_intstat_mask(usb_endpoint_cfg endpoint);
    return endpoint.csr_bit_mask();
  endfunction

  // Add an endpoint to the enabled interrupt set without disturbing the
  // enables an earlier stage established.
  task enable_endpoint_interrupt(usb_endpoint_cfg endpoint);
    logic [31:0] interrupt_enable_value;
    logic [31:0] endpoint_enable_bit;

    endpoint_enable_bit = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.INTEN.EP_INT_EN, endpoint.csr_bit_mask());
    ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, interrupt_enable_value);
    interrupt_enable_value |= endpoint_enable_bit;
    ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, interrupt_enable_value);
    `uvm_info("USB_EP", $sformatf("Enabled the interrupt for %s: INTEN=0x%08h", endpoint.convert2string(), interrupt_enable_value), UVM_LOW)
  endtask

  // Clear only this endpoint's write-one-to-clear status bit.
  task clear_endpoint_interrupt(usb_endpoint_cfg endpoint);
    ral_write32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, endpoint_intstat_mask(endpoint));
  endtask

  // Ask the DMA to abandon the endpoint's current entry. Hardware owns the
  // request until its writeback completes, so the bit is not expected to read
  // back as written.
  task request_endpoint_skip(usb_endpoint_cfg endpoint);
    logic [31:0] skip_mask;

    skip_mask = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.EPSKIP.SKIP, endpoint.csr_bit_mask());
    ral_write32("EPSKIP", p_sequencer.reg_model.combo.dev0_csr.EPSKIP, skip_mask);
    `uvm_info("USB_EP", $sformatf("Requested a skip for %s: EPSKIP=0x%08h", endpoint.convert2string(), skip_mask), UVM_LOW)
  endtask

  // ---------------------------------------------------------------------------
  // Bounded CSR polling
  // ---------------------------------------------------------------------------

  // Poll one DEV0 CSR (or a supplied endpoint entry) until masked bits reach
  // want_set, reporting progress so a stalled wait is visible in the log long
  // before it times out. A timeout is fatal and reports the last value read,
  // so the failure identifies the condition that was never met rather than a
  // downstream symptom.
  task poll_csr_bits(
    string label,
    uvm_reg register_handle,
    logic [31:0] mask,
    bit want_set,
    time timeout,
    output logic [31:0] final_value,
    input time poll_interval = EP_POLL_INTERVAL,
    input time progress_interval = EP_PROGRESS_REPORT_INTERVAL,
    input usb_endpoint_cfg endpoint = null,
    input int unsigned buffer_select = 0
  );
    realtime poll_deadline;
    realtime next_progress_report;
    bit satisfied;

    satisfied = 1'b0;
    final_value = 32'h0;
    poll_deadline = $realtime + timeout;
    next_progress_report = $realtime + progress_interval;
    `uvm_info("USB_EP", $sformatf("Waiting up to %0t for %s (mask=0x%08h expected=%0b)", timeout, label, mask, want_set), UVM_LOW)

    // Bound reads and pacing as well as loop iterations. The outer process
    // confines cancellation to this poll, not the caller's other activity.
    fork
      begin
        fork
          begin
            while (!satisfied && (usb_time_ps($realtime) < usb_time_ps(poll_deadline))) begin
              if (endpoint == null) begin
                ral_read32(label, register_handle, final_value);
              end else begin
                read32(device_sram_target(), endpoint_entry_address(endpoint, buffer_select), final_value);
              end
              if (usb_time_ps($realtime) >= usb_time_ps(poll_deadline)) break;
              if ((|(final_value & mask)) === want_set) begin
                satisfied = 1'b1;
              end else begin
                if ($realtime >= next_progress_report) begin
                  `uvm_info("USB_EP", $sformatf("Still waiting for %s: value=0x%08h elapsed=%0t", label, final_value, timeout - (poll_deadline - $realtime)), UVM_LOW)
                  next_progress_report = $realtime + progress_interval;
                end
                #(poll_interval);
              end
            end
          end
          begin
            #(timeout);
          end
        join_any
        disable fork;
      end
    join

    if (!satisfied) begin
      `uvm_fatal("USB_EP", $sformatf("%s was not satisfied within %0t; mask=0x%08h expected=%0b last value=0x%08h", label, timeout, mask, want_set, final_value))
    end
  endtask

  // Wait for hardware to retire a skip request by self-clearing the bit.
  task wait_for_endpoint_skip_clear(
    usb_endpoint_cfg endpoint,
    time timeout,
    input time poll_interval = EP_POLL_INTERVAL,
    input time progress_interval = EP_PROGRESS_REPORT_INTERVAL
  );
    logic [31:0] skip_mask;
    logic [31:0] skip_status;

    skip_mask = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.EPSKIP.SKIP, endpoint.csr_bit_mask());
    poll_csr_bits(
      $sformatf("EPSKIP self-clear for %s", endpoint.convert2string()),
      p_sequencer.reg_model.combo.dev0_csr.EPSKIP,
      skip_mask,
      1'b0,
      timeout,
      skip_status,
      poll_interval,
      progress_interval
    );
  endtask

  // Guide 4.2.2.6/.7: skip the endpoint's selected buffer without advancing selection.
  // Return the observed selection and its owned word; no unselected target is requested.
  // Caller excludes traffic that can advance selection, rearms, reset and competing
  // selector/skip writers across this call. timeout bounds each completion poll;
  // interrupt status remains caller-owned. This is not a live-traffic target lock.
  task skip_selected_endpoint_buffer(
    usb_endpoint_cfg endpoint,
    time timeout,
    output usb_ep_entry_t retired_entry,
    output logic buffer_select
  );
    usb_ep_entry_t active_mask;
    logic [31:0] buffer_in_use;
    logic [31:0] skip_status;
    logic [31:0] retired_word;

    retired_entry = 'x;
    buffer_select = 1'bx;
    if (endpoint == null) begin
      `uvm_fatal("USB_EP_SKIP", "Selected-buffer skip requires an endpoint")
      return;
    end
    if (endpoint.ep_number > (USB_DEV0_NBPHYSEP + 1) / 2 || endpoint.physical_index() >= USB_DEV0_NBPHYSEP + 2) begin
      `uvm_fatal("USB_EP_SKIP", $sformatf("%s is outside the supported DEV0 endpoint bank", endpoint.short_name()))
      return;
    end
    `uvm_info("USB_EP_SKIP", $sformatf("Checking selected-buffer skip preconditions for %s", endpoint.short_name()), UVM_LOW)
    ral_read32("EPSKIP", p_sequencer.reg_model.combo.dev0_csr.EPSKIP, skip_status);
    if ((skip_status & ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.EPSKIP.SKIP)) !== 32'b0) begin
      `uvm_fatal("USB_EP_SKIP", $sformatf("Selected-buffer skip requires no pending skip requests; EPSKIP=%08h", skip_status))
      return;
    end
    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, buffer_in_use);
    buffer_select = buffer_in_use[endpoint.physical_index()];
    if (buffer_select !== 1'b0 && buffer_select !== 1'b1) begin
      `uvm_fatal("USB_EP_SKIP", $sformatf("Cannot resolve %s selected buffer; EPINUSE=%08h", endpoint.short_name(), buffer_in_use))
      return;
    end
    read_endpoint_entry(endpoint, retired_entry, buffer_select);
    if (retired_entry.active === 1'b0) begin
      `uvm_info("USB_EP_SKIP", $sformatf("%s selected buffer %0d is already software-owned; no skip issued",
        endpoint.short_name(), buffer_select), UVM_LOW)
      return;
    end
    if (retired_entry.active !== 1'b1) begin
      `uvm_fatal("USB_EP_SKIP", $sformatf("Cannot skip %s with unknown ownership: %s", endpoint.short_name(), describe_entry(retired_entry)))
      return;
    end
    active_mask = '0;
    active_mask.active = 1'b1;
    `uvm_info("USB_EP_SKIP", $sformatf("Requesting endpoint skip for %s selected buffer %0d", endpoint.short_name(), buffer_select), UVM_LOW)
    request_endpoint_skip(endpoint);
    wait_for_endpoint_skip_clear(endpoint, timeout);
    // Request completion alone does not permit rewriting the command/status word.
    poll_csr_bits(
      .label($sformatf("Software ownership of %s selected buffer %0d", endpoint.short_name(), buffer_select)),
      .register_handle(null),
      .mask(active_mask),
      .want_set(1'b0),
      .timeout(timeout),
      .final_value(retired_word),
      .endpoint(endpoint),
      .buffer_select(buffer_select)
    );
    retired_entry = retired_word;
    if (retired_entry.active !== 1'b0) begin
      `uvm_fatal("USB_EP_SKIP", $sformatf("Endpoint skip did not return %s selected buffer %0d to software: %s",
        endpoint.short_name(), buffer_select, describe_entry(retired_entry)))
      return;
    end
    `uvm_info("USB_EP_SKIP", $sformatf("Endpoint skip and software ownership verified for %s selected buffer %0d: %s",
      endpoint.short_name(), buffer_select, describe_entry(retired_entry)), UVM_LOW)
  endtask

  // Wait for an endpoint to report activity, then clear its status so a later
  // wait observes only the next event.
  task wait_for_endpoint_interrupt(
    usb_endpoint_cfg endpoint,
    time timeout,
    input time poll_interval = EP_POLL_INTERVAL,
    input time progress_interval = EP_PROGRESS_REPORT_INTERVAL
  );
    logic [31:0] interrupt_status;

    poll_csr_bits(
      $sformatf("INTSTAT.%s for %s", endpoint.short_name(), endpoint.convert2string()),
      p_sequencer.reg_model.combo.dev0_csr.INTSTAT,
      endpoint_intstat_mask(endpoint),
      1'b1,
      timeout,
      interrupt_status,
      poll_interval,
      progress_interval
    );
    clear_endpoint_interrupt(endpoint);
  endtask

  // Wait for the latest SIE status code in INFO.ERR_CODE.
  task wait_for_sie_error_code(
    logic [3:0] expected_code,
    time timeout,
    string label,
    input time poll_interval = EP_POLL_INTERVAL
  );
    uvm_reg_field error_field;
    logic [31:0] info_value;
    logic [3:0] observed_code;
    realtime poll_deadline;
    bit satisfied;

    error_field = p_sequencer.reg_model.combo.dev0_csr.INFO.ERR_CODE;
    info_value = 32'h0;
    observed_code = 4'hx;
    satisfied = 1'b0;
    poll_deadline = $realtime + timeout;
    `uvm_info("USB_SIE_STATUS", $sformatf("Waiting up to %0t for INFO.ERR_CODE=0x%0h (%s)", timeout, expected_code, label), UVM_LOW)

    fork
      begin
        fork
          begin
            while (!satisfied && (usb_time_ps($realtime) < usb_time_ps(poll_deadline))) begin
              ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info_value);
              if (usb_time_ps($realtime) >= usb_time_ps(poll_deadline)) break;
              observed_code = 4'((info_value & ral_field_mask(error_field)) >> error_field.get_lsb_pos());
              if (observed_code === expected_code) begin
                satisfied = 1'b1;
              end else begin
                #(poll_interval);
              end
            end
          end
          begin
            #(timeout);
          end
        join_any
        disable fork;
      end
    join

    if (!satisfied) begin
      `uvm_fatal(
        "USB_SIE_STATUS",
        $sformatf("INFO.ERR_CODE did not reach 0x%0h within %0t for %s; last=0x%0h", expected_code, timeout, label, observed_code)
      )
    end
    `uvm_info("USB_SIE_STATUS", $sformatf("DUT reported INFO.ERR_CODE=0x%0h for %s", observed_code, label), UVM_LOW)
  endtask

  // Require the endpoint's entry to match an expected word exactly, reporting
  // the decoded fields so a mismatch does not need manual bit extraction.
  task check_endpoint_entry_writeback(usb_endpoint_cfg endpoint, usb_ep_entry_t expected_entry, string check_label, input int unsigned buffer_select = 0);
    usb_ep_entry_t observed_entry;

    read_endpoint_entry(endpoint, observed_entry, buffer_select);
    if (observed_entry !== expected_entry) begin
      `uvm_fatal("USB_EP", $sformatf("%s for %s: observed %s, expected %s", check_label, endpoint.convert2string(), describe_entry(observed_entry), describe_entry(expected_entry)))
    end
  endtask
