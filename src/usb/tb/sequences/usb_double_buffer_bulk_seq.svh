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

// Exchanges two packets in each direction through double-buffered EP1.
// Optional response stress then reuses EP1 with one buffer and multiple items.
//
// Uses native BULK_OUT_TRANSFER/BULK_IN_TRANSFER (transaction/class_svt_usb_transfer.html)
// and supported link/physical checking. Endpoint protocol checks are unsupported
// in this UTMI 4-stack topology and are not credited here.
// Host helpers validate routed responses, completion and payload; this sequence
// checks descriptor writeback and buffer contents. The native IN result records
// the terminating ZLP when aligned_transfer_ends_with_zero_length is enabled.
class usb_double_buffer_bulk_seq extends usb_bulk_transfer_base_seq;
  `uvm_object_utils(usb_double_buffer_bulk_seq)

  localparam int unsigned BUFFER_SELECT_1 = 1;
  localparam int unsigned RESPONSE_STRESS_BYTES = 16;
  localparam int unsigned BUFFER_POINTER_BYTES = 64;
  localparam int unsigned SHORT_PACKET_BYTES = 13;

  int unsigned bytes_per_buffer = `SVT_USB_HS_BULK_MAX_PACKET_SIZE;
  logic [31:0] out_buffer_0 = 32'h0000_0200;
  logic [31:0] out_buffer_1 = 32'h0000_0400;
  logic [31:0] in_buffer_0 = 32'h0000_0600;
  logic [31:0] in_buffer_1 = 32'h0000_0800;
  logic [7:0] out_payload_base = 8'h20;
  logic [7:0] in_payload_base = 8'h80;
  logic [7:0] packet_tag_stride = 8'h31;
  time transfer_timeout = 500us;
  // Zero preserves the original two-buffer scenario; nine exceeds UVM's
  // default response depth within each single active host sequence.
  int unsigned response_stress_count = 0;

  // Preserve the concrete factory type and all legacy public overrides.
  function new(string name = "usb_double_buffer_bulk_seq");
    super.new(name);
  endfunction

  typedef enum {PAIR_OUT, PAIR_IN, RESPONSE_STRESS, FULL_SHORT_OUT, FULL_SHORT_IN} legacy_phase_e;

  // Keep the legacy report namespace while using the shared lifecycle/executor.
  virtual function string report_id();
    return "USB_DOUBLE_BUFFER";
  endfunction

  // Preserve public sizing/placement/timeout policy without length-only admission.
  virtual function void preflight(usb_init_seq init_sequence);
    if (p_sequencer.cfg.speed === USB_SPEED_FULL) begin
      bytes_per_buffer = out_endpoint.max_packet_size;
      if (transfer_timeout < USB_FS_BULK_PAIR_TIMEOUT) transfer_timeout = USB_FS_BULK_PAIR_TIMEOUT;
      `uvm_info("USB_DOUBLE_BUFFER", $sformatf("FS double-buffer profile: bytes=%0d transfer/retirement bound=%0t",
        bytes_per_buffer, transfer_timeout), UVM_LOW)
    end
    if (!(out_endpoint.max_packet_size === bytes_per_buffer) ||
        !(in_endpoint.max_packet_size === bytes_per_buffer)) begin
      `uvm_fatal("USB_DOUBLE_BUFFER", "EP1 IN and OUT maximum packet sizes must match bytes_per_buffer")
    end
    check_buffer_clear_of_endpoint_list("Double-buffer OUT0", out_buffer_0, bytes_per_buffer);
    check_buffer_clear_of_endpoint_list("Double-buffer OUT1", out_buffer_1, bytes_per_buffer);
    check_buffer_clear_of_endpoint_list("Double-buffer IN0", in_buffer_0, bytes_per_buffer);
    check_buffer_clear_of_endpoint_list("Double-buffer IN1", in_buffer_1, bytes_per_buffer);

    if (!(response_stress_count === 0) && response_stress_count <= 8) begin
      `uvm_fatal("USB_BULK_RESPONSE_STRESS", "Response stress requires at least nine transfers per active sequence")
    end
  endfunction

  // Program the original double-buffer session before the base enables interrupts.
  virtual task configure_session();
    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG,
                out_endpoint.csr_bit_mask() | in_endpoint.csr_bit_mask());
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, 32'h0);
  endtask

  // Describe legacy/stress and upstream FS full/short through the same executor.
  local function bulk_op_t legacy_op(usb_endpoint_cfg endpoint, legacy_phase_e phase);
    bulk_op_t request;
    bulk_buffer_t buffer;
    bit in_direction;
    bit full_short;
    logic [31:0] first_address;
    usb_packet_scope_e check_scope;
    string label;

    in_direction = endpoint.direction === USB_DIRECTION_IN;
    full_short = phase inside {FULL_SHORT_OUT, FULL_SHORT_IN};
    first_address = in_direction ? in_buffer_0 : out_buffer_0;
    check_scope = full_short ? USB_PACKET_GUARDED : (in_direction ? USB_PACKET_HOST_CHECKED : USB_PACKET_PAYLOAD_ONLY);
    label = full_short ? $sformatf("Full/%0d bulk ", SHORT_PACKET_BYTES) :
            (phase === RESPONSE_STRESS ? "Response-stress bulk " : "Double-buffer bulk ");
    label = {label, in_direction ? "IN" : "OUT"};
    request = make_op(endpoint, phase === RESPONSE_STRESS ? RESPONSE_STRESS_BYTES :
                      (full_short ? bytes_per_buffer + SHORT_PACKET_BYTES : 2 * bytes_per_buffer), label, transfer_timeout);
    request.payload_base = in_direction ? in_payload_base : out_payload_base;
    request.packet_bytes = bytes_per_buffer;
    request.packet_stride = packet_tag_stride;
    request.service_tag = phase;
    if (p_sequencer.cfg.speed === USB_SPEED_FULL || full_short) request.host_timeout = transfer_timeout;
    if (phase === RESPONSE_STRESS) begin
      request.transfer_count = response_stress_count;
      buffer = make_buffer(first_address, in_direction ? bytes_per_buffer : RESPONSE_STRESS_BYTES,
                           RESPONSE_STRESS_BYTES, RESPONSE_STRESS_BYTES, check_scope);
      // The original IN stress initializes a full MPS buffer once, not every rearm.
      if (in_direction) buffer.initial_bytes = bytes_per_buffer;
      request.buffers.push_back(buffer);
    end else begin
      request.expect_zlp = phase === PAIR_IN;
      request.buffers.push_back(make_buffer(first_address, bytes_per_buffer, bytes_per_buffer, bytes_per_buffer, check_scope));
      request.buffers.push_back(make_buffer(in_direction ? in_buffer_1 : out_buffer_1, bytes_per_buffer,
        full_short && in_direction ? SHORT_PACKET_BYTES : bytes_per_buffer,
        full_short ? SHORT_PACKET_BYTES : bytes_per_buffer, check_scope, BUFFER_SELECT_1, bytes_per_buffer));
    end
    return request;
  endfunction

  // Concurrent policy only; every retirement/payload/IRQ/rearm uses base primitives.
  virtual task service_active(input bulk_op_t request, ref bulk_check_state_t state);
    case (request.service_tag)
      PAIR_IN: begin
        verify_buffers(request, state);
        arm_terminating_zlp(request, state);
      end
      RESPONSE_STRESS: begin
        for (int unsigned index = 0; index < request.transfer_count; index++) begin
          check_operation_interrupt(request, state);
          verify_buffers(request, state);
          `uvm_info("USB_BULK_RESPONSE_STRESS", $sformatf("%s retired transfer %0d/%0d",
            request.endpoint.short_name(), index + 1, request.transfer_count), UVM_LOW)
          if (index + 1 < request.transfer_count) begin
            prime_buffers(request, state, request.endpoint.direction === USB_DIRECTION_OUT);
          end
        end
      end
      default: begin end
    endcase
  endtask

  // Preserve pair selectors, including buffer zero after the FS full/short pair.
  virtual task check_selector(input bulk_op_t request, input bulk_check_state_t state);
    logic [31:0] observed;
    logic [31:0] expected;

    if (request.service_tag === RESPONSE_STRESS) return;
    expected = request.service_tag === PAIR_IN ? request.endpoint.csr_bit_mask() : 0;
    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, observed);
    if (!((observed & request.endpoint.csr_bit_mask()) === expected)) begin
      `uvm_fatal("USB_DOUBLE_BUFFER", $sformatf("EPINUSE for %s mismatch after checked pair: EPINUSE=0x%08h",
        request.endpoint.short_name(), observed))
    end
  endtask

  // Retain upstream full/short admission; checking and native driving stay shared.
  task run_full_short_pair(usb_endpoint_cfg endpoint);
    usb_ep_entry_t entry_0;
    usb_ep_entry_t entry_1;
    bulk_check_state_t state;
    bit in_direction;

    in_direction = endpoint.direction === USB_DIRECTION_IN;
    `uvm_info("USB_DOUBLE_BUFFER", $sformatf("Starting full/%0d bulk %s: full_bytes=%0d total_bytes=%0d timeout=%0t; checking ownership",
      SHORT_PACKET_BYTES, in_direction ? "IN" : "OUT", bytes_per_buffer, bytes_per_buffer + SHORT_PACKET_BYTES, transfer_timeout), UVM_LOW)
    if (SHORT_PACKET_BYTES >= bytes_per_buffer) `uvm_fatal("USB_DOUBLE_BUFFER", "Short packet must be smaller than the full buffer")
    read_endpoint_entry(endpoint, entry_0);
    read_endpoint_entry(endpoint, entry_1, BUFFER_SELECT_1);
    if (!(entry_0.active === 1'b0) || !(entry_1.active === 1'b0) ||
        !(entry_0.disabled === 1'b0) || !(entry_1.disabled === 1'b0)) begin
      `uvm_fatal("USB_DOUBLE_BUFFER", $sformatf("Full/short requires enabled software-owned buffers: buffer0=%s buffer1=%s",
        describe_entry(entry_0), describe_entry(entry_1)))
    end
    // Both prior directions are idle before changing the next-buffer selection.
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, 32'h0);
    execute_op(legacy_op(endpoint, in_direction ? FULL_SHORT_IN : FULL_SHORT_OUT), state);
    `uvm_info("USB_DOUBLE_BUFFER", $sformatf("Full/%0d bulk %s complete: buffers/guards/selection verified, short residual=%0d",
      SHORT_PACKET_BYTES, in_direction ? "IN" : "OUT", in_direction ? 0 : bytes_per_buffer - SHORT_PACKET_BYTES), UVM_LOW)
  endtask

  // Emit operations; retain FS full/short before switching to single-buffer stress.
  virtual task run_scenario();
    bulk_check_state_t state;

    execute_op(legacy_op(out_endpoint, PAIR_OUT), state);
    execute_op(legacy_op(in_endpoint, PAIR_IN), state);
    ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, 32'h0);
    if (p_sequencer.cfg.speed === USB_SPEED_FULL) begin
      run_full_short_pair(out_endpoint);
      run_full_short_pair(in_endpoint);
    end
    ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, 32'h0);

    if (!(response_stress_count === 0)) begin
      `uvm_info("USB_BULK_RESPONSE_STRESS", $sformatf("Starting same-sequence response stress: transfers/direction=%0d bytes=%0d",
        response_stress_count, RESPONSE_STRESS_BYTES), UVM_LOW)
      execute_op(legacy_op(out_endpoint, RESPONSE_STRESS), state);
      execute_op(legacy_op(in_endpoint, RESPONSE_STRESS), state);
      `uvm_info("USB_BULK_RESPONSE_STRESS", $sformatf("Same-sequence response stress complete: OUT=%0d IN=%0d routed responses checked",
        response_stress_count, response_stress_count), UVM_LOW)
    end
  endtask

  // Logical transfers/responses are not two-buffer or ZLP retirement counts.
  virtual function void check_totals();
    int unsigned full_short_ops;

    full_short_ops = p_sequencer.cfg.speed === USB_SPEED_FULL ? 2 : 0;
    if (!(host_completions === 2 + full_short_ops + 2 * response_stress_count) || !(routed_responses === host_completions) ||
        !(checked_cases === host_completions) || !(data_buffer_checks === 4 + 2 * full_short_ops + 2 * response_stress_count) ||
        !(zlp_buffer_checks === 1) || !(executed_ops === full_short_ops + (response_stress_count === 0 ? 2 : 4))) begin
      `uvm_fatal("USB_DOUBLE_BUFFER", "Legacy transfer/response/data-entry/ZLP totals incomplete")
    end
  endfunction

  // Base completion is already true here; retain the legacy scenario milestone.
  virtual function void report_completion();
    super.report_completion();
    `uvm_info("USB_DOUBLE_BUFFER", "Double-buffer bulk IN and OUT scenario completed with both buffers verified", UVM_LOW)
  endfunction
endclass
