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

// Owns bulk session lifetime and checked execution. Concrete scenarios supply
// operations/service policy; this abstract class is never factory-constructed.
virtual class usb_bulk_transfer_base_seq extends usb_packet_buffer_seq;
  typedef struct {
    logic [31:0] address;
    int unsigned capacity;
    int unsigned initial_bytes;
    int unsigned armed_bytes;
    int unsigned consumed_bytes;
    int unsigned buffer_select;
    int unsigned stream_offset;
    usb_packet_scope_e check_scope;
  } bulk_buffer_t;

  typedef struct {
    usb_endpoint_cfg endpoint;
    bit [6:0] device_address;
    int unsigned bytes;
    logic [7:0] payload_base;
    int unsigned packet_bytes;
    logic [7:0] packet_stride;
    int unsigned transfer_count;
    bit expect_zlp;
    bit standalone_zero;
    bit exact_count_no_zlp;
    bit require_handle_match;
    time host_timeout;
    time retirement_timeout;
    string label;
    int unsigned service_tag;
    bulk_buffer_t buffers[$];
  } bulk_op_t;

  typedef struct {
    usb_ep_entry_t armed;
    bit retired;
    bit verified;
  } bulk_slot_state_t;

  typedef struct {
    bulk_slot_state_t slots[$];
    // Provisional DUT checks; global success is credited only after native join.
    int unsigned data_checks;
    int unsigned interrupt_checks;
    int unsigned zlp_checks;
    bit zlp_pending;
    usb_ep_entry_t zlp_armed;
  } bulk_check_state_t;

  typedef struct {
    bit completed;
    int unsigned transfers;
    int unsigned responses;
  } bulk_native_result_t;

  protected usb_endpoint_cfg out_endpoint;
  protected usb_endpoint_cfg in_endpoint;
  protected usb_bulk_out_host_seq out_host_sequence;
  protected usb_bulk_in_host_seq in_host_sequence;
  protected time default_out_host_timeout;
  protected time default_in_host_timeout;
  protected bit default_out_handle_match;
  protected bit default_in_handle_match;
  protected bit operation_active;
  int unsigned host_completions;
  int unsigned routed_responses;
  int unsigned checked_cases;
  int unsigned data_buffer_checks;
  int unsigned zlp_buffer_checks;
  int unsigned executed_ops;
  bit completed;
  // Optional joined enumeration context supports an explicitly quiesced continuation without another protocol bringup.
  usb_init_seq initialized_context;

  // Only concrete factory-created leaves invoke this constructor through super.
  function new(string name = "usb_bulk_transfer_base_seq");
    super.new(name);
  endfunction

  // Override labels without introducing a second lifecycle or executor.
  virtual function string report_id();
    return "USB_BULK_FLOW";
  endfunction

  // Scenario-specific admission before any initialization or DMA ownership transfer.
  virtual function void preflight(usb_init_seq init_sequence);
  endfunction

  // Apply the scenario's architectural single/double-buffer session policy.
  virtual task configure_session();
  endtask

  // Concrete leaves emit operations; neither leaf overrides body().
  pure virtual task run_scenario();

  // Concrete totals retain their own logical-transfer versus buffer-check units.
  pure virtual function void check_totals();

  // Only this branch may mutate check state while the native host is running.
  virtual task service_active(input bulk_op_t request, ref bulk_check_state_t state);
  endtask

  // Optional post-operation architectural selector check before credit is committed.
  virtual task check_selector(input bulk_op_t request, input bulk_check_state_t state);
  endtask

  // Keep scenario cleanup separate; legacy does not inherit length-only disabling.
  virtual task cleanup_session();
  endtask

  // Report success only after totals, cleanup and the common completion assignment.
  virtual function void report_completion();
    `uvm_info("USB_BULK_FLOW", $sformatf("Session complete: operations=%0d host=%0d responses=%0d checked_transfers=%0d data_entries=%0d ZLP_entries=%0d",
      executed_ops, host_completions, routed_responses, checked_cases, data_buffer_checks, zlp_buffer_checks), UVM_LOW)
  endfunction

  // Initialize every request field, including policies previously set on reused hosts.
  function bulk_op_t make_op(usb_endpoint_cfg endpoint, int unsigned bytes, string label, time retirement_timeout);
    bulk_op_t request;

    request.endpoint = endpoint;
    request.device_address = p_sequencer.cfg.device_address;
    request.bytes = bytes;
    request.payload_base = 0;
    request.packet_bytes = endpoint.max_packet_size;
    request.packet_stride = 8'h01;
    request.transfer_count = 1;
    request.expect_zlp = 1'b0;
    request.standalone_zero = 1'b0;
    request.exact_count_no_zlp = 1'b0;
    request.require_handle_match = endpoint.direction === USB_DIRECTION_IN ? default_in_handle_match : default_out_handle_match;
    request.host_timeout = endpoint.direction === USB_DIRECTION_IN ? default_in_host_timeout : default_out_host_timeout;
    request.retirement_timeout = retirement_timeout;
    request.label = label;
    request.service_tag = 0;
    request.buffers.delete();
    return request;
  endfunction

  // Describe a buffer without storing mutable command/check state in the request.
  function bulk_buffer_t make_buffer(logic [31:0] address, int unsigned capacity, int unsigned armed_bytes,
                                    int unsigned consumed_bytes, usb_packet_scope_e check_scope,
                                    int unsigned buffer_select = 0, int unsigned stream_offset = 0);
    bulk_buffer_t buffer;

    buffer.address = address;
    buffer.capacity = capacity;
    buffer.initial_bytes = consumed_bytes;
    buffer.armed_bytes = armed_bytes;
    buffer.consumed_bytes = consumed_bytes;
    buffer.buffer_select = buffer_select;
    buffer.stream_offset = stream_offset;
    buffer.check_scope = check_scope;
    return buffer;
  endfunction

  // Clear status BEFORE arming: a still-active stress host may immediately reuse it.
  task prime_buffers(input bulk_op_t request, ref bulk_check_state_t state, input bit prepare_memory = 1'b1);
    usb_ep_entry_t previous;
    bulk_slot_state_t slot;

    state.slots.delete();
    foreach (request.buffers[index]) begin
      read_endpoint_entry(request.endpoint, previous, request.buffers[index].buffer_select);
      if (!(previous.active === 1'b0)) `uvm_fatal(report_id(), "Cannot prepare or rearm a hardware-owned bulk buffer")
      if (prepare_memory) begin
        prepare_packet_region(request.buffers[index].address, request.buffers[index].capacity, request.buffers[index].initial_bytes,
          request.payload_base, request.endpoint.direction === USB_DIRECTION_IN, request.buffers[index].check_scope,
          request.packet_bytes, request.packet_stride, request.buffers[index].stream_offset);
      end
    end
    clear_endpoint_interrupt(request.endpoint);
    foreach (request.buffers[index]) begin
      arm_endpoint(request.endpoint, request.buffers[index].armed_bytes, request.buffers[index].address,
                   slot.armed, request.buffers[index].buffer_select);
      slot.retired = 1'b0;
      slot.verified = 1'b0;
      state.slots.push_back(slot);
    end
  endtask

  // One interrupt window is distinct from the native host and SRAM retirement bounds.
  task check_operation_interrupt(input bulk_op_t request, ref bulk_check_state_t state);
    wait_for_endpoint_interrupt(request.endpoint, request.retirement_timeout);
    state.interrupt_checks++;
  endtask

  // First retire all pending slots under ONE deadline, then compare their declared
  // memory scopes. Only this shared path credits a data-entry verification.
  task verify_buffers(input bulk_op_t request, ref bulk_check_state_t state);
    realtime deadline;

    deadline = $realtime + request.retirement_timeout;
    foreach (request.buffers[index]) begin
      if (!state.slots[index].retired) begin
        check_packet_retired_until(request.endpoint, state.slots[index].armed, request.buffers[index].consumed_bytes,
          deadline, request.label, request.buffers[index].buffer_select);
        state.slots[index].retired = 1'b1;
      end
    end
    foreach (request.buffers[index]) begin
      if (!state.slots[index].verified) begin
        check_packet_region(request.buffers[index].address, request.buffers[index].capacity, request.buffers[index].consumed_bytes,
          request.payload_base, request.endpoint.direction === USB_DIRECTION_IN, request.label, request.buffers[index].check_scope,
          request.packet_bytes, request.packet_stride, request.buffers[index].stream_offset);
        state.slots[index].verified = 1'b1;
        state.data_checks++;
      end
    end
  endtask

  // Data verification is recorded before buffer zero is overwritten for the ZLP.
  task arm_terminating_zlp(input bulk_op_t request, ref bulk_check_state_t state);
    if (!request.expect_zlp || !(request.endpoint.direction === USB_DIRECTION_IN) ||
        !(state.slots.size() === request.buffers.size())) begin
      `uvm_fatal(report_id(), "Terminating ZLP requires the described IN data slots and termination policy")
    end
    foreach (state.slots[index]) begin
      if (!state.slots[index].verified) `uvm_fatal(report_id(), "ZLP rearm preceded data-entry verification")
    end
    clear_endpoint_interrupt(request.endpoint);
    arm_endpoint(request.endpoint, 0, request.buffers[0].address, state.zlp_armed, request.buffers[0].buffer_select);
    state.zlp_pending = 1'b1;
    `uvm_info(report_id(), $sformatf("Re-armed IN buffer %0d with a terminating ZLP: %s address=0x%08h verified_data_entries=%0d",
      request.buffers[0].buffer_select, request.endpoint.short_name(), request.buffers[0].address, state.data_checks), UVM_LOW)
  endtask

  // Reset ALL native request knobs each start. The helpers keep their native
  // submission/response/watch deadlines and are reused once per direction.
  task run_native(input bulk_op_t request, output bulk_native_result_t result);
    if (request.endpoint.direction === USB_DIRECTION_IN) begin
      in_host_sequence.target_endpoint = request.endpoint;
      in_host_sequence.device_address = request.device_address;
      in_host_sequence.payload_byte_count = request.bytes;
      in_host_sequence.payload_base = request.payload_base;
      in_host_sequence.payload_packet_bytes = request.packet_bytes;
      in_host_sequence.payload_packet_stride = request.packet_stride;
      in_host_sequence.transfer_count = request.transfer_count;
      in_host_sequence.expect_zero_length_termination = request.expect_zlp;
      in_host_sequence.standalone_zero = request.standalone_zero;
      in_host_sequence.exact_count_no_zlp = request.exact_count_no_zlp;
      in_host_sequence.bulk_transfer_timeout = request.host_timeout;
      in_host_sequence.transfer_label = request.label;
      in_host_sequence.require_transfer_handle_match = request.require_handle_match;
      in_host_sequence.start(p_sequencer.host_sequencer);
      result.completed = in_host_sequence.completed;
      result.transfers = in_host_sequence.completed_transfer_count;
      result.responses = in_host_sequence.routed_response_count;
    end else begin
      out_host_sequence.target_endpoint = request.endpoint;
      out_host_sequence.device_address = request.device_address;
      out_host_sequence.payload_byte_count = request.bytes;
      out_host_sequence.standalone_zero = request.standalone_zero;
      out_host_sequence.payload_base = request.payload_base;
      out_host_sequence.payload_packet_bytes = request.packet_bytes;
      out_host_sequence.payload_packet_stride = request.packet_stride;
      out_host_sequence.transfer_count = request.transfer_count;
      out_host_sequence.bulk_transfer_timeout = request.host_timeout;
      out_host_sequence.transfer_label = request.label;
      out_host_sequence.require_transfer_handle_match = request.require_handle_match;
      out_host_sequence.start(p_sequencer.host_sequencer);
      result.completed = out_host_sequence.completed;
      result.transfers = out_host_sequence.completed_transfer_count;
      result.responses = out_host_sequence.routed_response_count;
    end
  endtask

  // Own the only checked bulk execution path. Request copies are read-only by
  // discipline; the service branch alone mutates state until both branches join.
  task execute_op(input bulk_op_t request, output bulk_check_state_t state);
    bulk_native_result_t result;
    int unsigned consumed;
    int unsigned expected_data_checks;

    if (request.endpoint === null || (request.bytes === 0 && !request.standalone_zero) || request.transfer_count === 0 ||
        request.host_timeout === 0 || request.retirement_timeout === 0 || request.buffers.size() === 0) begin
      `uvm_fatal(report_id(), "Bulk operation requires an endpoint, nonzero payload/count/bounds and described buffers")
    end
    if (request.standalone_zero && (!(request.bytes === 0) || !(request.transfer_count === 1) ||
        request.expect_zlp || request.exact_count_no_zlp || !(request.endpoint.transfer_type === USB_TRANSFER_TYPE_BULK))) begin
      `uvm_fatal(report_id(), "Standalone zero requires one real bulk DATA/response/retirement and no trailing-ZLP policy")
    end
    if ($isunknown({request.payload_base, request.packet_stride, request.host_timeout, request.retirement_timeout})) begin
      `uvm_fatal(report_id(), "Bulk payload policy and deadlines must be known")
    end
    if (operation_active) `uvm_fatal(report_id(), "One native bulk operation at a time is required")
    consumed = 0;
    foreach (request.buffers[index]) begin
      if (request.buffers[index].initial_bytes > request.buffers[index].capacity ||
          request.buffers[index].consumed_bytes > request.buffers[index].armed_bytes ||
          request.buffers[index].armed_bytes > request.buffers[index].capacity) begin
        `uvm_fatal(report_id(), "Bulk operation exceeds its described buffer capacity")
      end
      consumed += request.buffers[index].consumed_bytes;
    end
    if (!(consumed === request.bytes)) `uvm_fatal(report_id(), "Described data buffers do not match one native transfer payload")
    state.slots.delete();
    state.data_checks = 0;
    state.interrupt_checks = 0;
    state.zlp_checks = 0;
    state.zlp_pending = 1'b0;
    state.zlp_armed = '0;
    expected_data_checks = request.buffers.size() * request.transfer_count;
    operation_active = 1'b1;
    `uvm_info("USB_BULK_FLOW", $sformatf("Executing %s: transfers=%0d bytes/transfer=%0d buffers=%0d host_bound=%0t retirement_bound=%0t",
      request.label, request.transfer_count, request.bytes, request.buffers.size(), request.host_timeout, request.retirement_timeout), UVM_LOW)
    prime_buffers(request, state);
    fork
      run_native(request, result);
      service_active(request, state);
    join
    if (!(result.completed === 1'b1) || !(result.transfers === request.transfer_count) || !(result.responses === request.transfer_count)) begin
      `uvm_fatal(report_id(), "Native bulk completion/response count mismatch")
    end
    if (state.zlp_pending) begin
      check_operation_interrupt(request, state);
      check_packet_retired_until(request.endpoint, state.zlp_armed, 0, $realtime + request.retirement_timeout,
                                {request.label, " terminating ZLP"}, request.buffers[0].buffer_select);
      state.zlp_pending = 1'b0;
      state.zlp_checks++;
    end else if (state.data_checks < expected_data_checks) begin
      check_operation_interrupt(request, state);
      verify_buffers(request, state);
    end
    if (!(state.data_checks === expected_data_checks) || !(state.interrupt_checks === request.transfer_count) ||
        !(state.zlp_checks === (request.expect_zlp ? request.transfer_count : 0)) ||
        !(state.slots.size() === request.buffers.size()) || state.zlp_pending) begin
      `uvm_fatal(report_id(), "Bulk data-entry/interrupt/ZLP verification totals incomplete")
    end
    foreach (state.slots[index]) begin
      if (!state.slots[index].retired || !state.slots[index].verified) begin
        `uvm_fatal(report_id(), "Bulk operation left an unchecked current data slot")
      end
    end
    check_selector(request, state);
    host_completions += result.transfers;
    routed_responses += result.responses;
    checked_cases += request.transfer_count;
    data_buffer_checks += state.data_checks;
    zlp_buffer_checks += state.zlp_checks;
    executed_ops++;
    operation_active = 1'b0;
    `uvm_info("USB_BULK_FLOW", $sformatf("%s checked: host=%0d responses=%0d data_entries=%0d ZLP_entries=%0d",
      request.label, result.transfers, result.responses, state.data_checks, state.zlp_checks), UVM_LOW)
  endtask

  // Sole session lifecycle for every concrete bulk scenario.
  virtual task body();
    usb_init_seq init_sequence;

    completed = 1'b0;
    host_completions = 0;
    routed_responses = 0;
    checked_cases = 0;
    data_buffer_checks = 0;
    zlp_buffer_checks = 0;
    executed_ops = 0;
    operation_active = 1'b0;
    `uvm_info("USB_BULK_FLOW", {get_type_name(), " starting common bulk session; resolving endpoints and enumeration"}, UVM_LOW)
    out_endpoint = get_endpoint(1, USB_DIRECTION_OUT);
    in_endpoint = get_endpoint(1, USB_DIRECTION_IN);
    init_sequence = initialized_context;
    if (init_sequence == null) init_sequence = usb_init_seq::type_id::create("init_sequence");
    preflight(init_sequence);
    if (initialized_context == null) init_sequence.start(m_sequencer, this);
    else if (p_sequencer.cfg.address_epochs == null || !(initialized_context.completed === 1'b1))
      `uvm_fatal("USB_BULK_FLOW", "Continuation requires a completed enumeration and the enabled quiescent epoch contract")
    if (!(init_sequence.completed === 1'b1)) `uvm_fatal(report_id(), "Enumeration incomplete")
    if (p_sequencer.cfg.address_epochs != null) initialized_context = init_sequence;
    out_host_sequence = usb_bulk_out_host_seq::type_id::create("out_host_sequence");
    in_host_sequence = usb_bulk_in_host_seq::type_id::create("in_host_sequence");
    default_out_host_timeout = out_host_sequence.bulk_transfer_timeout;
    default_in_host_timeout = in_host_sequence.bulk_transfer_timeout;
    default_out_handle_match = out_host_sequence.require_transfer_handle_match;
    default_in_handle_match = in_host_sequence.require_transfer_handle_match;
    configure_session();
    enable_endpoint_interrupt(out_endpoint);
    enable_endpoint_interrupt(in_endpoint);
    `uvm_info("USB_BULK_FLOW", "Enumeration/session policy ready; starting scenario operations", UVM_LOW)
    run_scenario();
    if (operation_active) `uvm_fatal(report_id(), "Scenario returned with an active bulk operation")
    check_totals();
    cleanup_session();
    completed = 1'b1;
    report_completion();
  endtask
endclass
