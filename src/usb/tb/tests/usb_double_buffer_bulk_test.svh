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

// Retains legacy two-buffer/stress tests and offers an opt-in bulk length profile.
class usb_double_buffer_bulk_test extends usb_base_test;
  `uvm_component_utils(usb_double_buffer_bulk_test)

  int unsigned response_stress_count = 0;
  string bulk_mode = "DOUBLE_BUFFER";
  bit length_random_mode = 1'b0;
  int unsigned random_iterations = usb_transfer_length_seq::DEFAULT_RANDOM_ITERATIONS;
  bit sparse_upper = 1'b0;
  bit standalone_zero = 1'b0;
  usb_env_cfg::local_placement_policy_t local_placement = '0;

  // Require one exact selector, including explicit zero; never use partial numeric parsing.
  function void parse_local_placement();
    uvm_cmdline_processor command_line;
    string arguments[$];

    command_line = uvm_cmdline_processor::get_inst();
    void'(command_line.get_arg_matches("+usb_bulk_local_origin", arguments));
    if (arguments.size() === 0) return;
    if (!(arguments.size() === 1)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Duplicate usb_bulk_local_origin arguments")
    local_placement.enabled = 1'b1;
    case (arguments[0])
      "+usb_bulk_local_origin=0": local_placement.index = 0;
      "+usb_bulk_local_origin=1": local_placement.index = 1;
      "+usb_bulk_local_origin=2": local_placement.index = 2;
      default: `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "usb_bulk_local_origin requires exactly 0, 1 or 2")
    endcase
    if (!length_random_mode) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement requires LENGTH_RANDOM mode")
    if (sparse_upper) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement is incompatible with sparse upper allocation 16896")
  endfunction

  // Preserve the legacy HS budget unless the new mode is explicitly selected.
  function new(string name = "usb_double_buffer_bulk_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 3ms;
  endfunction

  // Require the single DEV0 hub_bypass fixture.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_hub_bypass();
    requirements.require_active_devices(2'b01, 2'b01);
  endfunction

  // Parse a positive decimal count without truncation or accepting partial text.
  function int unsigned parse_random_iterations(string text);
    int unsigned value;

    value = 0;
    if (text.len() === 0) `uvm_fatal("USB_BULK_MODE", "Random iteration count cannot be empty")
    for (int index = 0; index < text.len(); index++) begin
      if (!(text.getc(index) inside {[8'h30:8'h39]})) begin
        `uvm_fatal("USB_BULK_MODE", "Random iterations must be decimal digits in [1,256]")
        return 0;
      end
      value = 10 * value + (text.getc(index) - 8'h30);
      if (value > usb_transfer_length_seq::MAX_RANDOM_ITERATIONS) begin
        `uvm_fatal("USB_BULK_MODE", "Random iterations must be in [1,256]")
        return 0;
      end
    end
    if (value === 0) `uvm_fatal("USB_BULK_MODE", "Random iterations must be in [1,256]")
    return value;
  endfunction

  // Resolve mode/count and legacy response stress before base configuration/timeouts.
  virtual function void build_phase(uvm_phase phase);
    string iteration_text;
    string upper_text;
    string zero_arguments[$];
    uvm_cmdline_processor clp;

    if ($test$plusargs("usb_bulk_mode") && !$value$plusargs("usb_bulk_mode=%s", bulk_mode)) begin
      `uvm_fatal("USB_BULK_MODE", "usb_bulk_mode requires DOUBLE_BUFFER or LENGTH_RANDOM")
    end
    case (bulk_mode)
      "DOUBLE_BUFFER": length_random_mode = 1'b0;
      "LENGTH_RANDOM": length_random_mode = 1'b1;
      default: `uvm_fatal("USB_BULK_MODE", $sformatf("Unknown usb_bulk_mode '%s'", bulk_mode))
    endcase
    if ($test$plusargs("usb_bulk_length_random_iterations")) begin
      if (!length_random_mode) `uvm_fatal("USB_BULK_MODE", "Random iteration knob requires LENGTH_RANDOM mode")
      if (!$value$plusargs("usb_bulk_length_random_iterations=%s", iteration_text)) begin
        `uvm_fatal("USB_BULK_MODE", "Random iteration knob requires a decimal count in [1,256]")
      end
      random_iterations = parse_random_iterations(iteration_text);
    end
    if ($test$plusargs("usb_bulk_length_sparse_upper")) begin
      if (!length_random_mode) `uvm_fatal("USB_BULK_MODE", "Sparse upper knob requires LENGTH_RANDOM mode")
      if (!$value$plusargs("usb_bulk_length_sparse_upper=%s", upper_text)) begin
        `uvm_fatal("USB_BULK_MODE", "Sparse upper knob requires exactly 0 or 1")
      end
      case (upper_text)
        "0": sparse_upper = 1'b0;
        "1": sparse_upper = 1'b1;
        default: `uvm_fatal("USB_BULK_MODE", "Sparse upper knob requires exactly 0 or 1")
      endcase
    end
    clp = uvm_cmdline_processor::get_inst();
    void'(clp.get_arg_matches("/^\\+usb_bulk_length_standalone_zero($|=)/", zero_arguments));
    if (zero_arguments.size() != 0) begin
      if (!length_random_mode || zero_arguments.size() != 1)
        `uvm_fatal("USB_BULK_MODE", "Standalone-zero selector requires LENGTH_RANDOM and one exact value")
      case (zero_arguments[0])
        "+usb_bulk_length_standalone_zero=0": standalone_zero = 1'b0;
        "+usb_bulk_length_standalone_zero=1": standalone_zero = 1'b1;
        default: `uvm_fatal("USB_BULK_MODE", "Standalone-zero selector requires exactly0 or1")
      endcase
    end
    parse_local_placement();
    if (local_placement.enabled && $test$plusargs("usb_bulk_response_stress_count")) begin
      `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement cannot be combined with response stress")
    end
    if ($value$plusargs("usb_bulk_response_stress_count=%d", response_stress_count)) begin
      if (response_stress_count < 9 || response_stress_count > 64) begin
        `uvm_fatal("USB_BULK_RESPONSE_STRESS", "usb_bulk_response_stress_count must be in [9,64]")
      end
      test_timeout *= response_stress_count;
    end
    if (length_random_mode && !(response_stress_count === 0)) begin
      `uvm_fatal("USB_BULK_MODE", "Response stress cannot be combined with LENGTH_RANDOM")
    end
    super.build_phase(phase);
    `uvm_info("USB_BULK_RESPONSE_STRESS",
              $sformatf("Configured extra transfers per active bulk sequence: %0d; whole-test timeout=%0t",
                        response_stress_count, test_timeout), UVM_LOW)
    if (length_random_mode) begin
      `uvm_info("USB_BULK_MODE", $sformatf("LENGTH_RANDOM policy v1: directed=%0d random=%0d total=%0d speed=%s timeout=%0t sparse_upper=%0b",
        usb_transfer_length_seq::TRANSFER_CASE_COUNT, random_iterations,
        usb_transfer_length_seq::TRANSFER_CASE_COUNT + random_iterations + (standalone_zero ? 2 : 0) +
        (sparse_upper ? usb_transfer_length_seq::UPPER_TRANSFER_CASE_COUNT : 0), env_cfg.speed.name(), test_timeout, sparse_upper), UVM_LOW)
    end
  endfunction

  // Cover bounded host/interrupt/retirement waits AND full SRAM setup/readback.
  function time length_profile_timeout(usb_env_cfg cfg);
    int unsigned mps;
    time cases;
    time host_bound;
    time memory_accesses;
    time enumeration_bound;
    time profile_bound;
    time upper_memory_accesses;
    usb_transfer_length_seq::length_capacity_t allocations;

    mps = cfg.speed === USB_SPEED_FULL ? 64 : 512;
    allocations = usb_transfer_length_seq::capacity_ledger(mps, sparse_upper);
    cases = time'(usb_transfer_length_seq::TRANSFER_CASE_COUNT + random_iterations + (standalone_zero ? 2 : 0));
    host_bound = cfg.speed === USB_SPEED_FULL ? USB_FS_BULK_PAIR_TIMEOUT : usb_transfer_length_seq::HS_TRANSFER_TIMEOUT;
    // Three guarded-buffer passes exceed fill+IN payload+readback; extra accesses
    // cover descriptor/interrupt setup. Polling is budgeted separately below.
    memory_accesses = time'(3 * ((allocations.small_bytes + 2 * usb_packet_buffer_seq::GUARD_BYTES + 3) / 4) + 32);
    enumeration_bound = cfg.speed === USB_SPEED_FULL ? USB_FS_ENUMERATION_BUDGET : 3ms;
    // Finite setup/teardown CSR/SRAM allowance, independent of the case count.
    profile_bound = enumeration_bound + time'(576) * cfg.transfer_timeout +
                    cases * (3 * host_bound + memory_accesses * cfg.transfer_timeout);
    if (sparse_upper) begin
      upper_memory_accesses = time'(3 * ((allocations.upper_bytes + 2 * usb_packet_buffer_seq::GUARD_BYTES + 3) / 4) + 32);
      profile_bound += time'(allocations.upper_cases) * (3 * allocations.upper_timeout + upper_memory_accesses * cfg.transfer_timeout);
    end
    // Two actual layout CSR reads after enumeration and two after cleanup.
    if (cfg.local_placement.enabled) begin
      profile_bound += time'(4) * cfg.transfer_timeout;
      // One disconnected EP0 OUT CPU preparation write and one full-word readback.
      profile_bound += time'(2) * cfg.transfer_timeout;
    end
    return profile_bound;
  endfunction

  // Only the opt-in profile permits exact-count aligned IN before VIP construction.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    usb_endpoint_cfg in_endpoint;
    usb_endpoint_cfg out_endpoint;

    if (local_placement.enabled) begin
      cfg.local_placement = local_placement;
      cfg.apply_local_placement();
    end
    if (length_random_mode) begin
      in_endpoint = cfg.get_endpoint(1, USB_DIRECTION_IN);
      in_endpoint.allow_aligned_transfer_without_zero_length = 1'b1;
      if (sparse_upper) begin
        out_endpoint = cfg.get_endpoint(1, USB_DIRECTION_OUT);
        if (!(cfg.speed === USB_SPEED_HIGH) || !(out_endpoint.max_packet_size === 512) || !(in_endpoint.max_packet_size === 512) ||
            !(out_endpoint.transfer_type === USB_TRANSFER_TYPE_BULK) || !(in_endpoint.transfer_type === USB_TRANSFER_TYPE_BULK)) begin
          `uvm_fatal("USB_BULK_MODE", "Sparse upper knob is enabled only for hub_bypass HS512 EP1 bulk")
        end
        out_endpoint.transfer_log2_transaction = usb_transfer_length_seq::UPPER_VIP_LOG2_TRANSACTIONS;
        out_endpoint.transfer_log2_transaction_valid = 1'b1;
        in_endpoint.transfer_log2_transaction = usb_transfer_length_seq::UPPER_VIP_LOG2_TRANSACTIONS;
        in_endpoint.transfer_log2_transaction_valid = 1'b1;
      end
      test_timeout = length_profile_timeout(cfg);
    end
  endfunction

  // Retain upstream FS full/short/stress allowance and the opt-in length ledger.
  virtual function time full_speed_timeout();
    if (length_random_mode) return length_profile_timeout(env_cfg);
    return USB_FS_ENUMERATION_BUDGET + (4 + 2 * response_stress_count) * USB_FS_BULK_PAIR_TIMEOUT + USB_FS_FRAME_PERIOD;
  endfunction

  // Select a concrete leaf, then use one common reset/start/completion lifecycle.
  task run_phase(uvm_phase phase);
    usb_bulk_transfer_base_seq bulk_sequence;
    string flow_id;

    phase.raise_objection(this);
    flow_id = length_random_mode ? "USB_BULK_MODE" : "USB_DOUBLE_BUFFER_TEST";
    `uvm_info(flow_id, $sformatf("Starting shared bulk flow: mode=%s timeout=%0t", bulk_mode, test_timeout), UVM_LOW)
    env.wait_for_reset();
    if (length_random_mode) begin
      usb_transfer_length_seq length_sequence;

      length_sequence = usb_transfer_length_seq::type_id::create("length_sequence");
      length_sequence.random_iterations = random_iterations;
      length_sequence.sparse_upper = sparse_upper;
      length_sequence.standalone_zero = standalone_zero;
      bulk_sequence = length_sequence;
    end else begin
      usb_double_buffer_bulk_seq double_buffer_sequence;

      double_buffer_sequence = usb_double_buffer_bulk_seq::type_id::create("double_buffer_sequence");
      double_buffer_sequence.response_stress_count = response_stress_count;
      bulk_sequence = double_buffer_sequence;
    end
    bulk_sequence.start(env.virtual_sequencer);
    scenario_completed = bulk_sequence.completed;
    if (!(scenario_completed === 1'b1)) `uvm_fatal(flow_id, "Shared bulk scenario returned incomplete")
    `uvm_info(flow_id, "Shared bulk scenario and cleanup completed; entering final UVM checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
