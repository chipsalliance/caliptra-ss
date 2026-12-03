//********************************************************************************
// SPDX-License-Identifier: Apache-2.0
//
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
//********************************************************************************

// Checked periodic packet/service execution, composing logical streams from legal native services.
// Reuses EP0 enumeration, native VIP scheduling and shared packet-memory ownership checks.
class usb_periodic_seq extends usb_packet_buffer_seq;
  `uvm_object_utils(usb_periodic_seq)

  usb_length_policy length_policy;
  int unsigned short_bytes = 13;
  time transfer_timeout = USB_FS_PERIODIC_TRANSFER_TIMEOUT;
  bit completed;
  protected usb_length_policy::ledger_t policy_limits;
  protected longint unsigned checked_packets;
  protected longint unsigned checked_wire_bytes;
  protected longint unsigned checked_native;
  protected longint unsigned checked_responses;
  protected longint unsigned checked_entries;
  protected longint unsigned checked_data_packets;
  protected longint unsigned checked_service_intervals;
  protected longint unsigned observation_operation_id;
  protected longint unsigned last_operation_services;
  protected int unsigned sampled_packets;
  protected int unsigned sampled_directions[2];
  protected int unsigned sampled_classes[usb_length_policy::CLASS_COUNT];
  protected longint unsigned checked_anchors;
  protected int unsigned checked_capacity_clean[2];
  protected int unsigned checked_capacity_overflow;
  protected int unsigned checked_capacity_fences;
  protected int unsigned checked_capacity_full_wire;
  protected longint unsigned unasserted_capacity_payload_bytes;

  typedef usb_periodic_host_seq::service_key_t service_key_t;
  typedef struct {
    logic [63:0] next_eligible;
    bit valid;
  } service_floor_t;
  protected service_floor_t service_floors[service_key_t];
  protected svt_usb_virtual_sequencer service_host;
  protected svt_usb_status service_status;
  protected logic [6:0] service_address;
  protected logic [63:0] service_epoch = 0;
  protected logic [63:0] service_clock = 0;
  protected bit service_epoch_open;
  protected bit service_inflight;

  // Construct the reusable periodic scenario.
  function new(string name = "usb_periodic_seq");
    super.new(name);
  endfunction

  // Retire only a completed local epoch before the existing init is allowed to reset/readdress.
  protected function void close_service_epoch();
    if (service_inflight || (service_epoch_open && !(completed === 1'b1))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Cannot start enumeration while a previous ordinary service epoch is incomplete")
      return;
    end
    service_epoch_open = 1'b0;
  endfunction

  // Clear floors only after fresh joined enumeration, with no outstanding local operation.
  protected task begin_service_epoch(usb_init_seq init_sequence, usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint);
    svt_configuration base_cfg;
    svt_usb_configuration native_cfg;
    svt_usb_status native_status;
    service_floor_t fresh[service_key_t];
    service_floor_t entry;
    usb_endpoint_cfg endpoint;
    logic [11:0] key;
    logic [63:0] current;
    usb_periodic_service_cmd command;
    usb_periodic_traffic_item observation;

    if (service_epoch_open || service_inflight || init_sequence == null || !(init_sequence.completed === 1'b1) ||
        p_sequencer.cfg.bus_in_reset() || $isunknown(service_epoch) || service_epoch === 64'hffff_ffff_ffff_ffff) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "A fresh quiescent enumeration epoch and representable epoch number are required")
      return;
    end
    p_sequencer.host_sequencer.get_cfg(base_cfg);
    native_status = p_sequencer.host_sequencer.get_shared_status(this);
    if (!$cast(native_cfg, base_cfg)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Cannot bind the native ordinary host configuration")
      return;
    end
    if (native_cfg == null) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Cannot bind a null native configuration")
      return;
    end
    if (!((p_sequencer.cfg.speed === USB_SPEED_FULL && native_cfg.speed === svt_usb_types::FS) ||
          (p_sequencer.cfg.speed === USB_SPEED_HIGH && native_cfg.speed === svt_usb_types::HS)) ||
        !(native_cfg.remote_device_cfg_size === 1)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Enumeration epoch must retain one matching FS/HS native peer")
      return;
    end
    if (native_cfg.remote_device_cfg[0] == null) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Enumeration epoch native peer is missing")
      return;
    end
    if (!(native_cfg.remote_device_cfg[0].device_address === p_sequencer.cfg.device_address)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Enumeration epoch native peer address differs from the addressed fixture")
      return;
    end
    current = usb_periodic_host_seq::read_service_clock(native_cfg, native_status, 0, "Bind ordinary enumeration epoch");
    if ($isunknown(current)) return;
    for (int direction = 0; direction < 2; direction++) begin
      endpoint = direction === 0 ? in_endpoint : out_endpoint;
      if (endpoint == null) continue;
      key = usb_periodic_host_seq::endpoint_service_key(p_sequencer.cfg.device_address, endpoint);
      if ($isunknown(key)) return;
      if (!(endpoint.direction === (direction === 0 ? USB_DIRECTION_IN : USB_DIRECTION_OUT)) ||
          !endpoint.anchor_index_valid || $isunknown({endpoint.max_packet_size, endpoint.anchor_index, endpoint.transfer_type}) ||
          !(endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
          !(endpoint.interval === 1) || !(endpoint.isoc_mult_valid === 1'b1) || !(endpoint.isoc_mult inside {[0:2]})) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Enumeration epoch requires known periodic n1..3/bInterval1 endpoints")
        return;
      end
      entry.next_eligible = 0;
      entry.valid = 1'b0;
      fresh[service_key_t'(key)] = entry;
    end
    service_host = p_sequencer.host_sequencer;
    service_status = native_status;
    service_address = p_sequencer.cfg.device_address;
    service_clock = current;
    service_epoch++;
    service_floors.delete();
    foreach (fresh[key_index]) service_floors[key_index] = fresh[key_index];
    service_epoch_open = 1'b1;
    command = usb_periodic_service_cmd::type_id::create("open_observation_epoch");
    command.kind = usb_periodic_service_cmd::OPEN_EPOCH;
    exchange_observation(command, $realtime + transfer_timeout, observation);
    if (observation == null || !(observation.checks_complete === 1'b1)) begin
      service_epoch_open = 1'b0;
      return;
    end
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Bound quiescent epoch=%0d source=%s address=%0d speed=%s keys=%0d C=%0d; fresh floors",
      service_epoch, service_host.get_full_name(), service_address, p_sequencer.cfg.speed.name(), service_floors.num(), service_clock), UVM_LOW)
  endtask

  // Publish typed stimulus boundaries and receive passive check results through the environment's TLM path.
  protected task exchange_observation(usb_periodic_service_cmd command, realtime deadline, output usb_periodic_traffic_item result);
    bit received;
    realtime remaining;
    usb_periodic_traffic_item::kind_e expected_kind;

    result = null;
    if (!p_sequencer.cfg.periodic_observation_enabled || p_sequencer.periodic_commands == null || p_sequencer.periodic_status == null) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Periodic execution requires its reusable passive DUT service checker and TLM connections")
      return;
    end
    command.source = p_sequencer.cfg.periodic_source_id;
    command.epoch = service_epoch;
    p_sequencer.periodic_commands.write(command);
    if (command.kind === usb_periodic_service_cmd::EXPECT_SERVICE) return;
    expected_kind = command.kind === usb_periodic_service_cmd::FINISH_SERVICE ?
      usb_periodic_traffic_item::SERVICE_CHECKED : usb_periodic_traffic_item::EPOCH_CHECKED;
    remaining = deadline - $realtime;
    if (remaining <= 0.0) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Absolute operation deadline expired before passive DUT observation drain")
      return;
    end
    received = 1'b0;
    `uvm_info("USB_PERIODIC_OBSERVE", $sformatf("Waiting for passive DUT drain kind=%s epoch=%0d operation=%0d deadline=%0t",
      command.kind.name(), service_epoch, command.operation_id, deadline), UVM_LOW)
    fork
      begin
        fork
          begin
            p_sequencer.periodic_status.get(result);
            received = 1'b1;
          end
          begin
            #(remaining);
          end
        join_any
        disable fork;
      end
    join
    if (!received || result == null) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Actual DUT DATA/SOF observation did not drain before the absolute operation deadline")
      return;
    end
    if (!(result.kind === expected_kind) || result.source != command.source || !(result.epoch === service_epoch) ||
        !(result.operation_id === command.operation_id) || !(result.checks_complete === 1'b1)) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Passive DUT checker rejected the source/epoch/operation or actual traffic contract")
      return;
    end
    `uvm_info("USB_PERIODIC_OBSERVE", $sformatf("Passive DUT drain checked epoch=%0d operation=%0d DATA=%0d services=%0d bytes=%0d",
      result.epoch, result.operation_id, result.data_packets, result.service_intervals, result.wire_bytes), UVM_LOW)
  endtask

  // Reject reset/readdress/backward-clock changes without inventing or clearing an epoch.
  protected task sample_service_epoch(output logic [63:0] current);
    svt_configuration base_cfg;
    svt_usb_configuration native_cfg;
    svt_usb_status native_status;

    current = 'x;
    if (!service_epoch_open || p_sequencer.cfg.bus_in_reset() || !(p_sequencer.cfg.device_address === service_address)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Ordinary address/reset changed inside the bound epoch")
      return;
    end
    service_host.get_cfg(base_cfg);
    native_status = service_host.get_shared_status(this);
    if (!$cast(native_cfg, base_cfg)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Bound native configuration type changed")
      return;
    end
    current = usb_periodic_host_seq::read_service_clock(native_cfg, native_status, service_clock, "Sample ordinary service epoch");
    if (!$isunknown(current)) service_clock = current;
  endtask

  // Resolve only an admitted endpoint key; no live-context insertion or implicit rebind.
  protected function logic [11:0] bound_service_key(usb_endpoint_cfg endpoint);
    logic [11:0] key;
    service_key_t result;

    key = usb_periodic_host_seq::endpoint_service_key(service_address, endpoint);
    if ($isunknown(key)) return 'x;
    result = service_key_t'(key);
    if (!service_floors.exists(result)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Endpoint key was not part of this enumeration epoch")
      return 'x;
    end
    return result;
  endfunction

  // Admit the fixed periodic profile and its maximum live allocation before any init or SRAM activity.
  function void validate_policy_layout(usb_init_seq init_sequence, usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint);
    logic [63:0] starts[6];
    logic [63:0] sizes[6];
    string labels[6];
    logic [63:0] memory_bytes;
    logic [63:0] allocation_end;
    usb_length_policy::profile_t packet_profile;
    usb_length_policy::profile_e profile_id;

    if (!length_policy.is_ready()) `uvm_fatal("USB_PERIODIC_CFG", "Packet policy must be sealed before execution")
    packet_profile = length_policy.get_profile();
    if (length_policy.has_capacity_cases() && !(usb_capacity_policy::REDZONE_GRANULE_BYTES === PACKET_POINTER_BYTES))
      `uvm_fatal("USB_PERIODIC_CFG", "Capacity boundary policy must match the shared packet allocation granule")
    profile_id = length_policy.get_profile_id();
    policy_limits = length_policy.get_ledger();
    if (!(p_sequencer.cfg.speed === packet_profile.speed)) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy requires its configured speed")
    end
    if (init_sequence == null || (in_endpoint == null && out_endpoint == null) ||
        p_sequencer.cfg.ep0_out_cfg == null || p_sequencer.cfg.ep0_in_cfg == null) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy init and endpoint configurations must exist")
      return;
    end
    if (!((in_endpoint != null) === length_policy.uses_direction(USB_DIRECTION_IN)) ||
        !((out_endpoint != null) === length_policy.uses_direction(USB_DIRECTION_OUT)) ||
        !(p_sequencer.cfg.endpoint_cfgs.size() === int'(in_endpoint != null) + int'(out_endpoint != null))) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Active descriptor topology must match exactly the policy's admitted direction mask")
    end
    foreach (p_sequencer.cfg.endpoint_cfgs[index]) begin
      usb_endpoint_cfg endpoint;

      endpoint = p_sequencer.cfg.endpoint_cfgs[index];
      if (endpoint == in_endpoint || endpoint == out_endpoint) begin
        if (!(endpoint.transfer_type === packet_profile.transfer_type) || !(endpoint.max_packet_size === packet_profile.mps) ||
            !(endpoint.interval === packet_profile.interval) || !(endpoint.isoc_mult_valid === 1'b1) ||
            !(endpoint.isoc_mult + 1 === packet_profile.transactions)) begin
          `uvm_fatal("USB_PERIODIC_CFG", "Periodic endpoints must match the preconstructed service profile")
        end
      end
    end
    if ($isunknown({p_sequencer.cfg.endpoint_list_base, init_sequence.setup_buffer_offset,
                    init_sequence.ep0_out_buffer_offset, init_sequence.ep0_in_buffer_offset,
                    p_sequencer.cfg.ep0_out_cfg.max_packet_size, p_sequencer.cfg.ep0_in_cfg.max_packet_size}) ||
        !(p_sequencer.cfg.endpoint_list_base === 0) || !(USB_PACKET_RAM_DATA_WIDTH === 64)) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy requires known offsets, zero list base and existing 64-bit RAM rows")
    end
    if (!(init_sequence.setup_buffer_offset[5:0] === 0) || !(init_sequence.ep0_out_buffer_offset[5:0] === 0) ||
        !(init_sequence.ep0_in_buffer_offset[5:0] === 0)) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy SETUP/EP0 buffers must retain descriptor alignment")
    end
    memory_bytes = 64'(USB_DEV0_RAM_DEPTH) * (64'(USB_PACKET_RAM_DATA_WIDTH) / 64'd8);
    starts = '{64'(endpoint_list_base()), 64'(init_sequence.setup_buffer_offset),
               64'(init_sequence.ep0_out_buffer_offset), 64'(init_sequence.ep0_in_buffer_offset),
               64'h1000 - 64'(GUARD_BYTES), 64'h2000 - 64'(GUARD_BYTES)};
    sizes = '{64'(p_sequencer.cfg.endpoint_list_bytes()), 64'd8,
              64'(p_sequencer.cfg.ep0_out_cfg.max_packet_size), 64'(p_sequencer.cfg.ep0_in_cfg.max_packet_size),
              policy_limits.allocation_bytes + 64'd2 * 64'(GUARD_BYTES), policy_limits.allocation_bytes + 64'd2 * 64'(GUARD_BYTES)};
    labels = '{"endpoint list", "EP0 SETUP", "EP0 OUT", "EP0 IN", "guarded periodic OUT", "guarded periodic IN"};
    validate_packet_intervals(starts, sizes, labels, memory_bytes);
    void'(endpoint_entry(1'b0, 1'b0, int'(policy_limits.allocation_bytes), 32'h1000));
    void'(endpoint_entry(1'b0, 1'b0, int'(policy_limits.allocation_bytes), 32'h2000));
    for (int index = 4; index < 6; index++) begin
      allocation_end = starts[index] + 64'(GUARD_BYTES) + policy_limits.allocation_bytes;
      if ($isunknown(allocation_end) || allocation_end > 64'hffff_ffff) begin
        `uvm_fatal("USB_PERIODIC_CFG", "Packet policy allocation end cannot be represented without truncation")
      end
      // This bounds bench-owned storage/guard addresses,not an expected hardware cursor.
      void'(endpoint_entry(1'b0, 1'b0, 0, 32'(allocation_end)));
    end
    `uvm_info("USB_PERIODIC", $sformatf("Packet preflight accepted %s: allocation=%0d Q=%0d operation_bound=%0t scenario_default=%0t",
      profile_id.name(), policy_limits.allocation_bytes, policy_limits.accesses_per_packet,
      policy_limits.operation_timeout, policy_limits.scenario_timeout), UVM_LOW)
  endfunction

  // Never round a remaining absolute deadline up when passing a time-valued bound.
  function time policy_wait_bound(realtime deadline, time wait_limit = 0);
    realtime remaining;
    time bound;

    remaining = deadline - $realtime;
    if (usb_time_ps($realtime) >= usb_time_ps(deadline)) begin
      `uvm_fatal("USB_PERIODIC", "Packet operation deadline expired before its next wait")
      return 0;
    end
    if (wait_limit === 0) wait_limit = transfer_timeout;
    if (remaining >= realtime'(wait_limit)) return wait_limit;
    bound = time'(remaining);
    if (realtime'(bound) > remaining) bound--;
    if (bound === 0) `uvm_fatal("USB_PERIODIC", "Packet operation has less than one time unit remaining")
    return bound;
  endfunction

  // Preserve all unrelated enables; only restore the saved EP1 bits after retirement.
  task cleanup_length_policy(usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint, logic [31:0] saved_interrupts);
    usb_ep_entry_t entry;
    logic [31:0] endpoint_mask;
    logic [31:0] enable_mask;
    logic [31:0] observed;
    logic [31:0] restored;

    `uvm_info("USB_PERIODIC", $sformatf("All %0d native consumers joined; checking inactive EP1 entries before cleanup", checked_native), UVM_LOW)
    endpoint_mask = 0;
    if (in_endpoint != null) begin
      read_endpoint_entry(in_endpoint, entry);
      if (!(entry.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Packet cleanup found active EP1 IN")
      clear_endpoint_interrupt(in_endpoint);
      endpoint_mask |= in_endpoint.csr_bit_mask();
    end
    if (out_endpoint != null) begin
      read_endpoint_entry(out_endpoint, entry);
      if (!(entry.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Packet cleanup found active EP1 OUT")
      clear_endpoint_interrupt(out_endpoint);
      endpoint_mask |= out_endpoint.csr_bit_mask();
    end
    enable_mask = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.INTEN.EP_INT_EN, endpoint_mask);
    // This shared read also settles the existing raw USB_AXI_X assertion actions.
    read_packet_layout_register("Periodic cleanup INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, observed);
    restored = (observed & ~enable_mask) | (saved_interrupts & enable_mask);
    ral_write32("Periodic restore INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, restored);
    read_packet_layout_register("Periodic restored INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, observed);
    if (!(observed === restored)) `uvm_fatal("USB_PERIODIC", "Packet INTEN restoration changed or lost interrupt enables")
    read_packet_layout_register("Periodic cleanup INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, observed);
    if (!((observed & endpoint_mask) === 32'b0)) `uvm_fatal("USB_PERIODIC", "Packet EP1 status remains pending after cleanup")
    `uvm_info("USB_PERIODIC", "Packet cleanup completed: selected entries inactive, saved EP1 INTEN restored, selected status clear", UVM_LOW)
  endtask

  // Retire packet-sized firmware entries in one prepared logical buffer while native service consumers execute.
  // This branch alone rearms entries; credit waits for all native/response, memory and passive DUT observations.
  task retire_stream_entries(usb_endpoint_cfg endpoint, usb_ep_entry_t first_entry, logic [31:0] address,
                             int unsigned bytes, realtime deadline, output int unsigned entry_checks);
    usb_ep_entry_t armed;
    int unsigned remaining;
    int unsigned offset;
    int unsigned packet_bytes;
    int unsigned expected_entries;
    logic [31:0] cleared_status;

    armed = first_entry;
    remaining = bytes;
    offset = 0;
    entry_checks = 0;
    expected_entries = (bytes + endpoint.max_packet_size - 1) / endpoint.max_packet_size;
    `uvm_info("USB_PERIODIC_ENTRIES", $sformatf("Servicing one logical buffer: %s bytes=%0d M=%0d entries=%0d deadline=%0t",
      endpoint.short_name(), bytes, endpoint.max_packet_size, expected_entries, deadline), UVM_LOW)
    while (remaining != 0) begin
      packet_bytes = remaining > endpoint.max_packet_size ? endpoint.max_packet_size : remaining;
      if (!(armed.active === 1'b1) ||
          !(armed.nbytes === (endpoint.direction === USB_DIRECTION_IN ? packet_bytes : endpoint.max_packet_size)))
        `uvm_fatal("USB_PERIODIC_ENTRIES", "Hardware packet-entry command exceeds or disagrees with the advertised packet budget")
      wait_for_endpoint_interrupt(endpoint, policy_wait_bound(deadline));
      check_packet_retired_until(endpoint, armed, packet_bytes, deadline, "Interrupt stream packet entry");
      entry_checks++;
      remaining -= packet_bytes;
      offset += packet_bytes;
      `uvm_info("USB_PERIODIC_ENTRIES", $sformatf("Entry %0d/%0d status/range/stability checked: bytes=%0d offset=%0d remaining=%0d; logical credit pending",
        entry_checks, expected_entries, packet_bytes, offset - packet_bytes, remaining), UVM_LOW)
      if (remaining != 0) begin
        packet_bytes = remaining > endpoint.max_packet_size ? endpoint.max_packet_size : remaining;
        // Clear the previous packet's IRQ before the next entry can become hardware-owned.
        clear_endpoint_interrupt(endpoint);
        poll_csr_bits("Stream packet IRQ clear", p_sequencer.reg_model.combo.dev0_csr.INTSTAT,
          endpoint_intstat_mask(endpoint), 1'b0, policy_wait_bound(deadline), cleared_status);
        arm_endpoint(endpoint, endpoint.direction === USB_DIRECTION_IN ? packet_bytes : endpoint.max_packet_size, address + offset, armed);
      end
    end
    if (!(entry_checks === expected_entries)) `uvm_fatal("USB_PERIODIC_ENTRIES", "Logical interrupt packet-entry checks are incomplete")
    `uvm_info("USB_PERIODIC_ENTRIES", $sformatf("All %0d packet entries checked; parent must still join native services/responses and verify memory",
      entry_checks), UVM_LOW)
  endtask

  // Prepare one service or logical interrupt buffer; small HS interrupt MPS retains real per-packet entry rearms.
  task service_packet(usb_endpoint_cfg endpoint, int unsigned bytes, logic [7:0] base,
                      int unsigned service_count = 1, int unsigned entry_count = 1,
                      usb_length_policy::capacity_t capacity_plan = '{default:0},
                      usb_length_policy::service_plan_t service_plan = '{default:0});
    usb_periodic_host_seq host_sequence;
    usb_ep_entry_t armed;
    logic [31:0] address;
    realtime deadline;
    realtime retirement_deadline;
    bit operation_done;
    service_key_t service_key;
    logic [11:0] checked_service_key;
    logic [63:0] current_clock;
    logic [63:0] next_floor;
    logic [63:0] unit_ticks;
    logic [63:0] limit;
    uvm_report_server reports;
    int unsigned service_capacity;
    logic [7:0] packet_stride;
    bit packet_entries;
    int unsigned first_packet_bytes;
    int unsigned entry_checks;
    usb_ep_entry_t reclaimed;
    logic reclaimed_select;
    usb_periodic_service_cmd observation_command;
    usb_periodic_traffic_item observation;

    packet_entries = entry_count > 1;
    entry_checks = 0;
    last_operation_services = 0;
    if (entry_count === 0 ||
        (!packet_entries && p_sequencer.cfg.speed === USB_SPEED_HIGH && endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT &&
         endpoint.max_packet_size < 1024 && bytes > endpoint.max_packet_size) || (packet_entries &&
        (length_policy == null || !(p_sequencer.cfg.speed === USB_SPEED_HIGH) ||
         !(endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT) || !(endpoint.isoc_mult === 0) ||
         endpoint.max_packet_size === 0 || endpoint.max_packet_size >= 1024 || !(endpoint.max_packet_size % PACKET_POINTER_BYTES === 0) ||
         !(entry_count === service_count) || !(entry_count === (bytes + endpoint.max_packet_size - 1) / endpoint.max_packet_size)))) begin
      `uvm_fatal("USB_PERIODIC_ENTRIES", "Packet-entry service requires a matching aligned small-MPS HS interrupt stream")
      return;
    end
    if (service_inflight) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Only one ordinary service operation may be outstanding")
      return;
    end
    sample_service_epoch(current_clock);
    if ($isunknown(current_clock)) return;
    checked_service_key = bound_service_key(endpoint);
    if ($isunknown(checked_service_key)) return;
    service_key = service_key_t'(checked_service_key);
    service_inflight = 1'b1;
    observation_operation_id++;
    observation_command = usb_periodic_service_cmd::type_id::create("expect_dut_service");
    observation_command.kind = usb_periodic_service_cmd::EXPECT_SERVICE;
    observation_command.operation_id = observation_operation_id;
    observation_command.device_address = service_address;
    observation_command.endpoint_number = 4'(endpoint.ep_number);
    observation_command.direction = endpoint.direction;
    observation_command.transfer_type = endpoint.transfer_type;
    observation_command.mps = endpoint.max_packet_size;
    observation_command.transactions = endpoint.isoc_mult + 1;
    observation_command.wire_bytes = bytes;
    observation_command.data_packets = bytes === 0 ? 1 : (bytes + endpoint.max_packet_size - 1) / endpoint.max_packet_size;
    observation_command.service_intervals = service_count;
    observation_command.payload_base = base;
    observation_command.payload_packet_stride = length_policy != null && length_policy.tags_packets() ? 8'h01 : 8'h00;
    exchange_observation(observation_command, $realtime + transfer_timeout, observation);
    if (length_policy != null) begin
      read_endpoint_entry(endpoint, armed);
      if (!(armed.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Cannot prepare a hardware-owned packet buffer")
      `uvm_info("USB_PERIODIC", $sformatf("Starting checked packet %0d/%0d: %s bytes=%0d; preparing retired buffer",
        checked_packets + 1, policy_limits.logical_operations, endpoint.short_name(), bytes), UVM_LOW)
    end
    address = endpoint.direction == USB_DIRECTION_IN ? 32'h2000 : 32'h1000;
    service_capacity = endpoint.max_packet_size * (endpoint.isoc_mult + 1) * service_count;
    if (length_policy != null && (!service_plan.valid || !(service_plan.wire_bytes === bytes) ||
        !(service_plan.footprint_bytes === service_capacity) ||
        (!capacity_plan.over_capacity && (service_plan.armed_bytes < bytes ||
         !(service_plan.residual_bytes === service_plan.armed_bytes - bytes))))) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Sealed C/W/F/residual service plan disagrees with the live logical buffer")
      return;
    end
    if (capacity_plan.enabled) begin
      if (length_policy == null || !length_policy.has_capacity_cases() || service_count != 1 || entry_count != 1 ||
          !(endpoint.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS) || !(p_sequencer.cfg.speed === USB_SPEED_HIGH) ||
          !endpoint.aggregate_isoc_service || !(capacity_plan.footprint_bytes === service_capacity) ||
          !(service_plan.armed_bytes === capacity_plan.armed_bytes) ||
          $isunknown({capacity_plan.armed_bytes, capacity_plan.wire_bytes, capacity_plan.footprint_bytes}) ||
          !(capacity_plan.wire_bytes === bytes) || capacity_plan.armed_bytes <= endpoint.max_packet_size ||
          capacity_plan.armed_bytes >= service_capacity || bytes > service_capacity ||
          (capacity_plan.over_capacity ?
            (endpoint.direction != USB_DIRECTION_OUT || bytes <= capacity_plan.armed_bytes ||
             capacity_plan.armed_bytes % PACKET_POINTER_BYTES != 0) : bytes != capacity_plan.armed_bytes)) begin
        `uvm_fatal("USB_CAPACITY", "Capacity plan disagrees with the legal native service, independent armed count or verification policy")
        return;
      end
      `uvm_info("USB_CAPACITY", $sformatf("Preparing capacity case: %s armed=%0d wire=%0d footprint=%0d over_capacity=%0b; native service fence required",
        endpoint.short_name(), capacity_plan.armed_bytes, bytes, service_capacity, capacity_plan.over_capacity), UVM_LOW)
    end
    packet_stride = length_policy != null && length_policy.tags_packets() ? 8'h01 : 8'h00;
    prepare_packet_region(address, service_capacity, capacity_plan.enabled && capacity_plan.over_capacity ? 0 : bytes, base,
      endpoint.direction == USB_DIRECTION_IN,
      USB_PACKET_GUARDED, endpoint.max_packet_size, packet_stride);
    clear_endpoint_interrupt(endpoint);
    // The sealed policy selects exact C only for aligned partial OUT; short-final/residual and footprint remain independent.
    first_packet_bytes = bytes > endpoint.max_packet_size ? endpoint.max_packet_size : bytes;
    if (capacity_plan.enabled)
      arm_endpoint(endpoint, capacity_plan.armed_bytes, address, armed);
    else if (packet_entries)
      arm_endpoint(endpoint, endpoint.direction === USB_DIRECTION_OUT ? endpoint.max_packet_size : first_packet_bytes, address, armed);
    else if (service_plan.valid)
      arm_endpoint(endpoint, service_plan.armed_bytes, address, armed);
    else arm_endpoint(endpoint, endpoint.direction == USB_DIRECTION_OUT ? service_capacity : bytes, address, armed);
    `uvm_info("USB_PERIODIC", $sformatf("Prepared C/W/F=%0d/%0d/%0d residual=%s entries=%0d native_services=%0d; full logical buffer remains live",
      service_plan.valid ? service_plan.armed_bytes : int'(armed.nbytes), bytes, service_capacity,
      capacity_plan.over_capacity ? "UNASSERTED_OVERSIZE" :
        $sformatf("%0d", service_plan.valid ? service_plan.residual_bytes : int'(armed.nbytes) - bytes), entry_count, service_count), UVM_LOW)
    host_sequence = usb_periodic_host_seq::type_id::create("host_sequence");
    host_sequence.target_endpoint = endpoint;
    host_sequence.speed = p_sequencer.cfg.speed;
    host_sequence.device_address = p_sequencer.cfg.device_address;
    host_sequence.payload_byte_count = bytes;
    host_sequence.service_count = service_count;
    host_sequence.payload_base = base;
    host_sequence.payload_packet_stride = packet_stride;
    // Observe the complete ISO-zero service as well as every explicit capacity service before memory/ownership credit.
    host_sequence.require_service_fence = capacity_plan.enabled ||
      (endpoint.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS && bytes === 0);
    host_sequence.transfer_timeout = transfer_timeout;
    host_sequence.transfer_label = $sformatf("%s %s bytes=%0d", endpoint.transfer_type.name(), endpoint.short_name(), bytes);
    host_sequence.scheduling_epoch = service_epoch;
    host_sequence.scheduling_key = service_key;
    host_sequence.minimum_clock = current_clock;
    host_sequence.floor_valid = service_floors[service_key].valid;
    host_sequence.next_eligible = service_floors[service_key].next_eligible;
    if (length_policy != null) begin
      deadline = $realtime + policy_limits.operation_timeout;
      if (packet_entries) host_sequence.firmware_service_deadline = deadline;
      operation_done = 1'b0;
      `uvm_info("USB_PERIODIC", $sformatf("Submitting native packet %0d with one completion/IRQ/retirement deadline=%0t",
        checked_packets + 1, deadline), UVM_LOW)
      fork
        begin
          fork
            begin
              host_sequence.transfer_timeout = policy_wait_bound(deadline, service_count > 1 ? policy_limits.operation_timeout : transfer_timeout);
              if (packet_entries) begin
                fork
                  host_sequence.start(p_sequencer.host_sequencer);
                  retire_stream_entries(endpoint, armed, address, bytes, deadline, entry_checks);
                join
                if (!(host_sequence.completed === 1'b1)) `uvm_fatal("USB_PERIODIC", "Native multi-entry interrupt stream incomplete")
                `uvm_info("USB_PERIODIC_ENTRIES", "Native services/responses and all packet-entry consumers joined; checking complete logical memory", UVM_LOW)
              end else begin
                host_sequence.start(p_sequencer.host_sequencer);
                if (!(host_sequence.completed === 1'b1)) `uvm_fatal("USB_PERIODIC", "Native periodic transfer incomplete")
                if (host_sequence.require_service_fence && !(host_sequence.service_fence_completed === 1'b1))
                  `uvm_fatal("USB_PERIODIC_FENCE", "Capacity/ISO-zero verification requires the completed native service-interval fence")
                if (capacity_plan.enabled && capacity_plan.over_capacity) begin
                  `uvm_info("USB_CAPACITY",
                    "Oversized OUT wire/fence complete; reclaiming selection; payload contents and pre-reclaim controller status unqualified", UVM_LOW)
                  skip_selected_endpoint_buffer(endpoint, policy_wait_bound(deadline), reclaimed, reclaimed_select);
                  if (!(reclaimed_select === 1'b0)) `uvm_fatal("USB_CAPACITY", "Reclaimed a buffer other than the single buffer armed by this operation")
                  check_reclaimed_packet_entry(endpoint, reclaimed, reclaimed_select, "Oversized OUT");
                  clear_endpoint_interrupt(endpoint);
                end else begin
                  `uvm_info("USB_PERIODIC", "Native completion/response checked; waiting for IRQ and compound retirement invariants", UVM_LOW)
                  wait_for_endpoint_interrupt(endpoint, policy_wait_bound(deadline));
                  retirement_deadline = $realtime + policy_wait_bound(deadline);
                  check_packet_retired_until(endpoint, armed, bytes, retirement_deadline, "Periodic packet");
                end
                entry_checks = 1;
              end
              operation_done = usb_time_ps($realtime) < usb_time_ps(deadline);
            end
            begin
              #(policy_limits.operation_timeout);
              host_sequence.kill();
            end
          join_any
          disable fork;
        end
      join
      if (!operation_done) begin
        `uvm_fatal("USB_PERIODIC", "Native completion/IRQ/retirement did not finish before the absolute packet deadline")
        return;
      end
    end else begin
      host_sequence.start(p_sequencer.host_sequencer);
      if (!host_sequence.completed) `uvm_fatal("USB_PERIODIC", "Native periodic transfer incomplete")
      wait_for_endpoint_interrupt(endpoint, transfer_timeout);
      check_packet_retired(endpoint, armed, bytes, transfer_timeout, "Periodic packet");
      entry_checks = 1;
    end
    if (!(entry_checks === entry_count)) `uvm_fatal("USB_PERIODIC_ENTRIES", "Checked hardware entries differ from the sealed native operation")
    if (capacity_plan.enabled && capacity_plan.over_capacity)
      check_capacity_redzone(address, capacity_plan.armed_bytes, service_capacity, "Oversized OUT");
    else
      check_packet_region(address, service_capacity, bytes, base, endpoint.direction == USB_DIRECTION_IN, "Periodic service",
        USB_PACKET_GUARDED, endpoint.max_packet_size, packet_stride);
    observation_command = usb_periodic_service_cmd::type_id::create("finish_dut_service");
    observation_command.kind = usb_periodic_service_cmd::FINISH_SERVICE;
    observation_command.operation_id = observation_operation_id;
    observation_command.device_address = service_address;
    observation_command.endpoint_number = 4'(endpoint.ep_number);
    observation_command.direction = endpoint.direction;
    // Legacy native/IRQ/retirement waits retain their original individual bounds; only this new passive drain uses this bound.
    if (length_policy == null) deadline = $realtime + transfer_timeout;
    exchange_observation(observation_command, deadline, observation);
    if (observation == null) return;
    if (!(observation.wire_bytes === bytes) || !(observation.service_intervals === service_count) ||
        !(host_sequence.checked_native_transfers === service_count) || !(host_sequence.checked_responses === service_count)) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Actual DUT services/bytes or native requests/responses differ from the sealed execution scope")
      return;
    end
    checked_data_packets += observation.data_packets;
    checked_service_intervals += observation.service_intervals;
    checked_wire_bytes += observation.wire_bytes;
    checked_native += host_sequence.checked_native_transfers;
    checked_responses += host_sequence.checked_responses;
    last_operation_services = observation.service_intervals;
    sample_service_epoch(current_clock);
    if ($isunknown(current_clock)) return;
    if (!(host_sequence.window_completed === 1'b1) ||
        !(host_sequence.completed === 1'b1) || $isunknown(host_sequence.clock_at_completion) ||
        current_clock < host_sequence.clock_at_completion) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Cannot commit a failed or clock-inconsistent ordinary service completion")
      return;
    end
    reports = uvm_report_server::get_server();
    if (!(reports.get_severity_count(UVM_ERROR) === 0) || !(reports.get_severity_count(UVM_FATAL) === 0)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Service floor requires all selected native and architectural verification checks to pass")
      return;
    end
    unit_ticks = p_sequencer.cfg.speed === USB_SPEED_FULL ? 64'd8 : 64'd1;
    next_floor = (host_sequence.clock_at_completion / unit_ticks) * unit_ticks;
    limit = usb_periodic_host_seq::native_counter_limit(service_status);
    if (next_floor > limit - unit_ticks) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Completion floor would cross native full-counter overflow")
      return;
    end
    next_floor += unit_ticks;
    service_floors[service_key].next_eligible = next_floor;
    service_floors[service_key].valid = 1'b1;
    service_inflight = 1'b0;
    if (length_policy != null) checked_entries += entry_checks;
    if (capacity_plan.enabled) begin
      checked_capacity_fences++;
      if (capacity_plan.over_capacity) begin
        checked_capacity_overflow++;
        if (bytes === service_capacity) checked_capacity_full_wire++;
        unasserted_capacity_payload_bytes += 64'(bytes);
      end else checked_capacity_clean[endpoint.direction === USB_DIRECTION_IN ? 0 : 1]++;
      `uvm_info("USB_CAPACITY", $sformatf("Capacity case checked: armed=%0d wire=%0d footprint=%0d clean_IN/OUT=%0d/%0d oversized_OUT=%0d fences=%0d",
        capacity_plan.armed_bytes, bytes, service_capacity, checked_capacity_clean[0], checked_capacity_clean[1],
        checked_capacity_overflow, checked_capacity_fences), UVM_LOW)
    end
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Committed epoch=%0d key=%03h Cdone=%0d Cnow=%0d next_floor=%0d after native/response/selected memory policy",
      service_epoch, service_key, host_sequence.clock_at_completion, current_clock, next_floor), UVM_LOW)
  endtask

  // Compose real native consumers; entry accounting is independent of the interrupt IRP lifetime.
  task run_policy_packets(usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint);
    usb_length_policy::profile_t profile;

    profile = length_policy.get_profile();
    for (int unsigned index = 0; index < length_policy.case_count(); index++) begin
      usb_length_policy::case_t request;
      usb_endpoint_cfg endpoint;
      int unsigned remaining;
      int unsigned stream_offset;
      int unsigned service_bytes;
      int unsigned services;
      int unsigned native_consumers;
      int unsigned service_count;
      int unsigned entry_count;
      bit combined_interrupt;
      longint unsigned native_before;
      usb_length_policy::service_plan_t service_plan;

      request = length_policy.get_case(index);
      endpoint = request.direction === USB_DIRECTION_IN ? in_endpoint : out_endpoint;
      if (endpoint == null || request.entries === 0 ||
          request.native_transfers > request.service_intervals) begin
        `uvm_fatal("USB_PERIODIC_CFG", "Invalid logical/native service plan accounting")
      end
      `uvm_info("USB_PERIODIC", $sformatf("Plan row=%0d/%0d sampled=%0b draw=%0d class=%s %s L=%0d base=%02h arm/residual=%0d/%s",
        index + 1, length_policy.case_count(), request.sampled, request.draw_ordinal,
        request.logical_bytes === 0 ? "STANDALONE_ZERO" : request.length_class.name(),
        endpoint.short_name(), request.logical_bytes, request.payload_base, request.armed_bytes,
        request.capacity.over_capacity ? "UNASSERTED_OVERSIZE" : $sformatf("%0d", request.residual_bytes)), UVM_LOW)
      remaining = request.logical_bytes;
      stream_offset = 0;
      services = 0;
      native_consumers = 0;
      combined_interrupt = length_policy.service_sized_interrupt_requests() && request.service_intervals > 1;
      do begin
        service_bytes = combined_interrupt ? remaining : remaining > profile.aggregate ? profile.aggregate : remaining;
        service_count = combined_interrupt ? request.service_intervals : 1;
        entry_count = combined_interrupt ? request.entries : 1;
        service_plan = length_policy.get_service_plan(index, services, combined_interrupt);
        native_before = checked_native;
        `uvm_info("USB_PERIODIC", $sformatf("Logical row=%0d services=%0d+%0d/%0d stream_offset=%0d bytes=%0d; native/entry checks next",
          index + 1, services, service_count, request.service_intervals, stream_offset, service_bytes), UVM_LOW)
        service_packet(endpoint, service_bytes, 8'(request.payload_base + stream_offset +
          (length_policy.tags_packets() ? stream_offset / profile.mps : 0)), service_count, entry_count, request.capacity, service_plan);
        remaining -= service_bytes;
        stream_offset += service_bytes;
        services += last_operation_services;
        native_consumers += checked_native - native_before;
      end while (remaining != 0);
      if (!(native_consumers === request.native_transfers) || !(services === request.service_intervals))
        `uvm_fatal("USB_PERIODIC", "Logical stream native/service count mismatch")
      checked_packets++;
      if (request.sampled) begin
        sampled_packets++;
        sampled_directions[request.direction === USB_DIRECTION_IN ? 0 : 1]++;
        sampled_classes[request.length_class]++;
      end else begin
        checked_anchors++;
      end
      `uvm_info("USB_PERIODIC", $sformatf("Plan row checked: logical/native/responses/entries=%0d/%0d/%0d/%0d wire_bytes=%0d; credit awaits cleanup",
        checked_packets, checked_native, checked_responses, checked_entries, checked_wire_bytes), UVM_LOW)
    end
  endtask

  // Enumerate once, then select either unchanged legacy traffic or the single enabled policy plan.
  virtual task body();
    usb_init_seq init_sequence;
    usb_endpoint_cfg in_endpoint;
    usb_endpoint_cfg out_endpoint;
    logic [31:0] saved_interrupts;
    uvm_report_server reports;
    usb_endpoint_cfg selected_endpoint;
    int unsigned expected_in_samples;
    int unsigned expected_out_samples;
    usb_periodic_service_cmd observation_command;
    usb_periodic_traffic_item observation;

    close_service_epoch();
    completed = 1'b0;
    checked_native = 0;
    checked_responses = 0;
    checked_wire_bytes = 0;
    checked_data_packets = 0;
    checked_service_intervals = 0;
    observation_operation_id = 0;
    `uvm_info("USB_PERIODIC", "Starting periodic packet/service scenario; running shared enumeration", UVM_LOW)
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    if (length_policy == null || length_policy.uses_direction(USB_DIRECTION_IN)) in_endpoint = get_endpoint(1, USB_DIRECTION_IN);
    if (length_policy == null || length_policy.uses_direction(USB_DIRECTION_OUT)) out_endpoint = get_endpoint(1, USB_DIRECTION_OUT);
    selected_endpoint = in_endpoint != null ? in_endpoint : out_endpoint;
    if (length_policy != null) begin
      checked_packets = 0;
      checked_entries = 0;
      sampled_packets = 0;
      checked_anchors = '0;
      foreach (checked_capacity_clean[index]) checked_capacity_clean[index] = 0;
      checked_capacity_overflow = 0;
      checked_capacity_fences = 0;
      checked_capacity_full_wire = 0;
      unasserted_capacity_payload_bytes = 0;
      foreach (sampled_directions[index]) sampled_directions[index] = 0;
      foreach (sampled_classes[index]) sampled_classes[index] = 0;
      validate_policy_layout(init_sequence, in_endpoint, out_endpoint);
    end
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) `uvm_fatal("USB_PERIODIC", "Enumeration incomplete")
    if (selected_endpoint == null || !(selected_endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
        short_bytes == 0 || short_bytes >= selected_endpoint.max_packet_size) begin
      `uvm_fatal("USB_PERIODIC", "Require configured periodic endpoints and a useful short payload")
    end
    begin_service_epoch(init_sequence, in_endpoint, out_endpoint);
    if (!service_epoch_open) return;
    if (length_policy != null) begin
      if ($isunknown({init_sequence.current_configuration, init_sequence.current_alternate_setting}) ||
          init_sequence.current_configuration === 0 ||
          (p_sequencer.cfg.requires_alternate_setting() && init_sequence.current_alternate_setting === 0)) begin
        `uvm_fatal("USB_PERIODIC", "Packet policy requires completed configuration and any required active alternate")
      end
      `uvm_info("USB_PERIODIC", "Shared enumeration/speed/required alternate checks completed; saving policy before packet plan", UVM_LOW)
      read_packet_layout_register("Periodic saved INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_interrupts);
    end
    if (in_endpoint != null) enable_endpoint_interrupt(in_endpoint);
    if (out_endpoint != null) enable_endpoint_interrupt(out_endpoint);
    if (length_policy == null) begin
      service_packet(in_endpoint, in_endpoint.max_packet_size, 8'h91);
      service_packet(out_endpoint, out_endpoint.max_packet_size, 8'h21);
      service_packet(in_endpoint, short_bytes, 8'hb1);
      service_packet(out_endpoint, short_bytes, 8'h41);
      `uvm_info("USB_PERIODIC", "Full/short IN and OUT packets verified under native periodic scheduling", UVM_LOW)
    end else begin
      run_policy_packets(in_endpoint, out_endpoint);
      expected_in_samples = in_endpoint == null ? 0 : out_endpoint == null ? length_policy.sample_count() : length_policy.sample_count() / 2;
      expected_out_samples = out_endpoint == null ? 0 : in_endpoint == null ? length_policy.sample_count() : length_policy.sample_count() / 2;
      if (!(checked_packets === policy_limits.logical_operations) || !(checked_native === policy_limits.native_transfers) ||
          !(checked_responses === policy_limits.responses) || !(checked_entries === policy_limits.entries) ||
          !(checked_data_packets === policy_limits.data_packets) || !(checked_service_intervals === policy_limits.service_intervals) ||
          !(checked_wire_bytes === length_policy.payload_bytes())) begin
        `uvm_fatal("USB_PERIODIC", "Checked plan/native/response/entry/byte counts are incomplete")
      end
      cleanup_length_policy(in_endpoint, out_endpoint, saved_interrupts);
      reports = uvm_report_server::get_server();
      if (!(reports.get_severity_count(UVM_ERROR) === 0) || !(reports.get_severity_count(UVM_FATAL) === 0)) begin
        `uvm_fatal("USB_PERIODIC", "Packet policy credit requires zero UVM errors/fatals after settled cleanup")
        return;
      end
      if (length_policy.has_capacity_cases()) begin
        if (!(checked_capacity_fences === length_policy.sample_count()) ||
            !(checked_capacity_overflow === (length_policy.has_over_capacity_cases() ? length_policy.sample_count() : 0)) ||
            !(checked_capacity_clean[0] === (length_policy.has_over_capacity_cases() ? 0 : expected_in_samples)) ||
            !(checked_capacity_clean[1] === (length_policy.has_over_capacity_cases() ? 0 : expected_out_samples))) begin
          `uvm_fatal("USB_CAPACITY", "Capacity families/fences did not complete their sealed plan after cleanup")
          return;
        end
        `uvm_info("USB_CAPACITY", $sformatf("Capacity plan verified after cleanup: clean_IN=%0d clean_OUT=%0d oversized_OUT=%0d fences=%0d pending=0",
          checked_capacity_clean[0], checked_capacity_clean[1], checked_capacity_overflow, checked_capacity_fences), UVM_LOW)
        `uvm_info("USB_CAPACITY",
          $sformatf("Observed oversized wire families: full=%0d interior=%0d; payload-content-checked bytes=%0d oversized-content-unasserted bytes=%0d",
            checked_capacity_full_wire, checked_capacity_overflow - checked_capacity_full_wire,
            checked_wire_bytes - unasserted_capacity_payload_bytes, unasserted_capacity_payload_bytes), UVM_LOW)
      end else foreach (sampled_classes[index]) begin
        usb_length_policy::class_e bucket;
        string disposition;

        bucket = usb_length_policy::class_e'(index);
        if (length_policy.class_size(bucket) === 0) disposition = "REMOVED_EMPTY";
        else if (length_policy.sample_count() === 0) disposition = "SWEEP_ONLY_UNSAMPLED";
        else disposition = sampled_classes[index] === 0 ? "UNHIT_NO_QUOTA" : "CHECKED";
        `uvm_info("USB_PERIODIC", $sformatf("Post-cleanup sampled class=%s checked=%0d disposition=%s; N0 is sweep-only",
          bucket.name(), sampled_classes[index], disposition), UVM_LOW)
      end
      `uvm_info("USB_PERIODIC", $sformatf("Passively checked DUT DATA/services=%0d/%0d match sealed plan=%0d/%0d; native consumers are honestly counted",
        checked_data_packets, checked_service_intervals, policy_limits.data_packets, policy_limits.service_intervals), UVM_LOW)
    end
    observation_command = usb_periodic_service_cmd::type_id::create("close_observation_epoch");
    observation_command.kind = usb_periodic_service_cmd::CLOSE_EPOCH;
    exchange_observation(observation_command, $realtime + transfer_timeout, observation);
    if (observation == null) return;
    if (!(observation.data_packets === checked_data_packets) || !(observation.service_intervals === checked_service_intervals) ||
        !(observation.wire_bytes === checked_wire_bytes)) begin
      `uvm_fatal("USB_PERIODIC_OBSERVE", "Final passive DUT traffic totals differ from completed checked operations")
      return;
    end
    completed = 1'b1;
    if (length_policy != null) begin
      `uvm_info("USB_PERIODIC",
        $sformatf("%s credit: anchors=%0d sampled=%0d IN/OUT=%0d/%0d checked logical/native/responses/entries=%0d/%0d/%0d/%0d wire_bytes=%0d",
          usb_length_policy::VERSION, checked_anchors, sampled_packets, sampled_directions[0], sampled_directions[1],
          checked_packets, checked_native, checked_responses, checked_entries, checked_wire_bytes), UVM_LOW)
    end
    `uvm_info("USB_PERIODIC", $sformatf("Periodic scenario complete after passive drain: native/responses=%0d/%0d DATA/services=%0d/%0d pending=0",
      checked_native, checked_responses, checked_data_packets, checked_service_intervals), UVM_LOW)
  endtask
endclass
