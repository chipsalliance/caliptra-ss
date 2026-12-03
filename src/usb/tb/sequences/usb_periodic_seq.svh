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

// Ordinary periodic service in both directions. Reuses EP0 enumeration,
// the native periodic host helper and shared packet-memory ownership checks.
// Deliberately excludes HS high-bandwidth partial/aborted interval semantics.
class usb_periodic_seq extends usb_packet_buffer_seq;
  `uvm_object_utils(usb_periodic_seq)

  usb_length_policy length_policy;
  int unsigned short_bytes = 13;
  time transfer_timeout = USB_FS_PERIODIC_TRANSFER_TIMEOUT;
  bit completed;
  protected usb_length_policy::ledger_t policy_limits;
  protected longint unsigned checked_packets;
  protected longint unsigned checked_payload_bytes;
  protected longint unsigned checked_native;
  protected longint unsigned checked_responses;
  protected longint unsigned checked_entries;
  protected int unsigned sampled_packets;
  protected int unsigned sampled_directions[2];
  protected int unsigned sampled_classes[usb_length_policy::CLASS_COUNT];
  protected bit [usb_length_policy::ANCHOR_COUNT-1:0] checked_anchors;

  typedef usb_periodic_host_seq::service_key_t service_key_t;
  typedef struct {
    usb_endpoint_cfg endpoint;
    int unsigned mps;
    int unsigned anchor;
    usb_transfer_type_e transfer_type;
    logic [63:0] next_eligible;
    bit valid;
  } service_floor_t;
  protected service_floor_t service_floors[service_key_t];
  protected svt_usb_virtual_sequencer service_host;
  protected svt_usb_configuration service_configuration;
  protected svt_usb_status service_status;
  protected usb_env_cfg service_env;
  protected logic [6:0] service_address;
  protected usb_speed_e service_speed;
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
      key = usb_periodic_host_seq::endpoint_service_key(p_sequencer.cfg.device_address, endpoint);
      if ($isunknown(key)) return;
      if (!(endpoint.direction === (direction === 0 ? USB_DIRECTION_IN : USB_DIRECTION_OUT)) ||
          !endpoint.anchor_index_valid || $isunknown({endpoint.max_packet_size, endpoint.anchor_index, endpoint.transfer_type}) ||
          !(endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
          !(endpoint.interval === 1) || !(endpoint.isoc_mult_valid === 1'b1) || !(endpoint.isoc_mult === 0)) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Enumeration epoch requires the selected known ordinary n1/bInterval1 endpoint pair")
        return;
      end
      entry.endpoint = endpoint;
      entry.mps = endpoint.max_packet_size;
      entry.anchor = endpoint.anchor_index;
      entry.transfer_type = endpoint.transfer_type;
      entry.next_eligible = 0;
      entry.valid = 1'b0;
      fresh[service_key_t'(key)] = entry;
    end
    service_host = p_sequencer.host_sequencer;
    service_configuration = native_cfg;
    service_status = native_status;
    service_env = p_sequencer.cfg;
    service_address = p_sequencer.cfg.device_address;
    service_speed = p_sequencer.cfg.speed;
    service_clock = current;
    service_epoch++;
    service_floors.delete();
    foreach (fresh[key_index]) service_floors[key_index] = fresh[key_index];
    service_epoch_open = 1'b1;
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Bound quiescent epoch=%0d source=%s address=%0d speed=%s keys=%0d C=%0d; fresh floors",
      service_epoch, service_host.get_full_name(), service_address, service_speed.name(), service_floors.num(), service_clock), UVM_LOW)
  endtask

  // Reject source/configuration/reset/readdress/backward-clock changes without inventing or clearing an epoch.
  protected task sample_service_epoch(output logic [63:0] current);
    svt_configuration base_cfg;
    svt_usb_configuration native_cfg;
    svt_usb_status native_status;

    current = 'x;
    if (!service_epoch_open || !(p_sequencer.host_sequencer === service_host) || !(p_sequencer.cfg === service_env) ||
        p_sequencer.cfg.bus_in_reset() || !(p_sequencer.cfg.device_address === service_address) ||
        !(p_sequencer.cfg.speed === service_speed)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Ordinary host/configuration/address/speed/reset changed inside the bound epoch")
      return;
    end
    service_host.get_cfg(base_cfg);
    native_status = service_host.get_shared_status(this);
    if (!$cast(native_cfg, base_cfg)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Bound native configuration type changed")
      return;
    end
    if (!(native_cfg === service_configuration) || !(native_status === service_status)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Bound native configuration/status identity changed; fresh enumeration is required")
      return;
    end
    current = usb_periodic_host_seq::read_service_clock(native_cfg, native_status, service_clock, "Sample ordinary service epoch");
    if (!$isunknown(current)) service_clock = current;
  endtask

  // Resolve only the originally bound endpoint/profile key; no live-context insertion or implicit rebind.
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
    if (!(service_floors[result].endpoint === endpoint) || !(service_floors[result].mps === endpoint.max_packet_size) ||
        !(service_floors[result].anchor === endpoint.anchor_index) || !(service_floors[result].transfer_type === endpoint.transfer_type) ||
        !(endpoint.interval === 1) || !(endpoint.isoc_mult_valid === 1'b1) || !(endpoint.isoc_mult === 0)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Endpoint identity/profile changed inside a live service epoch")
      return 'x;
    end
    return result;
  endfunction

  // Admit the fixed ordinary packet profile/layout before any init or SRAM activity.
  function void validate_policy_layout(usb_init_seq init_sequence, usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint);
    logic [63:0] starts[6];
    logic [63:0] sizes[6];
    string labels[6];
    logic [63:0] memory_bytes;
    logic [63:0] retired_address;
    usb_length_policy::profile_t packet_profile;
    usb_length_policy::profile_e profile_id;

    if (!length_policy.is_ready()) `uvm_fatal("USB_PERIODIC_CFG", "Packet policy must be sealed before execution")
    packet_profile = length_policy.get_profile();
    profile_id = length_policy.get_profile_id();
    policy_limits = length_policy.get_ledger();
    if (!(p_sequencer.cfg.speed === packet_profile.speed) || !(short_bytes === 13) ||
        !(transfer_timeout === USB_FS_PERIODIC_TRANSFER_TIMEOUT)) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy requires its fixed speed, original short13 and unchanged periodic timeout")
    end
    if (init_sequence == null || in_endpoint == null || out_endpoint == null ||
        p_sequencer.cfg.ep0_out_cfg == null || p_sequencer.cfg.ep0_in_cfg == null) begin
      `uvm_fatal("USB_PERIODIC_CFG", "Packet policy init and endpoint configurations must exist")
      return;
    end
    foreach (p_sequencer.cfg.endpoint_cfgs[index]) begin
      usb_endpoint_cfg endpoint;

      endpoint = p_sequencer.cfg.endpoint_cfgs[index];
      if (endpoint == in_endpoint || endpoint == out_endpoint) begin
        if (!(endpoint.transfer_type === packet_profile.transfer_type) || !(endpoint.max_packet_size === packet_profile.mps) ||
            !(endpoint.interval === packet_profile.interval) || !(endpoint.isoc_mult_valid === 1'b1) || !(endpoint.isoc_mult === 0)) begin
          `uvm_fatal("USB_PERIODIC_CFG", "Packet policy requires paired ordinary endpoints matching the preconstructed profile")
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
    void'(endpoint_entry(1'b0, 1'b0, packet_profile.mps, 32'h1000));
    void'(endpoint_entry(1'b0, 1'b0, packet_profile.mps, 32'h2000));
    for (int index = 4; index < 6; index++) begin
      retired_address = starts[index] + 64'(GUARD_BYTES) + policy_limits.allocation_bytes;
      if ($isunknown(retired_address) || retired_address > 64'hffff_ffff) begin
        `uvm_fatal("USB_PERIODIC_CFG", "Packet policy retired pointer cannot be represented without truncation")
      end
      void'(endpoint_entry(1'b0, 1'b0, 0, 32'(retired_address)));
    end
    `uvm_info("USB_PERIODIC", $sformatf("Packet preflight accepted %s: allocation=%0d Q=%0d operation_bound=%0t scenario_default=%0t",
      profile_id.name(), policy_limits.allocation_bytes, policy_limits.accesses_per_packet,
      policy_limits.operation_timeout, policy_limits.scenario_timeout), UVM_LOW)
  endfunction

  // Never round a remaining absolute deadline up when passing a time-valued bound.
  function time policy_wait_bound(realtime deadline);
    realtime remaining;
    time bound;

    remaining = deadline - $realtime;
    if (usb_time_ps($realtime) >= usb_time_ps(deadline)) begin
      `uvm_fatal("USB_PERIODIC", "Packet operation deadline expired before its next wait")
      return 0;
    end
    if (remaining >= realtime'(transfer_timeout)) return transfer_timeout;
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
    read_endpoint_entry(in_endpoint, entry);
    if (!(entry.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Packet cleanup found active EP1 IN")
    read_endpoint_entry(out_endpoint, entry);
    if (!(entry.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Packet cleanup found active EP1 OUT")
    clear_endpoint_interrupt(in_endpoint);
    clear_endpoint_interrupt(out_endpoint);
    endpoint_mask = in_endpoint.csr_bit_mask() | out_endpoint.csr_bit_mask();
    enable_mask = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.INTEN.EP_INT_EN, endpoint_mask);
    // This shared read also settles the existing raw USB_AXI_X assertion actions.
    read_packet_layout_register("Periodic cleanup INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, observed);
    restored = (observed & ~enable_mask) | (saved_interrupts & enable_mask);
    ral_write32("Periodic restore INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, restored);
    read_packet_layout_register("Periodic restored INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, observed);
    if (!(observed === restored)) `uvm_fatal("USB_PERIODIC", "Packet INTEN restoration changed or lost interrupt enables")
    read_packet_layout_register("Periodic cleanup INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, observed);
    if (!((observed & endpoint_mask) === 32'b0)) `uvm_fatal("USB_PERIODIC", "Packet EP1 status remains pending after cleanup")
    `uvm_info("USB_PERIODIC", "Packet cleanup completed: both entries inactive, saved EP1 INTEN restored, EP1 status clear", UVM_LOW)
  endtask

  // Prepare one buffer before submitting a native periodically scheduled transfer.
  task service_packet(usb_endpoint_cfg endpoint, int unsigned bytes, logic [7:0] base);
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
    if (length_policy != null) begin
      read_endpoint_entry(endpoint, armed);
      if (!(armed.active === 1'b0)) `uvm_fatal("USB_PERIODIC", "Cannot prepare a hardware-owned packet buffer")
      `uvm_info("USB_PERIODIC", $sformatf("Starting checked packet %0d/%0d: %s bytes=%0d; preparing retired buffer",
        checked_packets + 1, policy_limits.logical_operations, endpoint.short_name(), bytes), UVM_LOW)
    end
    address = endpoint.direction == USB_DIRECTION_IN ? 32'h2000 : 32'h1000;
    prepare_packet_buffer(address, endpoint.max_packet_size, bytes, base, endpoint.direction == USB_DIRECTION_IN);
    clear_endpoint_interrupt(endpoint);
    // Keep OUT capacity above a short payload so residual ownership is checked.
    arm_endpoint(endpoint, endpoint.direction == USB_DIRECTION_OUT ? endpoint.max_packet_size : bytes, address, armed);
    host_sequence = usb_periodic_host_seq::type_id::create("host_sequence");
    host_sequence.target_endpoint = endpoint;
    host_sequence.speed = p_sequencer.cfg.speed;
    host_sequence.device_address = p_sequencer.cfg.device_address;
    host_sequence.payload_byte_count = bytes;
    host_sequence.payload_base = base;
    host_sequence.transfer_timeout = transfer_timeout;
    host_sequence.transfer_label = $sformatf("%s %s bytes=%0d", endpoint.transfer_type.name(), endpoint.short_name(), bytes);
    host_sequence.scheduling_host = service_host;
    host_sequence.scheduling_configuration = service_configuration;
    host_sequence.scheduling_status = service_status;
    host_sequence.scheduling_epoch = service_epoch;
    host_sequence.scheduling_key = service_key;
    host_sequence.minimum_clock = current_clock;
    host_sequence.floor_valid = service_floors[service_key].valid;
    host_sequence.next_eligible = service_floors[service_key].next_eligible;
    if (length_policy != null) begin
      deadline = $realtime + policy_limits.operation_timeout;
      operation_done = 1'b0;
      `uvm_info("USB_PERIODIC", $sformatf("Submitting native packet %0d with one completion/IRQ/retirement deadline=%0t",
        checked_packets + 1, deadline), UVM_LOW)
      fork
        begin
          fork
            begin
              host_sequence.transfer_timeout = policy_wait_bound(deadline);
              host_sequence.start(p_sequencer.host_sequencer);
              if (!(host_sequence.completed === 1'b1)) `uvm_fatal("USB_PERIODIC", "Native periodic transfer incomplete")
              `uvm_info("USB_PERIODIC", "Native completion/response checked; waiting for IRQ and exact retirement", UVM_LOW)
              wait_for_endpoint_interrupt(endpoint, policy_wait_bound(deadline));
              retirement_deadline = $realtime + policy_wait_bound(deadline);
              check_packet_retired_until(endpoint, armed, bytes, retirement_deadline, "Periodic packet");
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
    end
    check_packet_buffer(address, endpoint.max_packet_size, bytes, base, endpoint.direction == USB_DIRECTION_IN, "Periodic packet");
    sample_service_epoch(current_clock);
    if ($isunknown(current_clock)) return;
    if (!(bound_service_key(endpoint) === service_key) || !(host_sequence.window_completed === 1'b1) ||
        !(host_sequence.completed === 1'b1) || !(host_sequence.scheduling_epoch === service_epoch) ||
        !(host_sequence.scheduling_key === service_key) || $isunknown(host_sequence.clock_at_completion) ||
        current_clock < host_sequence.clock_at_completion) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Cannot commit a failed, foreign or clock-inconsistent ordinary service completion")
      return;
    end
    reports = uvm_report_server::get_server();
    if (!(reports.get_severity_count(UVM_ERROR) === 0) || !(reports.get_severity_count(UVM_FATAL) === 0)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Ordinary service floor requires all native/IRQ/retirement/payload/guard checks to pass")
      return;
    end
    unit_ticks = service_speed === USB_SPEED_FULL ? 64'd8 : 64'd1;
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
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Committed checked epoch=%0d key=%03h Cdone=%0d Cnow=%0d next_floor=%0d after native/response/IRQ/memory checks",
      service_epoch, service_key, host_sequence.clock_at_completion, current_clock, next_floor), UVM_LOW)
  endtask

  // Run immutable plan rows through the existing packet executor, retaining distinct checked/native and predicted wire totals.
  task run_policy_packets(usb_endpoint_cfg in_endpoint, usb_endpoint_cfg out_endpoint);
    for (int unsigned index = 0; index < length_policy.case_count(); index++) begin
      usb_length_policy::case_t request;
      usb_endpoint_cfg endpoint;

      request = length_policy.get_case(index);
      endpoint = request.direction === USB_DIRECTION_IN ? in_endpoint : out_endpoint;
      if (!(request.logical_bytes === request.packet_bytes) || !(request.logical_bytes === request.native_intended_bytes) ||
          !(request.logical_bytes === request.expected_actual_bytes) || !(request.native_transfers === 1) ||
          !(request.responses === 1) || !(request.entries === 1) || !(request.data_packets === 1) || !(request.service_intervals === 1)) begin
        `uvm_fatal("USB_PERIODIC_CFG", "B1 packet executor cannot consume a stream/HB/zero plan row")
      end
      `uvm_info("USB_PERIODIC", $sformatf("Plan row=%0d/%0d sampled=%0b draw=%0d class=%s %s L=%0d base=%02h arm/residual=%0d/%0d pointer_units=%0d",
        index + 1, length_policy.case_count(), request.sampled, request.draw_ordinal, request.length_class.name(),
        endpoint.short_name(), request.logical_bytes, request.payload_base, request.armed_bytes, request.residual_bytes, request.pointer_units), UVM_LOW)
      service_packet(endpoint, request.logical_bytes, request.payload_base);
      checked_packets++;
      checked_native++;
      checked_responses++;
      checked_entries++;
      checked_payload_bytes += 64'(request.expected_actual_bytes);
      if (request.sampled) begin
        sampled_packets++;
        sampled_directions[request.direction === USB_DIRECTION_IN ? 0 : 1]++;
        sampled_classes[request.length_class]++;
      end else begin
        if (index >= usb_length_policy::ANCHOR_COUNT) `uvm_fatal("USB_PERIODIC_CFG", "Anchors must precede sampled plan rows")
        checked_anchors[index] = 1'b1;
      end
      `uvm_info("USB_PERIODIC", $sformatf("Plan row checked: logical/native/responses/entries=%0d/%0d/%0d/%0d bytes=%0d; credit awaits cleanup",
        checked_packets, checked_native, checked_responses, checked_entries, checked_payload_bytes), UVM_LOW)
    end
  endtask

  // Enumerate once, then select either unchanged legacy traffic or the single enabled policy plan.
  virtual task body();
    usb_init_seq init_sequence;
    usb_endpoint_cfg in_endpoint;
    usb_endpoint_cfg out_endpoint;
    logic [31:0] saved_interrupts;
    uvm_report_server reports;

    close_service_epoch();
    completed = 1'b0;
    `uvm_info("USB_PERIODIC", "Starting ordinary periodic scenario; running shared enumeration", UVM_LOW)
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    if (length_policy != null) begin
      checked_packets = 0;
      checked_payload_bytes = 0;
      checked_native = 0;
      checked_responses = 0;
      checked_entries = 0;
      sampled_packets = 0;
      checked_anchors = '0;
      foreach (sampled_directions[index]) sampled_directions[index] = 0;
      foreach (sampled_classes[index]) sampled_classes[index] = 0;
      validate_policy_layout(init_sequence, get_endpoint(1, USB_DIRECTION_IN), get_endpoint(1, USB_DIRECTION_OUT));
    end
    init_sequence.start(m_sequencer, this);
    if (!init_sequence.completed) `uvm_fatal("USB_PERIODIC", "Enumeration incomplete")
    in_endpoint = get_endpoint(1, USB_DIRECTION_IN);
    out_endpoint = get_endpoint(1, USB_DIRECTION_OUT);
    if (!(in_endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
        in_endpoint.transfer_type != out_endpoint.transfer_type ||
        short_bytes == 0 || short_bytes >= in_endpoint.max_packet_size || short_bytes >= out_endpoint.max_packet_size) begin
      `uvm_fatal("USB_PERIODIC", "Require ordinary periodic IN/OUT endpoints and a useful short payload")
    end
    begin_service_epoch(init_sequence, in_endpoint, out_endpoint);
    if (!service_epoch_open) return;
    if (length_policy != null) begin
      if ($isunknown({init_sequence.current_configuration, init_sequence.current_alternate_setting}) ||
          init_sequence.current_configuration === 0 ||
          (in_endpoint.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS && init_sequence.current_alternate_setting === 0)) begin
        `uvm_fatal("USB_PERIODIC", "Packet policy requires completed configuration and any required active alternate")
      end
      `uvm_info("USB_PERIODIC", "Shared enumeration/speed/required alternate checks completed; saving policy before packet plan", UVM_LOW)
      read_packet_layout_register("Periodic saved INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_interrupts);
    end
    enable_endpoint_interrupt(in_endpoint);
    enable_endpoint_interrupt(out_endpoint);
    if (length_policy == null) begin
      service_packet(in_endpoint, in_endpoint.max_packet_size, 8'h91);
      service_packet(out_endpoint, out_endpoint.max_packet_size, 8'h21);
      service_packet(in_endpoint, short_bytes, 8'hb1);
      service_packet(out_endpoint, short_bytes, 8'h41);
      completed = 1'b1;
      `uvm_info("USB_PERIODIC", "Full/short IN and OUT packets verified under native periodic scheduling", UVM_LOW)
    end else begin
      run_policy_packets(in_endpoint, out_endpoint);
      if (!(checked_packets === policy_limits.logical_operations) || !(checked_native === policy_limits.native_transfers) ||
          !(checked_responses === policy_limits.responses) || !(checked_entries === policy_limits.entries) ||
          !(checked_payload_bytes === length_policy.payload_bytes()) || !(&checked_anchors === 1'b1) ||
          !(sampled_packets === length_policy.sample_count()) ||
          !(sampled_directions[0] === length_policy.sample_count() / 2) ||
          !(sampled_directions[1] === length_policy.sample_count() / 2)) begin
        `uvm_fatal("USB_PERIODIC", "Checked plan/native/response/entry/byte/anchor/stratified counts are incomplete")
      end
      cleanup_length_policy(in_endpoint, out_endpoint, saved_interrupts);
      reports = uvm_report_server::get_server();
      if (!(reports.get_severity_count(UVM_ERROR) === 0) || !(reports.get_severity_count(UVM_FATAL) === 0)) begin
        `uvm_fatal("USB_PERIODIC", "Packet policy credit requires zero UVM errors/fatals after settled cleanup")
        return;
      end
      foreach (sampled_classes[index]) begin
        usb_length_policy::class_e bucket;
        string disposition;

        bucket = usb_length_policy::class_e'(index);
        if (length_policy.class_size(bucket) === 0) disposition = "REMOVED_EMPTY";
        else if (length_policy.sample_count() === 0) disposition = "SWEEP_ONLY_UNSAMPLED";
        else disposition = sampled_classes[index] === 0 ? "UNHIT_NO_QUOTA" : "CHECKED";
        `uvm_info("USB_PERIODIC", $sformatf("Post-cleanup sampled class=%s checked=%0d disposition=%s; N0 is sweep-only",
          bucket.name(), sampled_classes[index], disposition), UVM_LOW)
      end
      completed = 1'b1;
      `uvm_info("USB_PERIODIC", $sformatf("%s credit: anchors=8 sampled=%0d IN/OUT=%0d/%0d checked logical/native/responses/entries=%0d/%0d/%0d/%0d bytes=%0d",
        usb_length_policy::VERSION, sampled_packets, sampled_directions[0], sampled_directions[1],
        checked_packets, checked_native, checked_responses, checked_entries, checked_payload_bytes), UVM_LOW)
      `uvm_info("USB_PERIODIC", $sformatf("Expected DATA=%0d occupied services=%0d; actual DATA/service IDs require native packet traces, not request credit",
        policy_limits.data_packets, policy_limits.service_intervals), UVM_LOW)
    end
  endtask
endclass
