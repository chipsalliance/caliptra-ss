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

// Shared interrupt/ISO submission and native completion/window guards.
// VIP owns execution; the parent joins passive payload checking before persisting eligibility.
class usb_periodic_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_periodic_host_seq)

  usb_endpoint_cfg target_endpoint;
  usb_speed_e speed = USB_SPEED_HIGH;
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  int unsigned payload_byte_count;
  // One logical interrupt stream may require up to three service-sized native requests.
  int unsigned service_count = 1;
  // Only firmware-serviced small-MPS HS interrupt streams may allow legal NAK polls under this absolute deadline.
  realtime firmware_service_deadline = 0.0;
  logic [7:0] payload_base;
  logic [7:0] payload_packet_stride = 8'h00;
  time transfer_timeout = 3ms;
  string transfer_label = "Periodic transfer";

  localparam int unsigned NATIVE_INTERVAL_BITS = 14;
  localparam time NATIVE_MICROFRAME_PERIOD = 125us;
  typedef bit [11:0] service_key_t;

  logic [63:0] scheduling_epoch;
  service_key_t scheduling_key;
  logic [63:0] minimum_clock;
  bit floor_valid;
  logic [63:0] next_eligible;
  logic [63:0] clock_at_grant;
  logic [63:0] window_begin;
  logic [63:0] window_end;
  logic [63:0] clock_at_completion;
  bit window_completed;
  bit require_service_fence;
  bit service_fence_completed;
  int unsigned checked_native_transfers;
  int unsigned checked_responses;

  // Construct a single shared helper for both transfer types and directions.
  function new(string name = "usb_periodic_host_seq");
    super.new(name);
  endfunction

  // Keep the native completion/watch diagnostics component-specific.
  virtual function string report_id();
    return "USB_PERIODIC_HOST";
  endfunction

  // Encode a known protocol key; the owning map is separately bound to its native host/epoch.
  static function logic [11:0] endpoint_service_key(logic [6:0] address, usb_endpoint_cfg endpoint);
    if (endpoint == null) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", "Service key requires an endpoint", uvm_pkg::uvm_root::get())
      return 'x;
    end
    if ($isunknown({address, endpoint.ep_number, endpoint.direction}) || address === 0 ||
        !(endpoint.ep_number inside {[1:15]}) || !(endpoint.direction inside {USB_DIRECTION_IN, USB_DIRECTION_OUT})) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", "Service key requires a known addressed generic endpoint/direction", uvm_pkg::uvm_root::get())
      return 'x;
    end
    return {address, 4'(endpoint.ep_number), (endpoint.direction === USB_DIRECTION_IN)};
  endfunction

  // The documented host counter is int unsigned; derive its limit from the actual public member before arithmetic.
  static function logic [63:0] native_counter_limit(svt_usb_status status);
    if (status == null || status.local_host_status == null) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", "Native host clock status is unavailable", uvm_pkg::uvm_root::get())
      return 'x;
    end
    if (!($bits(status.local_host_status.micro_frame_count) === 32)) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", "Native host counter differs from the documented int unsigned representation", uvm_pkg::uvm_root::get())
      return 'x;
    end
    return (64'd1 << $bits(status.local_host_status.micro_frame_count)) - 64'd1;
  endfunction

  // Read the unwrapped native clock; unexplained reset/backward/full-counter rollover is not a new epoch.
  static function logic [63:0] read_service_clock(svt_usb_configuration cfg, svt_usb_status status,
                                                logic [63:0] lower_bound, string purpose);
    logic [63:0] current;
    logic [63:0] limit;

    if (cfg == null || status == null) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": native configuration/status missing"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    if (cfg.local_host_cfg == null || status.local_host_status == null) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": local host configuration/status missing"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    if (!(cfg.component_type === svt_usb_types::HOST) || !((cfg.speed === svt_usb_types::FS) || (cfg.speed === svt_usb_types::HS)) ||
        !(status.physical_usb_20_working_speed === cfg.speed) || !(status.link_usb_20_state === svt_usb_types::ENABLED) ||
        !((cfg.local_host_cfg.micro_frame_period == usb_vip_cfg_builder::vip_ps(NATIVE_MICROFRAME_PERIOD)) === 1'b1)) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": require enabled matching FS/HS and the supported125us native clock"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    if ($isunknown(cfg.local_host_cfg.uframe_rollover_tolerance) || cfg.local_host_cfg.uframe_rollover_tolerance === 0) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": native rollover tolerance is outside the supported interface"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    limit = native_counter_limit(status);
    if ($isunknown({limit, lower_bound, status.local_host_status.micro_frame_count}) || lower_bound > limit) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": native clock/bound is unknown or unrepresentable"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    current = 64'(status.local_host_status.micro_frame_count);
    if (current < lower_bound) begin
      `uvm_fatal_context("USB_PERIODIC_SCHED", {purpose, ": native clock reset/backward/32-bit rollover inside live epoch"}, uvm_pkg::uvm_root::get())
      return 'x;
    end
    return current;
  endfunction

  // Validate usable native endpoint geometry and clock bounds after arbitration and completion.
  protected task validate_service_context(logic [63:0] lower_bound, string purpose, output logic [63:0] current);
    svt_configuration base_cfg;
    svt_usb_configuration current_cfg;
    svt_usb_status current_status;
    svt_usb_endpoint_configuration native_endpoint;
    int unsigned native_interval;

    current = 'x;
    p_sequencer.get_cfg(base_cfg);
    current_status = p_sequencer.get_shared_status(this);
    if (!$cast(current_cfg, base_cfg)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": native configuration type changed"})
      return;
    end
    if ($isunknown(endpoint_service_key(device_address, target_endpoint)) ||
        $isunknown({target_endpoint.max_packet_size, target_endpoint.anchor_index, target_endpoint.transfer_type}) ||
        !((speed === USB_SPEED_FULL && usb_cfg.speed === svt_usb_types::FS) ||
          (speed === USB_SPEED_HIGH && usb_cfg.speed === svt_usb_types::HS)) ||
        !(target_endpoint.interval === 1) || !(target_endpoint.isoc_mult_valid === 1'b1) ||
        !(target_endpoint.isoc_mult inside {[0:2]}) ||
        (target_endpoint.isoc_mult != 0 && (!(speed === USB_SPEED_HIGH) || !(target_endpoint.max_packet_size === 1024)))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": periodic service admission failed"})
      return;
    end
    if (!(usb_cfg.remote_device_cfg_size === 1) || usb_cfg.remote_device_cfg[0] == null) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": require the bound single direct peer"})
      return;
    end
    if (!(usb_cfg.remote_device_cfg[0].device_address === device_address) ||
        !(target_endpoint.anchor_index < usb_cfg.remote_device_cfg[0].num_endpoints)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": native peer address/endpoint anchor changed"})
      return;
    end
    native_endpoint = usb_cfg.remote_device_cfg[0].endpoint_cfg[target_endpoint.anchor_index];
    if (native_endpoint == null) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": native endpoint configuration missing"})
      return;
    end
    native_interval = speed === USB_SPEED_FULL ? native_endpoint.get_endpoint_cfg_interval(8'(target_endpoint.interval)) : target_endpoint.interval;
    if (!(native_endpoint.max_packet_size === target_endpoint.max_packet_size) || !(native_endpoint.interval === native_interval) ||
        !(int'(native_endpoint.isoc_mult) === target_endpoint.isoc_mult) || !(native_endpoint.speed === usb_cfg.speed) ||
        !(native_endpoint.usb_20_isoc_without_first_last_transaction === target_endpoint.aggregate_isoc_service) ||
        !(native_endpoint.ep_number === target_endpoint.ep_number) ||
        !(native_endpoint.direction === (target_endpoint.direction === USB_DIRECTION_IN ? svt_usb_types::IN : svt_usb_types::OUT)) ||
        !((target_endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT && native_endpoint.ep_type === svt_usb_types::INTERRUPT) ||
          (target_endpoint.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS && native_endpoint.ep_type === svt_usb_types::ISOCHRONOUS))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": effective native endpoint differs from the ordinary bound profile"})
      return;
    end
    current = read_service_clock(current_cfg, current_status, lower_bound, purpose);
  endtask

  // Wait beyond the entire granted service before software ownership/redzone observation, under the original host deadline.
  protected task wait_service_fence(realtime deadline);
    realtime remaining;
    logic [63:0] fenced_clock;

    remaining = deadline - $realtime;
    if (usb_time_ps($realtime) >= usb_time_ps(deadline)) begin
      `uvm_fatal("USB_PERIODIC_FENCE", "Host deadline expired before the service-interval fence")
      return;
    end
    `uvm_info("USB_PERIODIC_FENCE", $sformatf("Waiting for native clock beyond window_end=%0d before memory/reclaim; deadline=%0t",
      window_end, deadline), UVM_LOW)
    fork
      begin
        fork
          begin
            wait (64'(shared_status.local_host_status.micro_frame_count) > window_end);
            validate_service_context(window_end + 1, "After complete service-interval fence", fenced_clock);
            service_fence_completed = !$isunknown(fenced_clock) && usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin
            #(remaining);
          end
        join_any
        disable fork;
      end
    join
    if (!(service_fence_completed === 1'b1)) begin
      `uvm_fatal("USB_PERIODIC_FENCE", "Native service-interval fence did not complete before the original host deadline")
      return;
    end
    `uvm_info("USB_PERIODIC_FENCE", $sformatf("Complete service-interval fence observed: clock=%0d > end=%0d; architectural checks may proceed",
      fenced_clock, window_end), UVM_LOW)
  endtask

  // Submit one service-sized native consumer; the logical stream owns the unchanged absolute deadline.
  protected task submit_native_service(int unsigned service_bytes, int unsigned stream_offset, int unsigned native_index,
                                       realtime host_deadline, output bit native_completed);
    svt_usb_transfer transfer;
    svt_usb_transfer observed;
    uvm_object completion;
    svt_usb_transfer::transfer_type_enum expected_type;
    bit [3:0] ep_number;
    string reason;
    bit is_iso;
    bit aligned_payload;
    logic [63:0] unit_ticks;
    logic [63:0] candidate;
    logic [63:0] counter_limit;
    int native_begin;
    int native_end;
    int unsigned intended_bytes;
    bit standalone_zero;
    bit aggregate_iso;
    logic [`SVT_USB_RESULTS_STATUS_SIZE-1:0] expected_results;
    logic [63:0] available_ticks;
    logic [63:0] minimum_window_end;
    realtime remaining;
    time native_timeout;
    int unsigned actual_bytes;

    native_completed = 1'b0;
    window_completed = 1'b0;
    service_fence_completed = 1'b0;
    is_iso = target_endpoint.transfer_type == USB_TRANSFER_TYPE_ISOCHRONOUS;
    aggregate_iso = is_iso && target_endpoint.aggregate_isoc_service;
    if (is_iso && target_endpoint.isoc_mult > 0 && !aggregate_iso)
      `uvm_fatal(report_id(), "Clean HB ISO requires the documented native aggregate-service endpoint API")
    standalone_zero = service_bytes === 0;
    // A nonzero IN request must receive a real ZLP; do not allow an empty request to complete without wire activity.
    intended_bytes = standalone_zero && target_endpoint.direction === USB_DIRECTION_IN ? 1 : service_bytes;
    expected_results = '0;
    expected_results[5] = standalone_zero && target_endpoint.direction === USB_DIRECTION_IN;
    aligned_payload = (service_bytes % target_endpoint.max_packet_size) == 0;
    if (is_iso) begin
      expected_type = target_endpoint.direction == USB_DIRECTION_IN ?
                      svt_usb_transfer::ISOCHRONOUS_IN_TRANSFER : svt_usb_transfer::ISOCHRONOUS_OUT_TRANSFER;
    end else begin
      expected_type = target_endpoint.direction == USB_DIRECTION_IN ?
                      svt_usb_transfer::INTERRUPT_IN_TRANSFER : svt_usb_transfer::INTERRUPT_OUT_TRANSFER;
    end
    ep_number = 4'(target_endpoint.ep_number);
    transfer = svt_usb_transfer::type_id::create("periodic_transfer");
    `uvm_info(report_id(),
      $sformatf("%s native=%0d/%0d queueing %s intended/actual=%0d/%0d offset=%0d aggregate_iso=%0b address=%0d speed=%s",
        transfer_label, native_index + 1, service_count, target_endpoint.short_name(), intended_bytes, service_bytes,
        stream_offset, aggregate_iso, device_address, speed.name()), UVM_LOW)
    remaining = host_deadline - $realtime;
    native_timeout = time'(remaining);
    if (realtime'(native_timeout) > remaining) native_timeout--;
    if (remaining <= 0.0 || native_timeout === 0) begin
      `uvm_fatal(report_id(), "Logical periodic deadline expired before the next native request")
      return;
    end
    begin_transfer_watch(transfer_label, native_timeout);
    start_item(transfer, -1, p_sequencer.xfer_sequencer);
    validate_service_context(minimum_clock, "After native grant", clock_at_grant);
    if ($isunknown(clock_at_grant)) return;
    unit_ticks = speed === USB_SPEED_FULL ? 64'd8 : 64'd1;
    counter_limit = native_counter_limit(shared_status);
    if (clock_at_grant > counter_limit - 64'd2 ||
        (floor_valid && ($isunknown(next_eligible) || next_eligible > counter_limit || !(next_eligible % unit_ticks === 0)))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Native grant clock/floor cannot form a representable ordinary window")
      return;
    end
    candidate = clock_at_grant + 64'd2;
    if (floor_valid && next_eligible > candidate) candidate = next_eligible;
    if (candidate > counter_limit - (unit_ticks - 64'd1)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Native window alignment would overflow the full counter")
      return;
    end
    window_begin = ((candidate + unit_ticks - 64'd1) / unit_ticks) * unit_ticks;
    if (window_begin > counter_limit - (unit_ticks - 64'd1)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Native window end would overflow the full counter")
      return;
    end
    window_end = window_begin + unit_ticks - 64'd1;
    if (require_service_fence && window_end >= counter_limit) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Service fence cannot cross the full native counter rollover inside a live epoch")
      return;
    end
    if (firmware_service_deadline > 0.0) begin
      if (!(speed === USB_SPEED_HIGH) || !(target_endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT) ||
          !(target_endpoint.isoc_mult === 0) || target_endpoint.max_packet_size >= 1024 || service_count <= 1 ||
          usb_time_ps($realtime) >= usb_time_ps(firmware_service_deadline)) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Firmware-service window requires a live small-MPS HS interrupt multi-poll deadline")
        return;
      end
      minimum_window_end = window_end;
      available_ticks = (usb_time_ps(firmware_service_deadline) - usb_time_ps($realtime)) /
        usb_time_ps(realtime'(NATIVE_MICROFRAME_PERIOD));
      if (available_ticks <= 64'd2 || available_ticks - 64'd2 > counter_limit) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Firmware-service deadline has no representable native completion margin")
        return;
      end
      if (clock_at_grant > counter_limit - (available_ticks - 64'd2)) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Firmware-service window would overflow the native full counter")
        return;
      end
      // Reserve a complete125us tick before the unchanged absolute watchdog; native NAK retries cannot extend it.
      window_end = clock_at_grant + available_ticks - 64'd2;
      if (window_end < minimum_window_end) begin
        `uvm_fatal("USB_PERIODIC_SCHED", "Firmware-service window cannot fit this native service before its deadline")
        return;
      end
    end
    if (window_begin < clock_at_grant + 64'd2 || window_begin - clock_at_grant > unit_ticks + 64'd1 ||
        !(window_end - clock_at_grant < 64'(usb_cfg.local_host_cfg.uframe_rollover_tolerance))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Native window is outside the single-outstanding lead/rollover-tolerance contract")
      return;
    end
    // Only the native scheduling interface is modulo14; parent arithmetic retains the full host clock.
    native_begin = int'(window_begin[NATIVE_INTERVAL_BITS-1:0]);
    native_end = int'(window_end[NATIVE_INTERVAL_BITS-1:0]);
    `uvm_info("USB_PERIODIC_SCHED",
      $sformatf("Granted epoch=%0d key=%03h C=%0d floor_valid=%0b floor=%0d U=%0d B/E=%0d/%0d native14=%0d/%0d firmware_deadline=%0t",
        scheduling_epoch, scheduling_key, clock_at_grant, floor_valid, next_eligible, unit_ticks,
        window_begin, window_end, native_begin, native_end, firmware_service_deadline), UVM_LOW)
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(0, target_endpoint.anchor_index, 0);
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    transfer.reasonable_end_uframe_bus_interval.constraint_mode(0);
    // SVT svt_usb_payload requires USER_DEFINED storage for actual received bytes as well as explicit OUT data.
    transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
    transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    // USB2 DATA0 is the public {first,last}={0,1} mapping, not {1,1}.
    if (!transfer.randomize() with {
          xfer_type == local::expected_type;
          device_address == local::device_address;
          endpoint_number == local::ep_number;
          payload_intended_byte_count == local::intended_bytes;
          (local::aligned_payload && !local::standalone_zero) -> aligned_transfer_ends_with_zero_length == 0;
          local::standalone_zero -> aligned_transfer_ends_with_zero_length == 1;
          inter_transfer_delay_longint == 0;
          (local::is_iso && !local::aggregate_iso) -> first_isoc_transaction == 0;
          (local::is_iso && !local::aggregate_iso) -> last_isoc_transaction == 1;
          force_extra_isoc == 0;
          start_uframe_bus_interval == local::native_begin;
          end_uframe_bus_interval == local::native_end;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", transfer_label))
      return;
    end
    if (target_endpoint.direction === USB_DIRECTION_IN) begin
      if (!(transfer.payload.data_generation_algorithm === svt_usb_payload::USER_DEFINED_ALGORITHM) ||
          !(transfer.payload.byte_count === 0) || !(transfer.payload.data.size() === 0)) begin
        `uvm_fatal(report_id(), "Native IN receive storage must be empty USER_DEFINED payload before submission")
        return;
      end
      `uvm_info(report_id(), $sformatf("Empty native IN receive storage prepared: requested=%0d; only received bytes may populate payload",
        intended_bytes), UVM_LOW)
    end
    if (target_endpoint.direction == USB_DIRECTION_OUT) begin
      for (int unsigned index = 0; index < service_bytes; index++)
        transfer.payload.data[index] = usb_packet_pattern_byte(payload_base, stream_offset + index,
          target_endpoint.max_packet_size, payload_packet_stride);
    end
    finish_item(transfer);
    drain_transfer_response(transfer);
    end_transfer_watch(completion);
    check_transfer_correlation(transfer_label, transfer, completion);
    if (!cast_completed_transfer(completion, observed, reason)) begin
      `uvm_fatal(report_id(), $sformatf("%s completion rejected: %s", transfer_label, reason))
      return;
    end
    if (!(observed.status === svt_sequence_item::ACCEPT) || !(observed.results_status === expected_results) ||
        !(observed.xfer_type === expected_type) || !(observed.device_address === device_address) ||
        !(observed.endpoint_number === ep_number) || observed.payload == null) begin
      `uvm_fatal(report_id(), $sformatf("%s completion mismatch: status=%s results/expected=%h/%h type=%s address=%0d endpoint=%0d",
        transfer_label, observed.status.name(), observed.results_status, expected_results,
        observed.xfer_type.name(), observed.device_address, observed.endpoint_number))
      return;
    end
    // Normalize the native transfer window once for either direction; never use the request/container count as actual bytes.
    actual_bytes = observed.payload_byte_count();
    if (target_endpoint.direction == USB_DIRECTION_IN) begin
      if ($isunknown({observed.payload_start_ix, observed.payload_end_ix, actual_bytes}) ||
          observed.payload_start_ix < 0 || observed.payload_end_ix < observed.payload_start_ix ||
          observed.payload_end_ix > observed.payload.data.size() || !(actual_bytes === service_bytes)) begin
        `uvm_fatal(report_id(),
          $sformatf("%s IN receive window/count mismatch: start/end=%0d/%0d stored=%0d actual/expected=%0d/%0d container=%0d requested=%0d",
            transfer_label, observed.payload_start_ix, observed.payload_end_ix, observed.payload.data.size(),
            actual_bytes, service_bytes, observed.payload.byte_count, intended_bytes))
        return;
      end
      // usb_periodic_seq requires passive EXPECT/FINISH and checked drain before logical credit; do not compare these bytes again.
    end else if (!(actual_bytes === service_bytes)) begin
      `uvm_fatal(report_id(), "Periodic OUT transfer window byte count mismatch")
      return;
    end
    if (require_service_fence) wait_service_fence(host_deadline);
    validate_service_context(require_service_fence ? window_end + 1 : window_begin, "After native response/window checks", clock_at_completion);
    if ($isunknown(clock_at_completion)) return;
    window_completed = 1'b1;
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Native/response/window checked epoch=%0d key=%03h B/E=%0d/%0d Cdone=%0d; passive payload/join/floor pending",
      scheduling_epoch, scheduling_key, window_begin, window_end, clock_at_completion), UVM_LOW)
    checked_native_transfers++;
    checked_responses++;
    native_completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s native=%0d/%0d response/window checked bytes=%0d offset=%0d; logical/architectural credit pending",
      transfer_label, checked_native_transfers, service_count, service_bytes, stream_offset), UVM_LOW)
  endtask

  // Preserve one logical payload and native policy while pacing fresh service-sized interrupt consumers through the native scheduler.
  virtual task body();
    int unsigned remaining;
    int unsigned stream_offset;
    int unsigned service_bytes;
    int unsigned aggregate;
    logic [63:0] unit_ticks;
    logic [63:0] limit;
    realtime host_deadline;
    bit native_completed;

    completed = 1'b0;
    window_completed = 1'b0;
    service_fence_completed = 1'b0;
    checked_native_transfers = 0;
    checked_responses = 0;
    if (target_endpoint == null || !target_endpoint.anchor_index_valid ||
        !(target_endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
        target_endpoint.max_packet_size === 0 || !(service_count inside {[1:3]}) ||
        (service_count > 1 && (!(target_endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT) || target_endpoint.isoc_mult != 0)) ||
        payload_byte_count > target_endpoint.max_packet_size * (target_endpoint.isoc_mult + 1) * service_count ||
        $isunknown({payload_base, payload_packet_stride})) begin
      `uvm_fatal(report_id(), "An anchored periodic endpoint and a bounded logical payload are required")
      return;
    end
    aggregate = target_endpoint.max_packet_size * (target_endpoint.isoc_mult + 1);
    if (!(service_count === (payload_byte_count === 0 ? 1 : (payload_byte_count + aggregate - 1) / aggregate))) begin
      `uvm_fatal(report_id(), "Logical periodic payload disagrees with its service-sized native request count")
      return;
    end
    resolve_host_context(1'b1);
    if (!((speed === USB_SPEED_FULL && usb_cfg.speed === svt_usb_types::FS) ||
          (speed === USB_SPEED_HIGH && usb_cfg.speed === svt_usb_types::HS))) begin
      `uvm_fatal(report_id(), "Periodic transfer speed disagrees with the centrally configured host bus")
      return;
    end
    host_deadline = $realtime + transfer_timeout;
    remaining = payload_byte_count;
    stream_offset = 0;
    unit_ticks = speed === USB_SPEED_FULL ? 64'd8 : 64'd1;
    `uvm_info(report_id(), $sformatf("%s logical request starts: bytes=%0d native_services=%0d deadline=%0t; actual DUT service credit is passive",
      transfer_label, payload_byte_count, service_count, host_deadline), UVM_LOW)
    for (int unsigned native_index = 0; native_index < service_count; native_index++) begin
      service_bytes = remaining > aggregate ? aggregate : remaining;
      submit_native_service(service_bytes, stream_offset, native_index, host_deadline, native_completed);
      if (!native_completed) return;
      remaining -= service_bytes;
      stream_offset += service_bytes;
      if (native_index + 1 < service_count) begin
        minimum_clock = clock_at_completion;
        next_eligible = (clock_at_completion / unit_ticks) * unit_ticks;
        limit = native_counter_limit(shared_status);
        if (next_eligible > limit - unit_ticks) begin
          `uvm_fatal("USB_PERIODIC_SCHED", "Logical interrupt stream cannot cross native full-counter rollover")
          return;
        end
        next_eligible += unit_ticks;
        floor_valid = 1'b1;
      end
    end
    if (remaining != 0 || !(checked_native_transfers === service_count) || !(checked_responses === service_count)) begin
      `uvm_fatal(report_id(), "Logical periodic native consumers/responses did not complete their full payload")
      return;
    end
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s logical native consumers joined: native/responses=%0d/%0d bytes=%0d; DUT memory/IRQ/service checks remain",
      transfer_label, checked_native_transfers, checked_responses, payload_byte_count), UVM_LOW)
  endtask
endclass
