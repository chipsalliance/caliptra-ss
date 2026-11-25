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

// Shared ordinary interrupt/ISO submission, native service windows and payload checking.
// The VIP owns SOFs and transfer execution; the parent persists cross-item eligibility.
class usb_periodic_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_periodic_host_seq)

  usb_endpoint_cfg target_endpoint;
  usb_speed_e speed = USB_SPEED_HIGH;
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  int unsigned payload_byte_count;
  logic [7:0] payload_base;
  time transfer_timeout = 3ms;
  string transfer_label = "Periodic transfer";

  localparam int unsigned NATIVE_INTERVAL_BITS = 14;
  localparam time NATIVE_MICROFRAME_PERIOD = 125us;
  typedef bit [11:0] service_key_t;

  svt_usb_virtual_sequencer scheduling_host;
  svt_usb_configuration scheduling_configuration;
  svt_usb_status scheduling_status;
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

  // Recheck the bound public source/configuration and ordinary endpoint after arbitration and completion.
  protected task validate_service_context(logic [63:0] lower_bound, string purpose, output logic [63:0] current);
    svt_configuration base_cfg;
    svt_usb_configuration current_cfg;
    svt_usb_status current_status;
    svt_usb_endpoint_configuration native_endpoint;
    int unsigned native_interval;
    logic [11:0] key;

    current = 'x;
    if (scheduling_host == null || scheduling_configuration == null || scheduling_status == null ||
        !(p_sequencer === scheduling_host) || $isunknown(scheduling_epoch) || scheduling_epoch === 0) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": service source/epoch was not bound by the parent"})
      return;
    end
    p_sequencer.get_cfg(base_cfg);
    current_status = p_sequencer.get_shared_status(this);
    if (!$cast(current_cfg, base_cfg)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": native configuration type changed"})
      return;
    end
    if (!(current_cfg === scheduling_configuration) || !(current_cfg === usb_cfg) ||
        !(current_status === scheduling_status) || !(current_status === shared_status)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": native host/configuration/status identity changed inside epoch"})
      return;
    end
    key = endpoint_service_key(device_address, target_endpoint);
    if ($isunknown(key) || !(service_key_t'(key) === scheduling_key) ||
        $isunknown({target_endpoint.max_packet_size, target_endpoint.anchor_index, target_endpoint.transfer_type}) ||
        !((speed === USB_SPEED_FULL && usb_cfg.speed === svt_usb_types::FS) ||
          (speed === USB_SPEED_HIGH && usb_cfg.speed === svt_usb_types::HS)) ||
        !(target_endpoint.interval === 1) || !(target_endpoint.isoc_mult_valid === 1'b1) || !(target_endpoint.isoc_mult === 0)) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": key/profile changed or ordinary n1/bInterval1 admission failed"})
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
        !(native_endpoint.isoc_mult === svt_usb_endpoint_configuration::ISOC_MULT_ZERO) || !(native_endpoint.speed === usb_cfg.speed) ||
        !(native_endpoint.ep_number === target_endpoint.ep_number) ||
        !(native_endpoint.direction === (target_endpoint.direction === USB_DIRECTION_IN ? svt_usb_types::IN : svt_usb_types::OUT)) ||
        !((target_endpoint.transfer_type === USB_TRANSFER_TYPE_INTERRUPT && native_endpoint.ep_type === svt_usb_types::INTERRUPT) ||
          (target_endpoint.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS && native_endpoint.ep_type === svt_usb_types::ISOCHRONOUS))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", {purpose, ": effective native endpoint differs from the ordinary bound profile"})
      return;
    end
    current = read_service_clock(current_cfg, current_status, lower_bound, purpose);
  endtask

  // Queue one prepared packet in a native window selected only after the transfer grant.
  virtual task body();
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

    completed = 1'b0;
    window_completed = 1'b0;
    if (target_endpoint == null || !target_endpoint.anchor_index_valid ||
        !(target_endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
        payload_byte_count == 0 || payload_byte_count > target_endpoint.max_packet_size || $isunknown(payload_base)) begin
      `uvm_fatal(report_id(), "An anchored periodic endpoint and one known packet-sized payload are required")
      return;
    end
    resolve_host_context(1'b1);
    if ((speed == USB_SPEED_FULL) != (usb_cfg.speed == svt_usb_types::FS)) begin
      `uvm_fatal(report_id(), "Periodic transfer speed disagrees with the centrally configured host bus")
      return;
    end
    is_iso = target_endpoint.transfer_type == USB_TRANSFER_TYPE_ISOCHRONOUS;
    aligned_payload = (payload_byte_count % target_endpoint.max_packet_size) == 0;
    if (is_iso) begin
      expected_type = target_endpoint.direction == USB_DIRECTION_IN ?
                      svt_usb_transfer::ISOCHRONOUS_IN_TRANSFER : svt_usb_transfer::ISOCHRONOUS_OUT_TRANSFER;
    end else begin
      expected_type = target_endpoint.direction == USB_DIRECTION_IN ?
                      svt_usb_transfer::INTERRUPT_IN_TRANSFER : svt_usb_transfer::INTERRUPT_OUT_TRANSFER;
    end
    ep_number = 4'(target_endpoint.ep_number);
    transfer = svt_usb_transfer::type_id::create("periodic_transfer");
    `uvm_info(report_id(), $sformatf("%s queueing %s bytes=%0d address=%0d speed=%s; native window follows grant",
      transfer_label, target_endpoint.short_name(), payload_byte_count, device_address, speed.name()), UVM_LOW)
    begin_transfer_watch(transfer_label, transfer_timeout);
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
    if (window_begin < clock_at_grant + 64'd2 || window_begin - clock_at_grant > unit_ticks + 64'd1 ||
        !(window_end - clock_at_grant < 64'(usb_cfg.local_host_cfg.uframe_rollover_tolerance))) begin
      `uvm_fatal("USB_PERIODIC_SCHED", "Native window is outside the single-outstanding lead/rollover-tolerance contract")
      return;
    end
    // Only the native scheduling interface is modulo14; parent arithmetic retains the full host clock.
    native_begin = int'(window_begin[NATIVE_INTERVAL_BITS-1:0]);
    native_end = int'(window_end[NATIVE_INTERVAL_BITS-1:0]);
    `uvm_info("USB_PERIODIC_SCHED",
      $sformatf("Granted epoch=%0d key=%03h C=%0d floor_valid=%0b floor=%0d U=%0d B/E=%0d/%0d native14=%0d/%0d",
        scheduling_epoch, scheduling_key, clock_at_grant, floor_valid, next_eligible, unit_ticks,
        window_begin, window_end, native_begin, native_end), UVM_LOW)
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(0, target_endpoint.anchor_index, 0);
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    transfer.reasonable_end_uframe_bus_interval.constraint_mode(0);
    if (target_endpoint.direction == USB_DIRECTION_OUT) begin
      transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
      transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    end
    // USB2 DATA0 is the public {first,last}={0,1} mapping, not {1,1}.
    if (!transfer.randomize() with {
          xfer_type == local::expected_type;
          device_address == local::device_address;
          endpoint_number == local::ep_number;
          payload_intended_byte_count == local::payload_byte_count;
          local::aligned_payload -> aligned_transfer_ends_with_zero_length == 0;
          inter_transfer_delay_longint == 0;
          local::is_iso -> first_isoc_transaction == 0;
          local::is_iso -> last_isoc_transaction == 1;
          force_extra_isoc == 0;
          start_uframe_bus_interval == local::native_begin;
          end_uframe_bus_interval == local::native_end;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", transfer_label))
      return;
    end
    if (target_endpoint.direction == USB_DIRECTION_OUT) begin
      for (int unsigned index = 0; index < payload_byte_count; index++) transfer.payload.data[index] = payload_base + index;
    end
    finish_item(transfer);
    drain_transfer_response(transfer);
    end_transfer_watch(completion);
    check_transfer_correlation(transfer_label, transfer, completion);
    if (!cast_completed_transfer(completion, observed, reason)) begin
      `uvm_fatal(report_id(), $sformatf("%s completion rejected: %s", transfer_label, reason))
      return;
    end
    if (!(observed.status === svt_sequence_item::ACCEPT) || !(observed.results_status === '0) ||
        !(observed.xfer_type === expected_type) || !(observed.device_address === device_address) ||
        !(observed.endpoint_number === ep_number) || observed.payload == null) begin
      `uvm_fatal(report_id(), $sformatf("%s completion mismatch: status=%s results=%h type=%s address=%0d endpoint=%0d",
        transfer_label, observed.status.name(), observed.results_status, observed.xfer_type.name(), observed.device_address, observed.endpoint_number))
      return;
    end
    if (!(observed.payload.byte_count === payload_byte_count)) begin
      `uvm_fatal(report_id(), "Periodic completion byte count mismatch")
      return;
    end
    if (target_endpoint.direction == USB_DIRECTION_IN) begin
      for (int unsigned index = 0; index < payload_byte_count; index++) begin
        logic [7:0] expected;
        expected = payload_base + index;
        if (!(observed.payload.get_byte_val(index) === expected)) begin
          `uvm_fatal(report_id(), $sformatf("%s IN byte %0d mismatch", transfer_label, index))
          return;
        end
      end
    end
    validate_service_context(window_begin, "After native response/payload checks", clock_at_completion);
    if ($isunknown(clock_at_completion)) return;
    window_completed = 1'b1;
    `uvm_info("USB_PERIODIC_SCHED", $sformatf("Native/response/payload checked epoch=%0d key=%03h B/E=%0d/%0d Cdone=%0d; parent floor remains uncommitted",
      scheduling_epoch, scheduling_key, window_begin, window_end, clock_at_completion), UVM_LOW)
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s accepted with all %0d bytes checked under native periodic scheduling",
      transfer_label, payload_byte_count), UVM_LOW)
  endtask
endclass
