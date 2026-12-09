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

`uvm_analysis_imp_decl(_periodic_observed)
`uvm_analysis_imp_decl(_periodic_command)

// Compare actual accepted DUT traffic and SOF service progression; native VIP owns protocol legality checks.
class usb_periodic_service_checker extends uvm_scoreboard;
  `uvm_component_utils(usb_periodic_service_checker)

  typedef bit [11:0] endpoint_key_t;
  typedef struct {
    usb_periodic_service_cmd expected;
    longint unsigned data_packets;
    longint unsigned services;
    longint unsigned wire_bytes;
    longint unsigned last_sof;
    int unsigned packets_this_service;
    bit finish_requested;
    bit complete;
    bit failed;
  } service_state_t;

  uvm_analysis_imp_periodic_observed#(usb_periodic_traffic_item, usb_periodic_service_checker) observed_export;
  uvm_analysis_imp_periodic_command#(usb_periodic_service_cmd, usb_periodic_service_checker) command_export;
  uvm_analysis_port#(usb_periodic_traffic_item) checked;
  protected usb_env_cfg cfg;
  protected service_state_t states[endpoint_key_t];
  protected bit epoch_open;
  protected longint unsigned epoch;
  protected longint unsigned last_sof[endpoint_key_t];
  protected longint unsigned matched_packets;
  protected longint unsigned matched_services;
  protected longint unsigned matched_bytes;
  protected longint unsigned completed_operations;
  protected longint unsigned mismatches;
  protected longint unsigned unexpected_data;
  protected longint unsigned epoch_packets;
  protected longint unsigned epoch_services;
  protected longint unsigned epoch_bytes;

  covergroup observed_traffic_cg with function sample(usb_periodic_traffic_item item);
    option.per_instance = 1;
    direction: coverpoint item.direction;
    transfer_type: coverpoint item.transfer_type;
    payload_size: coverpoint item.byte_count {
      bins zero = {0};
      bins short_payload = {[1:63]};
      bins packet64 = {64};
      bins intermediate = {[65:1023]};
      bins packet1024 = {1024};
    }
    direction_x_type_x_size: cross direction, transfer_type, payload_size;
  endgroup

  // Keep checking and fanout independent of active/passive native driving.
  function new(string name = "usb_periodic_service_checker", uvm_component parent = null);
    super.new(name, parent);
    observed_export = new("observed_export", this);
    command_export = new("command_export", this);
    checked = new("checked", this);
    observed_traffic_cg = new();
    epoch_open = 1'b0;
    epoch = 0;
    matched_packets = 0;
    matched_services = 0;
    matched_bytes = 0;
    completed_operations = 0;
    mismatches = 0;
    unexpected_data = 0;
    epoch_packets = 0;
    epoch_services = 0;
    epoch_bytes = 0;
  endfunction

  // Receive the same typed instance context as the authoritative passive monitor.
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(usb_env_cfg)::get(this, "", "cfg", cfg) || cfg == null)
      `uvm_fatal("USB_PERIODIC_CHECK", "Missing typed environment configuration")
    `uvm_info("USB_PERIODIC_CHECK", $sformatf("DUT service checker configured: source=%s progress_interval=%0d",
      cfg.periodic_source_id, cfg.periodic_progress_interval), UVM_LOW)
  endfunction

  // Count only outstanding expectations; completed records retain their endpoint's service-order context.
  protected function int unsigned pending_operations();
    int unsigned pending;

    pending = 0;
    foreach (states[key]) if (!states[key].complete) pending++;
    return pending;
  endfunction

  // Results are fresh objects, not mutations of a producer's command or native payload.
  protected function void emit_result(usb_periodic_traffic_item::kind_e kind, longint unsigned operation_id,
                                      longint unsigned packets, longint unsigned services, longint unsigned bytes,
                                      bit checks_complete, endpoint_key_t key = '0);
    usb_periodic_traffic_item result;

    result = usb_periodic_traffic_item::type_id::create("service_result");
    result.kind = kind;
    result.source = cfg.periodic_source_id;
    result.epoch = epoch;
    result.operation_id = operation_id;
    result.data_packets = packets;
    result.service_intervals = services;
    result.wire_bytes = bytes;
    result.checks_complete = checks_complete;
    if (kind === usb_periodic_traffic_item::SERVICE_CHECKED) begin
      result.device_address = key[11:5];
      result.endpoint_number = key[4:1];
      result.direction = key[0] ? USB_DIRECTION_IN : USB_DIRECTION_OUT;
      result.transfer_type = states[key].expected.transfer_type;
    end
    checked.write(result);
  endfunction

  // Drain only after all expected actual DATA/services/bytes and the caller's explicit joined-consumer boundary.
  protected function void try_complete(endpoint_key_t key);
    if (!states[key].finish_requested || states[key].complete ||
        !(states[key].data_packets === states[key].expected.data_packets) ||
        !(states[key].services === states[key].expected.service_intervals) ||
        !(states[key].wire_bytes === states[key].expected.wire_bytes)) return;
    states[key].complete = 1'b1;
    completed_operations++;
    emit_result(usb_periodic_traffic_item::SERVICE_CHECKED, states[key].expected.operation_id,
      states[key].data_packets, states[key].services, states[key].wire_bytes, !states[key].failed, key);
    if (completed_operations === 1 || completed_operations % cfg.periodic_progress_interval === 0)
      `uvm_info("USB_PERIODIC_CHECK", $sformatf("DUT service checkpoint: operations=%0d DATA=%0d services=%0d bytes=%0d mismatches=%0d pending=%0d",
        completed_operations, matched_packets, matched_services, matched_bytes, mismatches, pending_operations()), UVM_LOW)
  endfunction

  // Typed lifecycle commands choose stimulus scope; they never create observed service credit.
  function void write_periodic_command(usb_periodic_service_cmd command);
    endpoint_key_t key;
    service_state_t fresh;

    if (command == null || command.source != cfg.periodic_source_id || command.epoch === 0) begin
      `uvm_fatal("USB_PERIODIC_CHECK", "Observation command has no bound source/epoch")
      return;
    end
    if (command.kind === usb_periodic_service_cmd::OPEN_EPOCH) begin
      if (epoch_open || pending_operations() != 0) begin
        `uvm_fatal("USB_PERIODIC_CHECK", "Cannot replace a live or undrained DUT service epoch")
        return;
      end
      states.delete();
      last_sof.delete();
      epoch = command.epoch;
      epoch_open = 1'b1;
      epoch_packets = 0;
      epoch_services = 0;
      epoch_bytes = 0;
      `uvm_info("USB_PERIODIC_CHECK", $sformatf("Opened DUT observation epoch=%0d source=%s; no request-derived service credit",
        epoch, cfg.periodic_source_id), UVM_LOW)
      emit_result(usb_periodic_traffic_item::EPOCH_CHECKED, 0, 0, 0, 0, 1'b1);
      return;
    end
    if (!epoch_open || !(command.epoch === epoch)) begin
      `uvm_fatal("USB_PERIODIC_CHECK", "Observation command belongs to no active DUT service epoch")
      return;
    end
    if (command.kind === usb_periodic_service_cmd::CLOSE_EPOCH) begin
      if (pending_operations() != 0) begin
        `uvm_error("USB_PERIODIC_CHECK", "DUT observation epoch cannot close with missing DATA/service/byte checks")
        return;
      end
      epoch_open = 1'b0;
      `uvm_info("USB_PERIODIC_CHECK", $sformatf("DUT epoch=%0d drained: operations=%0d DATA=%0d services=%0d bytes=%0d mismatches=%0d pending=0",
        epoch, completed_operations, epoch_packets, epoch_services, epoch_bytes, mismatches), UVM_LOW)
      emit_result(usb_periodic_traffic_item::EPOCH_CHECKED, 0, epoch_packets, epoch_services, epoch_bytes, mismatches === 0);
      return;
    end
    key = {command.device_address, command.endpoint_number, (command.direction === USB_DIRECTION_IN)};
    if (command.kind === usb_periodic_service_cmd::EXPECT_SERVICE) begin
      if ((states.exists(key) && !states[key].complete) || command.operation_id === 0 || command.mps === 0 ||
          command.transactions === 0 || command.data_packets === 0 || command.service_intervals === 0) begin
        `uvm_fatal("USB_PERIODIC_CHECK", "DUT service expectation overlaps a pending operation or has no finite traffic contract")
        return;
      end
      fresh = '{expected:null, default:0};
      if (!$cast(fresh.expected, command.clone())) begin
        `uvm_fatal("USB_PERIODIC_CHECK", "Cannot retain typed immutable DUT service expectation")
        return;
      end
      states[key] = fresh;
    end else if (command.kind === usb_periodic_service_cmd::FINISH_SERVICE) begin
      if (!states.exists(key) || states[key].complete || !(states[key].expected.operation_id === command.operation_id)) begin
        `uvm_fatal("USB_PERIODIC_CHECK", "Joined-consumer drain has no matching pending DUT service")
        return;
      end
      states[key].finish_requested = 1'b1;
      `uvm_info("USB_PERIODIC_CHECK",
        $sformatf("Draining actual DUT traffic epoch=%0d operation=%0d key=%03h DATA=%0d/%0d services=%0d/%0d bytes=%0d/%0d",
          epoch, command.operation_id, key, states[key].data_packets, states[key].expected.data_packets,
          states[key].services, states[key].expected.service_intervals, states[key].wire_bytes, states[key].expected.wire_bytes),
          command.operation_id === 1 ? UVM_LOW : UVM_HIGH)
      try_complete(key);
    end
  endfunction

  // Check real accepted DATA and occupied SOF slots; legal NAK retries never create data/service credit.
  function void write_periodic_observed(usb_periodic_traffic_item item);
    endpoint_key_t key;
    int unsigned expected_bytes;
    int unsigned remaining;
    int first_bad_index;
    logic [7:0] first_bad_actual;
    logic [7:0] first_bad_expected;
    bit mismatch;

    if (item == null || item.source != cfg.periodic_source_id) begin
      `uvm_fatal("USB_PERIODIC_CHECK", "Passive DUT observation has no matching instance source")
      return;
    end
    if (item.kind === usb_periodic_traffic_item::OBSERVED_RESET) begin
      if (epoch_open) begin
        mismatches++;
        foreach (states[key_index]) if (!states[key_index].complete) states[key_index].failed = 1'b1;
        `uvm_error("USB_PERIODIC_CHECK", "Reset interrupted an open DUT service epoch; completion credit is invalid")
      end
      return;
    end
    if (item.kind != usb_periodic_traffic_item::ACCEPTED_DATA) return;
    key = {item.device_address, item.endpoint_number, (item.direction === USB_DIRECTION_IN)};
    if (!epoch_open || !states.exists(key) || states[key].complete) begin
      mismatches++;
      unexpected_data++;
      `uvm_error("USB_PERIODIC_CHECK", $sformatf("Unexpected actual periodic DATA: source=%s key=%03h SOF=%0d bytes=%0d",
        item.source, key, item.sof_index, item.byte_count))
      return;
    end
    mismatch = 1'b0;
    first_bad_index = -1;
    remaining = states[key].wire_bytes <= states[key].expected.wire_bytes ?
      states[key].expected.wire_bytes - states[key].wire_bytes : 0;
    expected_bytes = remaining > states[key].expected.mps ? states[key].expected.mps : remaining;
    if (!(item.transfer_type === states[key].expected.transfer_type) || !(item.byte_count === expected_bytes) ||
        !(item.bytes.size() === item.byte_count) || item.sof_index === 0 ||
        states[key].data_packets >= states[key].expected.data_packets) mismatch = 1'b1;
    if (states[key].data_packets === 0 || !(item.sof_index === states[key].last_sof)) begin
      if ((last_sof.exists(key) && item.sof_index <= last_sof[key]) || item.sof_index < states[key].last_sof) mismatch = 1'b1;
      states[key].services++;
      states[key].packets_this_service = 0;
      states[key].last_sof = item.sof_index;
      last_sof[key] = item.sof_index;
      matched_services++;
      epoch_services++;
    end
    states[key].packets_this_service++;
    if (states[key].packets_this_service > states[key].expected.transactions ||
        states[key].services > states[key].expected.service_intervals) mismatch = 1'b1;
    if (item.direction === USB_DIRECTION_IN) begin
      foreach (item.bytes[index]) begin
        logic [7:0] expected;

        expected = usb_packet_pattern_byte(states[key].expected.payload_base, states[key].wire_bytes + index,
          states[key].expected.mps, states[key].expected.payload_packet_stride);
        if (!(item.bytes[index] === expected)) begin
          mismatch = 1'b1;
          if (first_bad_index < 0) begin
            first_bad_index = index;
            first_bad_actual = item.bytes[index];
            first_bad_expected = expected;
          end
        end
      end
    end
    states[key].data_packets++;
    states[key].wire_bytes += item.byte_count;
    matched_packets++;
    matched_bytes += item.byte_count;
    epoch_packets++;
    epoch_bytes += item.byte_count;
    observed_traffic_cg.sample(item);
    if (mismatch) begin
      states[key].failed = 1'b1;
      mismatches++;
      `uvm_error("USB_PERIODIC_CHECK",
        $sformatf("DUT DATA/service mismatch epoch=%0d op=%0d key=%03h SOF=%0d bytes/expected=%0d/%0d DATA=%0d services=%0d packets_this_slot=%0d%s",
          epoch, states[key].expected.operation_id, key, item.sof_index, item.byte_count, expected_bytes,
          states[key].data_packets, states[key].services, states[key].packets_this_service,
          first_bad_index < 0 ? "" : $sformatf(" IN stream_byte=%0d actual=%02h expected=%02h",
            states[key].wire_bytes - item.byte_count + first_bad_index, first_bad_actual, first_bad_expected)))
    end
    try_complete(key);
  endfunction

  // Unobserved traffic and incomplete epoch drains remain verification failures even if a sequence returned.
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (epoch_open || pending_operations() != 0)
      `uvm_error("USB_PERIODIC_CHECK", "Final DUT service observation has an open epoch or pending expected traffic")
  endfunction

  // Report actual totals, never expected requests relabeled as observed services.
  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info("USB_PERIODIC_CHECK",
      $sformatf("Final DUT totals: operations=%0d DATA=%0d services=%0d bytes=%0d mismatches=%0d pending_expected=%0d unmatched_actual=%0d epoch_open=%0b",
        completed_operations, matched_packets, matched_services, matched_bytes, mismatches,
        pending_operations(), unexpected_data, epoch_open), UVM_LOW)
  endfunction
endclass
