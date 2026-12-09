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

`uvm_analysis_imp_decl(_periodic_rx)
`uvm_analysis_imp_decl(_periodic_tx)

// Normalize native decoded USB2 packet observations; VIP retains protocol/CRC/PID checking and all driving.
class usb_periodic_traffic_monitor extends uvm_monitor;
  `uvm_component_utils(usb_periodic_traffic_monitor)

  uvm_analysis_imp_periodic_rx#(svt_usb_packet, usb_periodic_traffic_monitor) rx_export;
  uvm_analysis_imp_periodic_tx#(svt_usb_packet, usb_periodic_traffic_monitor) tx_export;
  uvm_analysis_port#(usb_periodic_traffic_item) observed;
  protected usb_env_cfg cfg;
  protected uvm_event native_rx_packet_ended;
  protected longint unsigned completed_rx_packets;
  protected longint unsigned sof_index;
  protected logic [10:0] frame_number;
  protected bit sof_seen;
  protected bit token_valid;
  protected logic [6:0] token_address;
  protected logic [3:0] token_endpoint;
  protected usb_direction_e token_direction;
  protected usb_transfer_type_e token_type;
  protected usb_periodic_traffic_item pending_data;
  protected longint unsigned accepted_packets;

  // Analysis inputs have one native host source per monitor instance; output can fan out freely.
  function new(string name = "usb_periodic_traffic_monitor", uvm_component parent = null);
    super.new(name, parent);
    rx_export = new("rx_export", this);
    tx_export = new("tx_export", this);
    observed = new("observed", this);
    sof_index = 0;
    frame_number = '0;
    accepted_packets = 0;
    sof_seen = 1'b0;
    token_valid = 1'b0;
    native_rx_packet_ended = null;
    completed_rx_packets = 0;
  endfunction

  // The environment selects one actual RX transport per instance; null explicitly selects passive analysis input.
  function void start_of_simulation_phase(uvm_phase phase);
    super.start_of_simulation_phase(phase);
    if (!uvm_config_db#(uvm_event)::get(this, "", "native_rx_packet_ended", native_rx_packet_ended))
      `uvm_fatal("USB_PERIODIC_MON", "Missing native RX observation binding")
    `uvm_info("USB_PERIODIC_MON", $sformatf("Native RX observation bound: source=%s transport=%s",
      cfg.periodic_source_id, native_rx_packet_ended == null ? "passive_link_analysis" : "link_packet_completion"), UVM_LOW)
  endfunction

  // Use the fixture's typed protocol identities, never a DUT hierarchy or intended native request window.
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(usb_env_cfg)::get(this, "", "cfg", cfg) || cfg == null)
      `uvm_fatal("USB_PERIODIC_MON", "Missing typed environment configuration")
    if (!cfg.periodic_observation_enabled || cfg.periodic_source_id == "" || cfg.periodic_progress_interval === 0)
      `uvm_fatal("USB_PERIODIC_MON", "Periodic observation requires a named source and nonzero progress interval")
    `uvm_info("USB_PERIODIC_MON", $sformatf("Passive native packet observation configured: source=%s speed=%s",
      cfg.periodic_source_id, cfg.speed.name()), UVM_LOW)
  endfunction

  // Reset only observation assembly; a checker decides whether an in-flight DUT operation was interrupted.
  protected function void observe_reset();
    usb_periodic_traffic_item item;

    token_valid = 1'b0;
    pending_data = null;
    sof_seen = 1'b0;
    item = usb_periodic_traffic_item::type_id::create("reset_observation");
    item.kind = usb_periodic_traffic_item::OBSERVED_RESET;
    item.source = cfg.periodic_source_id;
    observed.write(item);
    `uvm_info("USB_PERIODIC_MON", "Reset entry observed; token assembly flushed, fresh SOF required", UVM_LOW)
  endfunction

  // Track actual reset transitions even when the USB packet stream is idle.
  task run_phase(uvm_phase phase);
    `uvm_info("USB_PERIODIC_MON", "Passive monitor started; retaining native monitoring/checking in active or passive agent mode", UVM_LOW)
    fork
      if (native_rx_packet_ended != null) observe_native_rx();
    join_none
    if (cfg.bus_in_reset()) observe_reset();
    forever begin
      @(cfg.bus_vif.ARESETn);
      if (cfg.bus_in_reset()) observe_reset();
      else `uvm_info("USB_PERIODIC_MON", "Reset exit observed; waiting for native SOF/token activity", UVM_LOW)
    end
  endtask

  // VIP link NOTIFY_RX_PACKET_ENDED supplies actual completed packets; see the native svt_usb_link notification API.
  protected task observe_native_rx();
    uvm_object trigger_data;
    svt_usb_packet packet;

    forever begin
      // Re-arm for the next completion, not the same persistent trigger; processing below never waits or drives.
      native_rx_packet_ended.wait_trigger_data(trigger_data);
      if (trigger_data == null) begin
        `uvm_fatal("USB_PERIODIC_MON", "Native RX completion has no observed packet")
        return;
      end
      if (!$cast(packet, trigger_data.clone()) || packet == null) begin
        `uvm_fatal("USB_PERIODIC_MON", "Native RX completion cannot be snapshotted as a USB packet")
        return;
      end
      write_periodic_rx(packet);
    end
  endtask

  // Publish only acknowledged non-ISO DATA or actual ISO DATA, not a NAKed OUT attempt or an empty request.
  protected function void publish_data();
    if (pending_data == null) return;
    observed.write(pending_data);
    accepted_packets++;
    if (accepted_packets === 1 || accepted_packets % cfg.periodic_progress_interval === 0)
      `uvm_info("USB_PERIODIC_MON", $sformatf("Actual DATA milestone: source=%s accepted=%0d SOFs=%0d last_bytes=%0d",
        cfg.periodic_source_id, accepted_packets, sof_index, pending_data.byte_count), UVM_LOW)
    pending_data = null;
    token_valid = 1'b0;
  endfunction

  // Group decoded native packets at USB2 token boundaries; native VIP owns malformed/protocol/error reporting.
  protected function void observe_packet(svt_usb_packet packet, bit from_host);
    svt_usb_packet::pid_name_enum pid;
    usb_endpoint_cfg endpoint;
    usb_periodic_traffic_item item;
    int byte_count;

    if (packet == null || cfg.bus_in_reset()) return;
    pid = packet.get_pid_name_val();
    if (from_host && pid === svt_usb_packet::SOF) begin
      if (sof_index === 64'hffff_ffff_ffff_ffff) begin
        `uvm_fatal("USB_PERIODIC_MON", "Actual SOF observation index cannot wrap inside a live monitor instance")
        return;
      end
      sof_index++;
      frame_number = packet.get_frame_number_val();
      sof_seen = 1'b1;
      item = usb_periodic_traffic_item::type_id::create("sof_observation");
      item.kind = usb_periodic_traffic_item::OBSERVED_SOF;
      item.source = cfg.periodic_source_id;
      item.sof_index = sof_index;
      item.frame_number = frame_number;
      observed.write(item);
      return;
    end
    if (from_host && pid inside {svt_usb_packet::IN, svt_usb_packet::OUT, svt_usb_packet::SETUP}) begin
      token_valid = 1'b0;
      pending_data = null;
      token_address = packet.get_device_address_val();
      token_endpoint = packet.get_ept_num_val();
      token_direction = pid === svt_usb_packet::IN ? USB_DIRECTION_IN : USB_DIRECTION_OUT;
      if (pid === svt_usb_packet::SETUP || token_endpoint === 0 || !(token_address === cfg.device_address)) return;
      endpoint = cfg.find_endpoint(token_endpoint, token_direction);
      if (endpoint == null || !(endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS})) return;
      token_type = endpoint.transfer_type;
      token_valid = 1'b1;
      return;
    end
    if (!token_valid) return;
    if (pid inside {svt_usb_packet::DATA0, svt_usb_packet::DATA1, svt_usb_packet::DATA2, svt_usb_packet::MDATA}) begin
      if (!(from_host === (token_direction === USB_DIRECTION_OUT))) return;
      if (!sof_seen) begin
        `uvm_error("USB_PERIODIC_MON", "Periodic DATA observed without a preceding actual SOF")
        return;
      end
      byte_count = packet.get_payload_byte_count();
      if (byte_count < 0 || (byte_count != 0 && (packet.payload == null || packet.payload_offset < 0))) begin
        `uvm_error("USB_PERIODIC_MON", "Native periodic DATA has no usable actual payload window")
        return;
      end
      if (byte_count != 0 && packet.payload_offset + byte_count > packet.payload.data.size()) begin
        `uvm_error("USB_PERIODIC_MON", "Native periodic DATA payload window exceeds received storage")
        return;
      end
      pending_data = usb_periodic_traffic_item::type_id::create("data_observation");
      pending_data.kind = usb_periodic_traffic_item::ACCEPTED_DATA;
      pending_data.source = cfg.periodic_source_id;
      pending_data.device_address = token_address;
      pending_data.endpoint_number = token_endpoint;
      pending_data.direction = token_direction;
      pending_data.transfer_type = token_type;
      pending_data.sof_index = sof_index;
      pending_data.frame_number = frame_number;
      pending_data.byte_count = byte_count;
      for (int unsigned index = 0; index < byte_count; index++)
        pending_data.bytes.push_back(packet.payload.get_byte_val(packet.payload_offset + index));
      if (token_type === USB_TRANSFER_TYPE_ISOCHRONOUS) publish_data();
      return;
    end
    if (pid === svt_usb_packet::ACK && (from_host === (token_direction === USB_DIRECTION_IN))) publish_data();
    else if (!from_host && pid inside {svt_usb_packet::NAK, svt_usb_packet::NYET, svt_usb_packet::STALL}) begin
      pending_data = null;
      token_valid = 1'b0;
    end
  endfunction

  // Host RX contains DUT responses; never drive or modify the native packet.
  function void write_periodic_rx(svt_usb_packet packet);
    svt_usb_packet::pid_name_enum pid;

    if (packet != null) begin
      completed_rx_packets++;
      if (completed_rx_packets === 1) begin
        pid = packet.get_pid_name_val();
        `uvm_info("USB_PERIODIC_MON", $sformatf("First completed native RX packet delivered: source=%s pid=%s",
          cfg.periodic_source_id, pid.name()), UVM_LOW)
      end
    end
    observe_packet(packet, 1'b0);
  endfunction

  // Host TX contains actual SOFs/tokens/OUT DATA and IN acknowledgments, not sequence intent.
  function void write_periodic_tx(svt_usb_packet packet);
    observe_packet(packet, 1'b1);
  endfunction

  // An unacknowledged trailing DATA packet cannot silently disappear at end of test.
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (pending_data != null) `uvm_error("USB_PERIODIC_MON", "Final periodic DATA has no observed acknowledgment")
  endfunction

  // Retain a coarse stream summary without flooding normal logs with every packet.
  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info("USB_PERIODIC_MON", $sformatf("Final native observation totals: source=%s SOFs=%0d accepted_DATA=%0d pending_DATA=%0b RX_packets=%0d",
      cfg.periodic_source_id, sof_index, accepted_packets, pending_data != null, completed_rx_packets), UVM_LOW)
  endfunction
endclass
