// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Reuse INIT's native completion observer, response drain and descriptor
// validator for hub discovery and downstream port admission. USB2 11.12.6,
// 11.13 and 11.24 define these operations; SVT has no hub descriptor enum
// in validate_descriptor_data(), so hub-class structure is checked here.
class usb_hub_init_host_seq extends usb_init_host_seq;
  `uvm_object_utils(usb_hub_init_host_seq)

  typedef enum {ENUMERATE_HUB, RESET_PORT, AUDIT_PORTS, PREPARE_TEST_MODE_CHANGE} operation_e;
  operation_e operation = ENUMERATE_HUB;
  usb_env_cfg topology;
  usb_hub_image_info fixture;
  int unsigned port_index;
  bit [1:0] connected_mask;
  bit [1:0] enabled_mask;
  byte unsigned hub_device_protocol;

  // Construct a factory-replaceable host service; callers supply topology.
  function new(string name = "usb_hub_init_host_seq");
    super.new(name);
  endfunction

  // Optional address-boundary stimulus before the first new-address request.
  virtual task after_hub_address_recovery();
  endtask

  // Submit standard or hub-class requests through the same checked EP0 path.
  task hub_control(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value,
                   bit [15:0] index, bit [15:0] length, bit [6:0] address, string label,
                   byte unsigned expected[$], bit discover = 1'b0);
    run_control_transfer(
      svt_usb_types::setup_data_bmrequesttype_dir_enum'(bmrequesttype[7]),
      svt_usb_types::setup_data_brequest_enum'(request), value, index, length, address,
      validated_transfer_count + 1, label, expected, discover,
      svt_usb_types::setup_data_bmrequesttype_recipient_enum'(bmrequesttype[4:0]),
      svt_usb_types::setup_data_bmrequesttype_type_enum'(bmrequesttype[6:5]));
  endtask

  // USB 2.0 11.12.4: read the hub status-change endpoint (EP1 IN) once and
  // require the bit of a port whose change is still pending. The poll is
  // scheduled for the next (micro)frame; USB 2.0 5.7.4 sets only the maximum
  // polling period.
  task poll_status_change(int unsigned port, string label);
    svt_usb_transfer transfer;
    time frame_period;
    time remaining;
    int microframe;
    byte unsigned bitmap;

    resolve_host_context(1'b1);
    frame_period = topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us;
    // usb_app_hw_hub loads the bitmap into EP1 IN at SOF (USB 2.0 Figure 11-23
    // samples change bits per frame), so let an SOF pass after the change.
    #(2 * frame_period);
    transfer = svt_usb_transfer::type_id::create(label);
    // One deadline covers arbitration, submission and completion; the poll
    // waits for its scheduled (micro)frame before the transaction runs.
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, 4 * frame_period + topology.control_transfer_timeout, remaining);
    // Sample the target (micro)frame after the grant so arbitration cannot move it into the past.
    microframe = (shared_status.local_host_status.micro_frame_count +
                  (topology.speed == USB_SPEED_FULL ? 1 : 2)) & 'h3fff;
    transfer.cfg = usb_cfg;
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
          device_address == topology.device_address;
          endpoint_number == 1;
          payload_intended_byte_count == 1;
          // USB 2.0 5.7.3: the one-byte maximum-size packet ends the transfer.
          aligned_transfer_ends_with_zero_length == 0;
          start_uframe_bus_interval == microframe;
          end_uframe_bus_interval == -1;
          schedule_priority == 99;
        }) begin
      `uvm_fatal("USB_HUB_HOST", $sformatf("Unable to randomize %s", label))
    end
    run_owned_transfer(transfer, label, remaining);
    if (!(transfer.status === svt_sequence_item::ACCEPT) || transfer.results_status !== 0 ||
        transfer.completed_payload_bytes() !== 1 || transfer.payload == null) begin
      `uvm_fatal("USB_HUB_HOST", $sformatf("%s did not return a one-byte change bitmap: status=%s results=%h bytes=%0d",
        label, transfer.status.name(), transfer.results_status, transfer.completed_payload_bytes()))
    end
    bitmap = transfer.payload.data[0];
    if (bitmap[port] !== 1'b1) begin
      `uvm_fatal("USB_HUB_HOST", $sformatf("%s bitmap=0x%02h lacks port %0d", label, bitmap, port))
    end
    `uvm_info("USB_HUB_HOST", $sformatf("%s status-change bitmap=0x%02h", label, bitmap), UVM_LOW)
  endtask

  // USB2 11.23.1 and December 2000 errata distinguish current FS/HS hub
  // identity. SVT's generic device validator does not check this byte.
  function void validate_hub_identity(byte unsigned data[$]);
    if (data.size() !== 18) `uvm_fatal("USB_HUB_HOST", "Truncated hub device descriptor")
    if (data[0] !== 18 || data[1] !== 1 || data[4] !== 9) begin
      `uvm_fatal("USB_HUB_HOST", "Cannot enumerate a truncated or non-hub device descriptor")
    end
    hub_device_protocol = data[6];
    if (data[5] !== 0 || data[7] !== 64 || data[17] !== 1) begin
      `uvm_error("USB_HUB_IDENTITY", "Hub requires subclass zero, 64-byte EP0 and one configuration")
    end
    if ((topology.speed == USB_SPEED_HIGH && !(hub_device_protocol inside {8'd1, 8'd2})) ||
        (topology.speed == USB_SPEED_FULL && hub_device_protocol !== 0)) begin
      `uvm_error("USB_HUB_PROTOCOL", $sformatf(
        "Hub bDeviceProtocol=%0d is inconsistent with %s; USB2 11.23.1 requires HS=1(single TT)/2(multiple TT), FS=0",
        hub_device_protocol, topology.speed.name()))
    end
    if (fixture == null) begin
      `uvm_fatal("USB_HUB_FIXTURE", "Common hub enumeration requires immutable serializer metadata")
      return;
    end
    if (!fixture.check_device_descriptor(data)) `uvm_fatal("USB_HUB_FIXTURE", "Actual hub USB identity does not consume the prepared fixture")
    `uvm_info("USB_HUB_HOST", $sformatf("Hub identity validation evaluated: speed=%s class=%02h protocol=%0d; transport diagnostics continue",
      topology.speed.name(), data[4], hub_device_protocol), UVM_LOW)
  endfunction

  // Cross-check each interface against the discovered, speed-qualified hub
  // protocol. A bad device protocol was already reported without a waiver.
  function void validate_hub_interface(byte unsigned alternate, byte unsigned protocol, byte unsigned subclass);
    byte unsigned expected_protocol;
    if (subclass !== 0) `uvm_error("USB_HUB_INTERFACE", "Hub interface subclass must be zero")
    if (topology.speed == USB_SPEED_FULL || hub_device_protocol === 1) begin
      if (alternate !== 0 || protocol !== 0) begin
        `uvm_error("USB_HUB_INTERFACE", "FS/single-TT hub requires default alternate zero with interface protocol zero")
      end
    end else if (hub_device_protocol === 2) begin
      expected_protocol = alternate === 0 ? 1 : 2;
      if (alternate > 1 || protocol !== expected_protocol) begin
        `uvm_error("USB_HUB_INTERFACE", "Multiple-TT hub requires alternate/protocol pairs 0/1 and 1/2")
      end
    end
  endfunction

  // Reconfigure a copy, preserving every other device's address and anchors.
  // Moving the hub (slot 0) also moves its children's parent address so the
  // VIP topology never references a vacated hub address.
  task set_slot_address(int unsigned slot, bit [6:0] address);
    svt_usb_configuration next_cfg;
    if (!$cast(next_cfg, usb_cfg.clone())) `uvm_fatal("USB_HUB_HOST", "Cannot clone host topology")
    if (slot >= next_cfg.remote_device_cfg.size()) `uvm_fatal("USB_HUB_HOST", "Missing native device slot")
    next_cfg.remote_device_cfg[slot].device_address = address;
    if (slot == 0) begin
      for (int unsigned child = 1; child < next_cfg.remote_device_cfg.size(); child++) begin
        next_cfg.remote_device_cfg[child].connected_hub_device_address = address;
      end
    end
    host_agent.reconfigure(next_cfg);
    usb_cfg = next_cfg;
  endtask

  // Discover the hub interface and status endpoint; do not assume RAM bytes,
  // endpoint numbers, packet sizes, intervals or a configuration value.
  task discover_hub_configuration(byte unsigned data[$]);
    int unsigned offset;
    int unsigned interfaces;
    int unsigned endpoints;
    bit in_hub_interface;
    bit interface_seen;
    bit alternate_seen[byte unsigned];
    svt_usb_endpoint_configuration status_endpoint;
    svt_usb_configuration next_cfg;
    interfaces = 0;
    endpoints = 0;
    in_hub_interface = 0;
    interface_seen = 0;
    if (data.size() < 9) `uvm_fatal("USB_HUB_HOST", "Truncated hub configuration header")
    if (data[0] !== 9 || data[1] !== 2 ||
        int'({data[3], data[2]}) !== data.size() || data[4] !== 1 || data[5] === 0) begin
      `uvm_fatal("USB_HUB_HOST", "Invalid complete hub configuration framing/count/value")
    end
    if (!$cast(next_cfg, usb_cfg.clone())) `uvm_fatal("USB_HUB_HOST", "Cannot clone discovered hub topology")
    if (next_cfg.remote_device_cfg[0].endpoint_cfg.size() != 2) begin
      `uvm_fatal("USB_HUB_HOST", "Hub configuration must reserve control and status endpoint managers")
    end
    offset = 9;
    while (offset < data.size()) begin
      int unsigned length;
      length = data[offset];
      if (length < 2 || offset + length > data.size()) `uvm_fatal("USB_HUB_HOST", "Malformed hub configuration tree")
      case (data[offset + 1])
        4: begin
          if (length != 9 || data[offset + 2] !== 0 || data[offset + 4] !== 1 || data[offset + 5] !== 9) begin
            `uvm_fatal("USB_HUB_HOST", "Expected hub interface zero with one status endpoint")
          end
          if (interface_seen && endpoints !== 1) `uvm_fatal("USB_HUB_HOST", "Hub alternate has an incorrect endpoint count")
          if (alternate_seen.exists(data[offset + 3])) `uvm_fatal("USB_HUB_HOST", "Duplicate hub alternate setting")
          alternate_seen[data[offset + 3]] = 1;
          interface_seen = 1;
          endpoints = 0;
          validate_hub_interface(data[offset + 3], data[offset + 7], data[offset + 6]);
          // Multiple-TT hubs also advertise alternate one. Enumeration
          // selects the mandatory default alternate; no TT traffic is requested.
          in_hub_interface = data[offset + 3] === 0;
          if (in_hub_interface) interfaces++;
        end
        5: begin
          if (!interface_seen || length != 7 || data[offset + 2][7] !== 1'b1 ||
              data[offset + 2][3:0] === 0 || data[offset + 3][1:0] !== 2'b11) begin
            `uvm_fatal("USB_HUB_HOST", "Hub status endpoint must be interrupt IN")
          end
          endpoints++;
          if (endpoints > 1) `uvm_fatal("USB_HUB_HOST", "Hub alternate has duplicate status endpoints")
          if (!in_hub_interface) begin
            offset += length;
            continue;
          end
          status_endpoint = new();
          status_endpoint.ep_number = data[offset + 2][3:0];
          status_endpoint.direction = svt_usb_types::IN;
          status_endpoint.ep_type = svt_usb_types::INTERRUPT;
          status_endpoint.speed = usb_cfg.remote_device_cfg[0].connected_bus_speed;
          status_endpoint.max_packet_size = {data[offset + 5], data[offset + 4]};
          // USB 2.0 5.7.3/11.12.4: the change bitmap alone completes a status-change poll.
          status_endpoint.allow_aligned_transfer_without_zero_length = 1;
          if (status_endpoint.max_packet_size < 1 || status_endpoint.max_packet_size > 64 || data[offset + 6] == 0) begin
            `uvm_fatal("USB_HUB_HOST", "Invalid two-port hub status endpoint size/interval")
          end
          status_endpoint.interval = status_endpoint.get_endpoint_cfg_interval(data[offset + 6]);
          next_cfg.remote_device_cfg[0].endpoint_cfg[1] = status_endpoint;
        end
        default: `uvm_fatal("USB_HUB_HOST", "Unexpected descriptor in hub configuration")
      endcase
      offset += length;
    end
    if (interfaces != 1 || endpoints != 1 || data[4] !== 1) begin
      `uvm_fatal("USB_HUB_HOST", "Incomplete hub interface/status endpoint discovery")
    end
    if (hub_device_protocol === 2 && !alternate_seen.exists(1)) begin
      `uvm_error("USB_HUB_INTERFACE", "Multiple-TT hub is missing its required alternate one")
    end
    // Native CONFIGURATION validation checks reserved attributes and the
    // standard interface/endpoint tree; hub-specific policy above supplements it.
    void'(validate_standard_descriptor(data, svt_usb_types::DESC_TYPE_CONFIGURATION, 1'b0));
    next_cfg.remote_device_cfg[0].num_endpoints = 2;
    host_agent.reconfigure(next_cfg);
    usb_cfg = next_cfg;
    `uvm_info("USB_HUB_HOST", $sformatf("Discovered hub status endpoint: number=%0d max_packet=%0d interval=%0d",
      status_endpoint.ep_number, status_endpoint.max_packet_size, status_endpoint.interval), UVM_LOW)
  endtask

  // Enumerate the hub before exposing any embedded controller.
  task enumerate_hub();
    byte unsigned empty[$];
    byte unsigned device_data[$];
    byte unsigned header[$];
    byte unsigned hub_header[$];
    byte unsigned expected[$];
    int unsigned total;
    int unsigned hub_length;
    byte unsigned configuration;
    svt_usb_protocol_service_20_sof_on_sequence sof;

    `uvm_info("USB_HUB_HOST", "Waiting for upstream hub link; then discovering address-zero hub", UVM_LOW)
    wait_for_link_enabled(topology.link_timeout);
    sof = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("hub_sof");
    sof.start(p_sequencer.prot_service_sequencer);
    hub_control(8'h80, 6, 16'h0100, 0, 18, 0, "HUB_DEVICE_DEFAULT", empty, 1);
    device_data = discovered_payload;
    void'(validate_standard_descriptor(device_data, svt_usb_types::DESC_TYPE_DEVICE));
    validate_hub_identity(device_data);
    hub_control(0, 5, 16'(topology.device_address), 0, 0, 0, "HUB_SET_ADDRESS", empty);
    #(address_recovery_time);
    set_slot_address(0, topology.device_address);
    after_hub_address_recovery();
    hub_control(8'h80, 6, 16'h0100, 0, 18, topology.device_address, "HUB_DEVICE_ADDRESSED", device_data);
    expected = '{8'h00};
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_UNCONFIGURED", expected);
    hub_control(8'h80, 6, 16'h0200, 0, 9, topology.device_address, "HUB_CONFIG_HEADER", empty, 1);
    header = discovered_payload;
    total = {header[3], header[2]};
    configuration = header[5];
    selected_configuration = configuration;
    if (header[0] !== 9 || header[1] !== 2 || total < 9 || total > 64 || configuration === 0) begin
      `uvm_fatal("USB_HUB_HOST", "Invalid hub configuration header")
    end
    hub_control(8'h80, 6, 16'h0200, 0, 16'(total), topology.device_address, "HUB_CONFIG_FULL", empty, 1);
    foreach (header[i]) begin
      if (header[i] !== discovered_payload[i]) `uvm_fatal("USB_HUB_HOST", "Hub configuration header changed")
    end
    discover_hub_configuration(discovered_payload);
    hub_control(8'ha0, 6, 16'h2900, 0, 7, topology.device_address, "HUB_CLASS_HEADER", empty, 1);
    hub_header = discovered_payload;
    hub_length = hub_header[0];
    // USB2 11.23.2.1: two ports require one byte per variable bitmap.
    if (hub_header[1] !== 8'h29 || hub_header[2] !== 2 || hub_length != 9) begin
      `uvm_fatal("USB_HUB_HOST", "Hub class descriptor does not describe the specified two-port compound device")
    end
    hub_control(8'ha0, 6, 16'h2900, 0, 16'(hub_length), topology.device_address, "HUB_CLASS_FULL", empty, 1);
    foreach (hub_header[i]) begin
      if (hub_header[i] !== discovered_payload[i]) `uvm_fatal("USB_HUB_HOST", "Hub class descriptor changed")
    end
    hub_control(0, 9, {8'b0, configuration}, 0, 0, topology.device_address, "HUB_SET_CONFIGURATION", empty);
    expected = '{configuration};
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_CONFIGURED", expected);
    if (validated_transfer_count != 10) `uvm_fatal("USB_HUB_HOST", "Hub enumeration transfer accounting mismatch")
    `uvm_info("USB_HUB_HOST", $sformatf("Hub discovery/configuration complete: address=%0d configuration=%0d ports=2 checked_transfers=%0d",
      topology.device_address, configuration, validated_transfer_count), UVM_LOW)
  endtask

  // Query actual class port status, using native completion/data-length checks.
  task get_port_status(int unsigned port);
    byte unsigned empty[$];
    hub_control(8'ha3, 0, 0, 16'(port), 4, topology.device_address, $sformatf("HUB_PORT_%0d_STATUS", port), empty, 1);
  endtask

  // Power, reset and admit one connected port before it can own address zero.
  task reset_port();
    byte unsigned empty[$];
    int unsigned port;
    realtime deadline;
    realtime next_progress;
    bit reset_complete;
    port = port_index + 1;
    if (port_index > 1 || !topology.active_devices[port_index]) `uvm_fatal("USB_HUB_HOST", "Cannot reset an inactive port")
    `uvm_info("USB_HUB_HOST", $sformatf("Starting DEV%0d port=%0d power/connect/reset admission", port_index, port), UVM_LOW)
    hub_control(8'h23, 3, 8, 16'(port), 0, topology.device_address, "PORT_POWER", empty);
    #(usb_cfg.tattdb * 1ps);
    get_port_status(port);
    if (discovered_payload[0][0] !== 1'b1 || discovered_payload[1][0] !== 1'b1) begin
      `uvm_fatal("USB_HUB_HOST", "Active downstream port is not connected/powered")
    end
    // wPortChange bit 0 (C_PORT_CONNECTION) is pending in the port status read above.
    if (topology.hub_status_change_poll && discovered_payload[2][0] === 1'b1) begin
      poll_status_change(port, "HUB_STATUS_CHANGE_CONNECTION");
    end
    hub_control(8'h23, 1, 16, 16'(port), 0, topology.device_address, "CLEAR_C_PORT_CONNECTION", empty);
    hub_control(8'h23, 3, 4, 16'(port), 0, topology.device_address, "PORT_RESET", empty);
    deadline = $realtime + topology.link_timeout;
    next_progress = $realtime;
    reset_complete = 0;
    do begin
      #(usb_cfg.tdrst * 1ps);
      get_port_status(port);
      reset_complete = discovered_payload[0][4] === 1'b0 && discovered_payload[0][1] === 1'b1 &&
                       discovered_payload[2][4] === 1'b1;
      if (reset_complete) break;
      if ($realtime >= next_progress) begin
        `uvm_info("USB_HUB_HOST", $sformatf("Waiting for port=%0d reset completion: status=%p", port, discovered_payload), UVM_LOW)
        next_progress = $realtime + topology.link_timeout / 4;
      end
    end while ($realtime < deadline);
    if (!reset_complete || $realtime >= deadline) `uvm_fatal("USB_HUB_HOST", "Downstream port reset timed out")
    if (discovered_payload[1][2:1] !== (topology.speed == USB_SPEED_FULL ? 2'b00 : 2'b10)) begin
      `uvm_fatal("USB_HUB_HOST", "Downstream port speed differs from requested topology")
    end
    if (topology.hub_status_change_poll) begin
      poll_status_change(port, "HUB_STATUS_CHANGE_RESET");
    end
    hub_control(8'h23, 1, 20, 16'(port), 0, topology.device_address, "CLEAR_C_PORT_RESET", empty);
    #(usb_cfg.trstrcy * 1ps);
    set_slot_address(topology.init_device_anchor(port_index), 0);
    `uvm_info("USB_HUB_HOST", $sformatf("DEV%0d port reset admitted; only anchor=%0d now owns address zero",
      port_index, topology.init_device_anchor(port_index)), UVM_LOW)
  endtask

  // Make normal hub operation return a bitmap rather than an idle NAK.
  task prepare_test_mode_change();
    byte unsigned empty[$];
    int unsigned port;
    realtime deadline;
    bit reset_complete;

    port = topology.active_devices[0] ? 1 : 2;
    if (topology.active_devices == 0) `uvm_fatal("USB_HUB_HOST", "Test-mode precondition requires a connected port")
    hub_control(8'h23, 1, 20, 16'(port), 0, topology.device_address, "TEST_MODE_CLEAR_C_PORT_RESET", empty);
    hub_control(8'h23, 3, 4, 16'(port), 0, topology.device_address, "TEST_MODE_PORT_RESET", empty);
    deadline = $realtime + topology.link_timeout;
    do begin
      #(usb_cfg.tdrst * 1ps);
      get_port_status(port);
      reset_complete = discovered_payload[0][4] === 1'b0 && discovered_payload[0][1] === 1'b1 && discovered_payload[2][4] === 1'b1;
    end while (!reset_complete && $realtime < deadline);
    if (!reset_complete) `uvm_fatal("USB_HUB_HOST", "Test-mode precondition did not produce C_PORT_RESET")
    poll_status_change(port, "TEST_MODE_PENDING_STATUS_CHANGE");
    // Keep C_PORT_RESET set and let SOF reload the verified EP1 bitmap before test mode.
    #(2 * (topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us));
  endtask

  // Audit both USB ports, including either inactive child.
  task audit_ports();
    for (int unsigned index = 0; index < 2; index++) begin
      get_port_status(index + 1);
      if (discovered_payload[0][0] !== connected_mask[index] || discovered_payload[0][1] !== enabled_mask[index]) begin
        `uvm_fatal("USB_HUB_HOST", $sformatf("DEV%0d port state mismatch: expected connected=%b enabled=%b actual=%p",
          index, connected_mask[index], enabled_mask[index], discovered_payload))
      end
    end
    `uvm_info("USB_HUB_HOST", $sformatf("Port audit complete: connected=%02b enabled=%02b", connected_mask, enabled_mask), UVM_LOW)
  endtask

  // One bounded operation per invocation; transfer watches retain native checks.
  virtual task body();
    completed = 0;
    validated_transfer_count = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null) begin
      `uvm_fatal("USB_HUB_HOST", "Hub host service requires topology and control endpoint")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    `uvm_info("USB_HUB_HOST", $sformatf("Starting hub operation=%s active_devices=%02b", operation.name(), topology.active_devices), UVM_LOW)
    case (operation)
      ENUMERATE_HUB: enumerate_hub();
      RESET_PORT: reset_port();
      AUDIT_PORTS: audit_ports();
      PREPARE_TEST_MODE_CHANGE: prepare_test_mode_change();
      default: `uvm_fatal("USB_HUB_HOST", "Unknown hub operation")
    endcase
    completed = validated_transfer_count > 0;
    if (!completed) `uvm_fatal("USB_HUB_HOST", "Hub service returned without checked USB traffic")
    `uvm_info("USB_HUB_HOST", $sformatf("Hub operation=%s complete: checked_transfers=%0d",
      operation.name(), validated_transfer_count), UVM_LOW)
  endtask
endclass
