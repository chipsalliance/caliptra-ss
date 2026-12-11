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

// Host side of the endpoint-index sweep. body() stays active until stop so
// parallel device lanes and the hub thread can submit transfers through one
// registered sequence. Every transfer waits on its own completion
// (run_owned_transfer), so any number may be outstanding at once.
class usb_ep_sweep_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_ep_sweep_host_seq)

  localparam byte unsigned GET_STATUS = 8'h00;
  localparam byte unsigned CLEAR_FEATURE = 8'h01;
  localparam byte unsigned SET_FEATURE = 8'h03;
  localparam logic [15:0] ENDPOINT_HALT = 16'd0;
  // USB 2.0 Table 9-2: bmRequestType bit 7 direction, bits 4:0 recipient.
  localparam byte unsigned ENDPOINT_RECIPIENT_OUT = 8'h02;
  localparam byte unsigned ENDPOINT_RECIPIENT_IN = 8'h82;
  // USB 2.0 5.5.4 reserves (micro)frame time for control transfers ahead of bulk,
  // so control outranks bulk in the SVT scheduler; periodic polls rank highest.
  localparam int unsigned CONTROL_PRIORITY = 90;
  localparam int unsigned BULK_PRIORITY = 50;
  // svt_usb_transfer results_status bit 4: transfer ended by a STALL handshake;
  // bit 5: ended by a zero-length data packet (the status stage of a no-data request).
  localparam int unsigned RESULTS_STALL_BIT = 4;
  localparam int unsigned RESULTS_ZERO_LENGTH_BIT = 5;

  uvm_event ready;
  uvm_event stop;
  usb_env_cfg topology;
  usb_endpoint_cfg control_endpoint;
  time transfer_timeout = 1ms;
  // USB 2.0 8.5.3: a device's default control pipe carries one transfer at a time.
  protected semaphore control_lock[3];

  function new(string name = "usb_ep_sweep_host_seq");
    super.new(name);
    ready = new("ep_sweep_host_ready");
    stop = new("ep_sweep_host_stop");
    foreach (control_lock[slot]) begin
      control_lock[slot] = new(1);
    end
  endfunction

  virtual function string report_id();
    return "USB_EP_SWEEP_HOST";
  endfunction

  virtual task body();
    if (topology == null || control_endpoint == null) begin
      `uvm_fatal(report_id(), "Sweep host requires topology and the control endpoint")
    end
    resolve_host_context(1'b1);
    // Parallel callers may complete in any order; keep every routed response.
    set_response_queue_depth(-1);
    ready.trigger();
    stop.wait_on();
  endtask

  // Connected speed of one VIP device slot (0 hub, 1 DEV0, 2 DEV1).
  function svt_usb_types::speed_enum slot_speed(int unsigned slot);
    return usb_cfg.remote_device_cfg[slot].connected_bus_speed;
  endfunction

  // Start one item with the per-call transfer_timeout already running, so
  // sequencer arbitration counts against the same budget as completion.
  // remaining is the time left for submission and completion.
  task start_timed_item(uvm_sequence_item item, uvm_sequencer_base sequencer, string label, output time remaining);
    time deadline;
    bit granted;

    deadline = $time + transfer_timeout;
    granted = 1'b0;
    fork
      begin
        fork
          begin
            start_item(item, -1, sequencer);
            granted = 1'b1;
          end
          begin
            #(transfer_timeout);
          end
        join_any
        disable fork;
      end
    join
    if (!granted || $time >= deadline) begin
      `uvm_fatal(report_id(), $sformatf("%s was not granted within %0t", label, transfer_timeout))
    end
    remaining = deadline - $time;
  endtask

  // One bulk transfer of bytes to or from a configured endpoint. OUT sends
  // out_data; IN returns the received bytes. With expect_stall the transfer
  // must end on a STALL handshake (USB 2.0 8.4.5, 9.4.5).
  task bulk(int unsigned slot, bit [6:0] address, usb_endpoint_cfg endpoint, int unsigned bytes,
            byte unsigned out_data[$], bit expect_stall, string label, output byte unsigned in_data[$]);
    svt_usb_transfer transfer;
    svt_usb_transfer::transfer_type_enum transfer_type;
    svt_usb_types::speed_enum connected_speed;
    bit aligned;
    time remaining;

    in_data.delete();
    if (endpoint == null || !endpoint.anchor_index_valid || bytes == 0 ||
        (endpoint.direction == USB_DIRECTION_OUT && out_data.size() != bytes)) begin
      `uvm_fatal(report_id(), $sformatf("%s requires an anchored endpoint and %0d planned bytes", label, bytes))
    end
    transfer_type = endpoint.direction == USB_DIRECTION_IN ? svt_usb_transfer::BULK_IN_TRANSFER :
                                                             svt_usb_transfer::BULK_OUT_TRANSFER;
    connected_speed = slot_speed(slot);
    // USB 2.0 5.8.3: a transfer of exactly the requested size ends without a ZLP.
    aligned = bytes % endpoint.max_packet_size == 0;
    transfer = svt_usb_transfer::type_id::create(label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, remaining);
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(slot, endpoint.anchor_index, 0);
    if (endpoint.direction == USB_DIRECTION_OUT) begin
      transfer.payload = svt_usb_payload::type_id::create({label, "_payload"});
      transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
      transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    end
    if (!transfer.randomize() with {
          xfer_type == transfer_type;
          device_address == address;
          endpoint_number == 4'(endpoint.ep_number);
          device_connected_bus_speed == connected_speed;
          payload_intended_byte_count == bytes;
          payload_start_ix == 0;
          schedule_priority == BULK_PRIORITY;
          if (aligned) aligned_transfer_ends_with_zero_length == 0;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", label))
    end
    if (endpoint.direction == USB_DIRECTION_OUT) begin
      if (transfer.payload == null || transfer.payload.data.size() < bytes) begin
        `uvm_fatal(report_id(), $sformatf("%s OUT payload allocation is insufficient", label))
      end
      foreach (out_data[i]) begin
        transfer.payload.data[i] = out_data[i];
      end
    end
    `uvm_info(report_id(), $sformatf("Submitting %s: slot=%0d addr=%0d %s bytes=%0d expect_stall=%0b",
      label, slot, address, endpoint.short_name(), bytes, expect_stall), UVM_MEDIUM)
    run_owned_transfer(transfer, label, remaining);
    check_outcome(transfer, label, expect_stall, expect_stall ? 0 : bytes);
    if (!expect_stall && endpoint.direction == USB_DIRECTION_IN) begin
      for (int unsigned i = 0; i < bytes; i++) begin
        in_data.push_back(transfer.payload.data[i]);
      end
    end
  endtask

  // One standard control transfer on a device default pipe, serialized per slot.
  // IN data stages return the received bytes in in_data.
  task control(int unsigned slot, bit [6:0] address, byte unsigned request_type, byte unsigned request,
               bit [15:0] value, bit [15:0] index, bit [15:0] length, string label,
               output byte unsigned in_data[$]);
    svt_usb_transfer transfer;
    svt_usb_types::setup_data_bmrequesttype_dir_enum direction;
    svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient;
    time remaining;

    in_data.delete();
    direction = svt_usb_types::setup_data_bmrequesttype_dir_enum'(request_type[7]);
    recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(request_type[4:0]);
    control_lock[slot].get();
    transfer = svt_usb_transfer::type_id::create(label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, remaining);
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(slot, control_endpoint.anchor_index, 0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::CONTROL_TRANSFER;
          device_address == address;
          setup_data_bmrequesttype_dir == direction;
          setup_data_bmrequesttype_type == svt_usb_types::STANDARD;
          setup_data_bmrequesttype_recipient == recipient;
          setup_data_brequest == svt_usb_types::setup_data_brequest_enum'(request);
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == length;
          payload_start_ix == 0;
          payload_intended_byte_count == length;
          schedule_priority == CONTROL_PRIORITY;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", label))
    end
    `uvm_info(report_id(), $sformatf("Submitting %s: slot=%0d addr=%0d type=0x%02h request=0x%02h value=0x%04h index=0x%04h length=%0d",
      label, slot, address, request_type, request, value, index, length), UVM_MEDIUM)
    run_owned_transfer(transfer, label, remaining);
    control_lock[slot].put();
    // Match usb_init_host_seq: a no-data request ends on its zero-length status packet.
    check_outcome(transfer, label, 1'b0, length,
                  (direction == svt_usb_types::HOST_TO_DEVICE && length == 0) ? (1 << RESULTS_ZERO_LENGTH_BIT) : 0);
    for (int unsigned i = 0; i < length && direction == svt_usb_types::DEVICE_TO_HOST; i++) begin
      in_data.push_back(transfer.payload.get_byte_val(i));
    end
  endtask

  // USB 2.0 9.4.5 GET_STATUS(endpoint): D0 of the first byte is the Halt feature.
  task endpoint_halted(int unsigned slot, bit [6:0] address, logic [7:0] endpoint_address,
                       string label, output bit halted);
    byte unsigned status[$];

    control(slot, address, ENDPOINT_RECIPIENT_IN, GET_STATUS, 0, 16'(endpoint_address), 2, label, status);
    if (status.size() != 2 || status[0][7:1] !== 0 || status[1] !== 0) begin
      `uvm_fatal(report_id(), $sformatf("%s returned reserved endpoint status bits: %p", label, status))
    end
    halted = status[0][0];
  endtask

  // USB 2.0 9.4.9/9.4.1 SetFeature/ClearFeature(ENDPOINT_HALT).
  task set_endpoint_halt(int unsigned slot, bit [6:0] address, logic [7:0] endpoint_address, bit halt, string label);
    byte unsigned none[$];

    control(slot, address, ENDPOINT_RECIPIENT_OUT, halt ? SET_FEATURE : CLEAR_FEATURE, ENDPOINT_HALT,
            16'(endpoint_address), 0, label, none);
  endtask

  // USB 2.0 5.7.5/5.8.5: halt recovery resets the toggle on the host and device.
  // The host side is the VIP endpoint state: clear its halt, then restart its
  // data toggle, waiting for each command to end as the SVT halt/clear-feature
  // example does before the ClearFeature request.
  task reset_host_endpoint(bit [6:0] address, int unsigned ep_number, usb_direction_e direction);
    run_endpoint_command(svt_usb_protocol_service::USB_CLEAR_EP_HALT, address, ep_number, direction);
    run_endpoint_command(svt_usb_protocol_service::USB_RESET_EP_SEQNUM, address, ep_number, direction);
  endtask

  task run_endpoint_command(svt_usb_protocol_service::protocol_command_type_enum command, bit [6:0] address,
                            int unsigned ep_number, usb_direction_e direction);
    svt_usb_protocol_service service;
    string label;
    time remaining;
    bit ended;

    label = $sformatf("%s addr=%0d EP%0d", command.name(), address, ep_number);
    service = svt_usb_protocol_service::type_id::create("endpoint_command");
    start_timed_item(service, p_sequencer.prot_service_sequencer, label, remaining);
    service.service_type = svt_usb_protocol_service::CMD;
    service.protocol_command_type = command;
    service.device_address = address;
    service.endpoint_number = ep_number;
    service.direction = direction == USB_DIRECTION_IN ? svt_usb_types::IN : svt_usb_types::OUT;
    ended = 1'b0;
    fork
      begin
        fork
          begin
            finish_item(service);
            if (!service.end_is_on()) begin
              service.wait_end();
            end
            ended = 1'b1;
          end
          begin
            #(remaining);
          end
        join_any
        disable fork;
      end
    join
    if (!ended) begin
      `uvm_fatal(report_id(), $sformatf("%s did not complete within %0t", label, transfer_timeout))
    end
  endtask

  // Poll the hub status-change endpoint once; with expect_stall the hub's
  // halted EP1 IN must answer STALL (USB 2.0 9.4.5, 11.12.3).
  task hub_status_poll(bit [6:0] address, bit expect_stall, string label, output byte unsigned bitmap[$]);
    svt_usb_transfer transfer;
    int microframe;
    time remaining;

    bitmap.delete();
    microframe = (shared_status.local_host_status.micro_frame_count +
                  (topology.speed == USB_SPEED_FULL ? 1 : 2)) & 'h3fff;
    transfer = svt_usb_transfer::type_id::create(label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, remaining);
    transfer.cfg = usb_cfg;
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
          device_address == address;
          endpoint_number == 1;
          payload_intended_byte_count == 1;
          // USB 2.0 5.7.3: the one-byte maximum-size packet ends the transfer.
          aligned_transfer_ends_with_zero_length == 0;
          start_uframe_bus_interval == microframe;
          end_uframe_bus_interval == -1;
          schedule_priority == 99;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", label))
    end
    run_owned_transfer(transfer, label, remaining);
    check_outcome(transfer, label, expect_stall, expect_stall ? 0 : 1);
    if (!expect_stall) begin
      bitmap.push_back(transfer.payload.data[0]);
    end
  endtask

  // Accept only a clean completion of the exact size, or a STALL when expected.
  function void check_outcome(svt_usb_transfer transfer, string label, bit expect_stall, int unsigned bytes,
                              bit [`SVT_USB_RESULTS_STATUS_SIZE-1:0] expected_results = '0);
    if (expect_stall) begin
      // Match usb_unsupported_request_host_seq: ABORTED with only the STALL result bit.
      if (transfer.status !== svt_sequence_item::ABORTED || transfer.results_status !== (1 << RESULTS_STALL_BIT) ||
          transfer.completed_payload_bytes() !== 0) begin
        `uvm_fatal(report_id(), $sformatf("%s expected a STALL: status=%s results=%h bytes=%0d",
          label, transfer.status.name(), transfer.results_status, transfer.completed_payload_bytes()))
      end
      `uvm_info(report_id(), $sformatf("%s ended on the expected STALL", label), UVM_LOW)
      return;
    end
    if (!(transfer.status === svt_sequence_item::ACCEPT) || transfer.results_status !== expected_results ||
        transfer.completed_payload_bytes() !== bytes) begin
      `uvm_fatal(report_id(), $sformatf("%s failed: status=%s results=%h expected_results=%h bytes=%0d expected=%0d",
        label, transfer.status.name(), transfer.results_status, expected_results, transfer.completed_payload_bytes(), bytes))
    end
  endfunction
endclass
