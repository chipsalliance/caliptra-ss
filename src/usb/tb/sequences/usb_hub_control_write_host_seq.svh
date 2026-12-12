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

// Hub EP0 control writes (Data stage host-to-device) for optional requests the hub
// image does not support:
// - USB 2.0 11.24.2.10 SetHubDescriptor: "Hubs that do not support this request
//   respond with a STALL during the Data stage of the request."
// - USB 2.0 9.4.8 SetDescriptor: "If this request is not supported, the device will
//   respond with a Request Error." 9.2.7: STALL at the next Data stage transaction
//   (preferred) or in the Status stage.
// - USB 2.0 8.5.3.4: the protocol STALL lasts until the next SETUP; the next control
//   transfer must succeed, and the descriptors must be unchanged.
class usb_hub_control_write_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_control_write_host_seq)

  typedef enum {REQ_STD_DEVICE, REQ_STD_CONFIGURATION, REQ_STD_STRING, REQ_HUB_CLASS} request_e;
  typedef enum {SIZE_SHORT, SIZE_FULL, SIZE_MULTI} size_e;
  typedef enum {STALL_DATA, STALL_STATUS} stage_e;

  localparam int unsigned SVT_USB_RESULTS_STALL_BIT = 4;

  int unsigned max_packet;
  int unsigned checked_writes;
  usb_control_read_recorder_callback recorder;
  byte unsigned device_ref[$];
  byte unsigned hub_ref[$];
  request_e sampled_request;
  size_e sampled_size;
  stage_e sampled_stage;

  covergroup control_write_cg;
    option.per_instance = 1;
    request_cp: coverpoint sampled_request;
    size_cp: coverpoint sampled_size;
    stage_cp: coverpoint sampled_stage {
      ignore_bins status_stage = {STALL_STATUS};
    }
    request_x_size: cross request_cp, size_cp;
  endgroup

  function new(string name = "usb_hub_control_write_host_seq");
    super.new(name);
    control_write_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_CTRL_WRITE";
  endfunction

  // Native control write with an explicit Data-stage payload; returns the completed transfer.
  task control_write(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value, bit [15:0] index,
                     byte unsigned data[$], string label, output svt_usb_transfer completed_transfer);
    svt_usb_transfer request_transfer;
    uvm_sequence_item response;
    uvm_object completed_object;
    string failure_reason;
    request_transfer = svt_usb_transfer::type_id::create({label, "_request"});
    begin_transfer_watch(label, control_transfer_timeout);
    start_item(request_transfer, -1, p_sequencer.xfer_sequencer);
    request_transfer.cfg = usb_cfg;
    request_transfer.fix_anchors(device_anchor_index, control_endpoint.anchor_index, 0);
    if (!request_transfer.randomize() with {
          xfer_type == svt_usb_transfer::CONTROL_TRANSFER;
          device_address == topology.device_address;
          setup_data_bmrequesttype_dir == svt_usb_types::HOST_TO_DEVICE;
          setup_data_bmrequesttype_type == svt_usb_types::setup_data_bmrequesttype_type_enum'(bmrequesttype[6:5]);
          setup_data_bmrequesttype_recipient == svt_usb_types::setup_data_bmrequesttype_recipient_enum'(bmrequesttype[4:0]);
          setup_data_brequest == svt_usb_types::setup_data_brequest_enum'(request);
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == data.size();
          payload_start_ix == 0;
          payload_intended_byte_count == data.size();
        }) begin
      `uvm_fatal("USB_HUB_CTRL_WRITE", $sformatf("Unable to randomize %s", label))
    end
    foreach (data[i]) request_transfer.payload.data[i] = data[i];
    finish_item(request_transfer);
    get_response(response, request_transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != request_transfer.get_sequence_id()) begin
      `uvm_fatal("USB_HUB_CTRL_WRITE", $sformatf("%s received an invalid routed response", label))
    end
    end_transfer_watch(completed_object);
    check_transfer_correlation(label, request_transfer, completed_object);
    if (!cast_completed_transfer(completed_object, completed_transfer, failure_reason)) begin
      `uvm_fatal("USB_HUB_CTRL_WRITE", $sformatf("%s completion rejected: %s", label, failure_reason))
    end
  endtask

  // Classify the recorded handshakes: the STALL must answer a Data-stage OUT/PING
  // (required for SetHubDescriptor) or the Status-stage IN (allowed for SetDescriptor).
  function stage_e stall_stage(string label, bit data_stage_required);
    bit data_stall;
    bit status_stall;
    foreach (recorder.handshakes[i]) begin
      if (recorder.handshakes[i] inside {"OUT->STALL", "PING->STALL"}) data_stall = 1;
      if (recorder.handshakes[i] == "IN->STALL") status_stall = 1;
    end
    if (!data_stall && !status_stall) begin
      `uvm_error("USB_HUB_CTRL_WRITE", $sformatf("%s: no STALL from the hub, handshakes=%p", label, recorder.handshakes))
    end else if (data_stage_required && !data_stall) begin
      `uvm_error("USB_HUB_CTRL_WRITE", $sformatf("%s: STALL must be in the Data stage (USB 2.0 11.24.2.10), handshakes=%p",
        label, recorder.handshakes))
    end
    foreach (recorder.handshakes[i]) begin
      if (recorder.handshakes[i] == "OUT->ACK" || recorder.handshakes[i] == "OUT->NYET") begin
        `uvm_info("USB_HUB_CTRL_WRITE", $sformatf("%s: hub accepted Data packet %0d before the STALL", label, i), UVM_LOW)
      end
    end
    return data_stall ? STALL_DATA : STALL_STATUS;
  endfunction

  function size_e size_of(int unsigned length);
    return length < max_packet ? SIZE_SHORT : length == max_packet ? SIZE_FULL : SIZE_MULTI;
  endfunction

  // The protocol STALL ends with the next SETUP: both descriptors read back unchanged.
  task check_recovery(string label);
    hub_control(8'h80, 6, 16'h0100, 0, 18, topology.device_address, {label, "_DEVICE_AFTER"}, device_ref);
    hub_control(8'ha0, 6, 16'h2900, 0, 16'(hub_ref.size()), topology.device_address, {label, "_HUB_AFTER"}, hub_ref);
  endtask

  function void sample(request_e request, int unsigned length, stage_e stage);
    sampled_request = request;
    sampled_size = size_of(length);
    sampled_stage = stage;
    control_write_cg.sample();
    checked_writes++;
  endfunction

  // Hub-class SetHubDescriptor (bmRequestType 20h, bRequest 7, wValue 2900h).
  task set_hub_descriptor(int unsigned length);
    svt_usb_transfer done;
    byte unsigned data[$];
    string label;
    stage_e stage;
    label = $sformatf("SET_HUB_DESCRIPTOR_%0d", length);
    for (int unsigned i = 0; i < length; i++) data.push_back(i < hub_ref.size() ? hub_ref[i] : 8'h5a);
    recorder.arm(topology.device_address);
    control_write(8'h20, 7, 16'h2900, 0, data, label, done);
    recorder.disarm();
    if (done.status !== svt_sequence_item::ABORTED || done.results_status[SVT_USB_RESULTS_STALL_BIT] !== 1'b1) begin
      `uvm_error("USB_HUB_CTRL_WRITE", $sformatf("%s: expected STALL, status=%s results=0x%0h handshakes=%p",
        label, done.status.name(), done.results_status, recorder.handshakes))
    end
    stage = stall_stage(label, 1'b1);
    `uvm_info("USB_HUB_CTRL_WRITE", $sformatf("%s: %s handshakes=%p", label, stage.name(), recorder.handshakes), UVM_LOW)
    check_recovery(label);
    sample(REQ_HUB_CLASS, length, stage);
  endtask

  // Standard SetDescriptor through the SVT device-framework sequence (random payload).
  task set_descriptor(request_e request, bit [15:0] value, bit [15:0] index, int unsigned length);
    svt_usb_device_framework_set_descriptor_transfer_sequence set_descriptor;
    string label;
    stage_e stage;
    label = $sformatf("%s_%0d", request.name(), length);
    set_descriptor = svt_usb_device_framework_set_descriptor_transfer_sequence::type_id::create(label);
    if (!set_descriptor.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == 16'(length);
        }) begin
      `uvm_fatal("USB_HUB_CTRL_WRITE", {"Cannot randomize VIP SET_DESCRIPTOR: ", label})
    end
    recorder.arm(topology.device_address);
    set_descriptor.start(p_sequencer.xfer_sequencer, this);
    recorder.disarm();
    stage = stall_stage(label, 1'b0);
    `uvm_info("USB_HUB_CTRL_WRITE", $sformatf("%s: %s handshakes=%p", label, stage.name(), recorder.handshakes), UVM_LOW)
    check_recovery(label);
    sample(request, length, stage);
  endtask

  virtual task body();
    byte unsigned empty[$];
    int unsigned hub_length;
    completed = 0;
    checked_writes = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null) begin
      `uvm_fatal("USB_HUB_CTRL_WRITE", "Hub control-write scenario requires topology and control endpoint")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    max_packet = usb_cfg.remote_device_cfg[0].endpoint_cfg[control_endpoint.anchor_index].max_packet_size;
    recorder = usb_control_read_recorder_callback::type_id::create("control_write_recorder");
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(host_agent.prot, recorder);

    hub_control(8'h80, 6, 16'h0100, 0, 18, topology.device_address, "REF_DEVICE", empty, 1);
    device_ref = discovered_payload;
    hub_control(8'ha0, 6, 16'h2900, 0, 2, topology.device_address, "REF_HUB_HEADER", empty, 1);
    hub_length = discovered_payload[0];
    hub_control(8'ha0, 6, 16'h2900, 0, 16'(hub_length), topology.device_address, "REF_HUB", empty, 1);
    hub_ref = discovered_payload;

    set_hub_descriptor(hub_length);
    set_hub_descriptor(max_packet);
    set_hub_descriptor(max_packet + 1);
    set_descriptor(REQ_STD_DEVICE, 16'h0100, 0, 18);
    set_descriptor(REQ_STD_DEVICE, 16'h0100, 0, max_packet);
    set_descriptor(REQ_STD_DEVICE, 16'h0100, 0, max_packet + 1);
    set_descriptor(REQ_STD_CONFIGURATION, 16'h0200, 0, 25);
    set_descriptor(REQ_STD_CONFIGURATION, 16'h0200, 0, max_packet);
    set_descriptor(REQ_STD_CONFIGURATION, 16'h0200, 0, max_packet + 1);
    set_descriptor(REQ_STD_STRING, 16'h0301, 16'h0409, 10);
    set_descriptor(REQ_STD_STRING, 16'h0301, 16'h0409, max_packet);
    set_descriptor(REQ_STD_STRING, 16'h0301, 16'h0409, 2 * max_packet + 2);

    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(host_agent.prot, recorder);
    `uvm_info("USB_HUB_CTRL_WRITE", $sformatf("Control-write scenario complete: writes=%0d coverage=%0.1f%%",
      checked_writes, control_write_cg.get_inst_coverage()), UVM_LOW)
    completed = 1;
  endtask
endclass
