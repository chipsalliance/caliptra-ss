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

// Hub EP0 control-read Data stage length and termination:
// - USB 2.0 9.3.5: never return more than wLength; wLength = 0 has no Data stage.
// - USB 2.0 9.4.3: a longer descriptor returns only its initial bytes; a shorter
//   one ends with a short packet.
// - USB 2.0 5.5.3: all Data packets are wMaxPacketSize except the last.
// - USB 2.0 8.5.3.2: a structure that is an exact multiple of wMaxPacketSize and
//   shorter than wLength ends with a zero-length packet.
// - USB 2.0 8.6.4: if the host ACK of the last Data packet is lost, a retried IN
//   gets the same packet again. (8.5.3.3, Status without a retry, is not reachable:
//   the SVT host always retries after invalidating its own ACK.)
// The 64-byte (exactly wMaxPacketSize) object needs the string64 hub image.
class usb_hub_control_read_length_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_control_read_length_host_seq)

  typedef enum {OBJ_DEVICE, OBJ_CONFIGURATION, OBJ_HUB, OBJ_STRING64, OBJ_LANGID, OBJ_STRING_DE, OBJ_STRING_EN} object_e;
  typedef enum {LEN_ZERO, LEN_LESS, LEN_EQUAL, LEN_MORE} relation_e;
  typedef enum {END_NO_DATA, END_AT_WLENGTH, END_SHORT_PACKET, END_ZERO_LENGTH_PACKET} ending_e;

  // SVT caps a control transfer at 16 x wMaxPacketSize
  // (svt_usb_transfer reasonable_fixed_transfer_size_non_isoc_intr, re-enabled at randomize).
  localparam int unsigned MAX_WLENGTH = 1024;
  localparam bit [127:0] RESULTS_ZLP_END = 128'h20;
  localparam int unsigned RESULTS_STALL_BIT = 4;

  bit string64;
  byte unsigned string64_data[$];
  // Two-language string image (usb_hub_image_langid).
  bit langid;
  byte unsigned langid_data[$];
  byte unsigned string_de_data[$];
  byte unsigned string_en_data[$];
  int unsigned max_packet;
  int unsigned checked_reads;
  usb_control_read_recorder_callback recorder;
  object_e sampled_object;
  relation_e sampled_relation;
  ending_e sampled_ending;
  bit sampled_lost_ack;

  covergroup control_read_cg;
    option.per_instance = 1;
    object_cp: coverpoint sampled_object;
    relation_cp: coverpoint sampled_relation;
    ending_cp: coverpoint sampled_ending;
    lost_ack_cp: coverpoint sampled_lost_ack;
    object_x_relation: cross object_cp, relation_cp {
      ignore_bins zero_only_device = binsof(relation_cp) intersect {LEN_ZERO} && !binsof(object_cp) intersect {OBJ_DEVICE};
    }
  endgroup

  function new(string name = "usb_hub_control_read_length_host_seq");
    super.new(name);
    control_read_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_CTRL_READ";
  endfunction

  // One native control read on the hub EP0; returns the completed transfer.
  task control_read(byte unsigned bmrequesttype, bit [15:0] value, bit [15:0] index, bit [15:0] length,
                    string label, output svt_usb_transfer completed_transfer);
    svt_usb_transfer request_transfer;
    uvm_sequence_item response;
    uvm_object completed_object;
    string failure_reason;
    bit aligned;
    aligned = length != 0 && length % max_packet == 0;
    request_transfer = svt_usb_transfer::type_id::create({label, "_request"});
    begin_transfer_watch(label, control_transfer_timeout);
    start_item(request_transfer, -1, p_sequencer.xfer_sequencer);
    request_transfer.cfg = usb_cfg;
    request_transfer.fix_anchors(device_anchor_index, control_endpoint.anchor_index, 0);
    if (!request_transfer.randomize() with {
          xfer_type == svt_usb_transfer::CONTROL_TRANSFER;
          device_address == topology.device_address;
          setup_data_bmrequesttype_dir == svt_usb_types::setup_data_bmrequesttype_dir_enum'(bmrequesttype[7]);
          setup_data_bmrequesttype_type == svt_usb_types::setup_data_bmrequesttype_type_enum'(bmrequesttype[6:5]);
          setup_data_bmrequesttype_recipient == svt_usb_types::setup_data_bmrequesttype_recipient_enum'(bmrequesttype[4:0]);
          setup_data_brequest == svt_usb_types::GET_DESCRIPTOR;
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == length;
          payload_start_ix == 0;
          payload_intended_byte_count == length;
          if (aligned) aligned_transfer_ends_with_zero_length == 0;
        }) begin
      `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("Unable to randomize %s", label))
    end
    finish_item(request_transfer);
    get_response(response, request_transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != request_transfer.get_sequence_id()) begin
      `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("%s received an invalid routed response", label))
    end
    end_transfer_watch(completed_object);
    check_transfer_correlation(label, request_transfer, completed_object);
    if (!cast_completed_transfer(completed_object, completed_transfer, failure_reason)) begin
      `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("%s completion rejected: %s", label, failure_reason))
    end
  endtask

  // Report one failed check of a read; a read that hits tracked usb2 behavior goes
  // through usb_usb2_behavior so the default regression stays green.
  function void read_check(string usb2_issue, string message);
    if (usb2_issue == "") begin
      `uvm_error("USB_HUB_CTRL_READ", message)
    end else begin
      void'(usb_usb2_behavior("USB_HUB_CTRL_READ", usb2_issue, message));
    end
  endfunction

  // Read `length` bytes of a descriptor whose full content is `reference` and check
  // the returned bytes and the Data packet sizes.
  task check_read(object_e object, byte unsigned bmrequesttype, bit [15:0] value, bit [15:0] index,
                  byte unsigned reference[$], bit [15:0] length, bit lose_ack = 1'b0);
    svt_usb_transfer done;
    string label;
    int unsigned expected;
    int unsigned total;
    int unsigned packets;
    ending_e ending;
    relation_e relation;
    string usb2_issue;
    bit payload_matches;
    label = $sformatf("%s_WLENGTH_%0d%s", object.name(), length, lose_ack ? "_LOST_ACK" : "");
    expected = length < reference.size() ? length : reference.size();
    relation = length == 0 ? LEN_ZERO : length < reference.size() ? LEN_LESS :
               length == reference.size() ? LEN_EQUAL : LEN_MORE;
    // Reads that hit tracked usb2 behavior (chipsalliance/usb2#176: STALL instead of a ZLP after a
    // 64-byte response shorter than wLength; #178: the earlier German entry clamps wLength).
    usb2_issue = "";
    if (object == OBJ_STRING64 && length > 64) usb2_issue = "chipsalliance/usb2#176";
    if (object == OBJ_STRING_EN && length > string_de_data.size()) usb2_issue = "chipsalliance/usb2#178";
    recorder.arm(topology.device_address, lose_ack);
    control_read(bmrequesttype, value, index, length, label, done);
    recorder.disarm();
    payload_matches = 1;
    for (int unsigned i = 0; i < expected && i < done.completed_payload_bytes(); i++) begin
      if (done.payload.get_byte_val(i) !== reference[i]) begin
        payload_matches = 0;
        `uvm_error("USB_HUB_CTRL_READ", $sformatf("%s: byte %0d=%02h, expected %02h", label, i, done.payload.get_byte_val(i), reference[i]))
        break;
      end
    end
    // results_status bit 5 = finished on a 0-length Data packet (a normal end).
    if (usb2_issue == "chipsalliance/usb2#176" && payload_matches && done.status === svt_sequence_item::ABORTED &&
        done.results_status === (128'h1 << RESULTS_STALL_BIT) && done.completed_payload_bytes() == 64 &&
        recorder.data_sizes.size() == 1 && recorder.data_sizes[0] == 64 && recorder.data_pids[0] == svt_usb_packet::DATA1 &&
        recorder.out_tokens == 0 && recorder.handshakes.size() != 0 && recorder.handshakes[$] == "IN->STALL") begin
      read_check(usb2_issue, $sformatf("%s: Data-stage IN STALL after the complete 64-byte descriptor", label));
      return;
    end
    // The #176 waiver covers only the exact STALL signature above.
    if (usb2_issue == "chipsalliance/usb2#176") usb2_issue = "";
    if (done.status !== svt_sequence_item::ACCEPT || (done.results_status & ~RESULTS_ZLP_END) !== 0) begin
      `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("%s: transfer status=%s results=0x%0h data_packets=%p handshakes=%p OUT_tokens=%0d",
        label, done.status.name(), done.results_status, recorder.data_sizes, recorder.handshakes, recorder.out_tokens))
    end
    if (lose_ack && !recorder.ack_invalidated) `uvm_fatal("USB_HUB_CTRL_READ", {label, ": no Data-stage ACK was invalidated"})
    if (done.completed_payload_bytes() != expected) begin
      read_check(usb2_issue, $sformatf("%s: %0d bytes returned, expected min(wLength=%0d, length=%0d)=%0d",
        label, done.completed_payload_bytes(), length, reference.size(), expected));
    end
    total = 0;
    packets = recorder.data_sizes.size();
    if (lose_ack) begin
      // The SVT host retries the IN whose ACK it invalidated; the device must resend
      // the same single Data packet (USB 2.0 8.6.4), then the Status stage completes.
      if (expected > max_packet || packets != 2 || recorder.data_sizes[0] != expected || recorder.data_sizes[1] != expected) begin
        `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("%s: expected one %0d-byte packet and one retransmission, saw %p", label, expected, recorder.data_sizes))
      end
      if (recorder.data_pids[0] !== recorder.data_pids[1] || recorder.data_bytes[0] !== recorder.data_bytes[1]) begin
        `uvm_error("USB_HUB_CTRL_READ", $sformatf("%s: retransmission changed the Data PID or payload", label))
      end
      recorder.data_sizes.delete(0);
      packets = 1;
    end
    foreach (recorder.data_sizes[i]) begin
      total += recorder.data_sizes[i];
      if (recorder.data_sizes[i] > max_packet) begin
        read_check(usb2_issue, $sformatf("%s: Data packet %0d has %0d bytes > wMaxPacketSize %0d", label, i, recorder.data_sizes[i], max_packet));
      end
      if (i + 1 < packets && recorder.data_sizes[i] != max_packet) begin
        read_check(usb2_issue, $sformatf("%s: non-final Data packet %0d has %0d bytes", label, i, recorder.data_sizes[i]));
      end
    end
    if (length != 0 && total != expected) begin
      read_check(usb2_issue, $sformatf("%s: Data packets carry %0d bytes, expected %0d: %p", label, total, expected, recorder.data_sizes));
    end
    if (length == 0) begin
      // No Data stage: the Status stage is IN and the device returns one zero-length packet.
      ending = END_NO_DATA;
      if (packets != 1 || recorder.data_sizes[0] != 0 || recorder.out_tokens != 0) begin
        read_check(usb2_issue, $sformatf("%s: wLength 0 needs only an IN Status ZLP, saw data=%p OUT tokens=%0d",
          label, recorder.data_sizes, recorder.out_tokens));
      end
    end else if (expected == length) begin
      ending = END_AT_WLENGTH;
      if (packets != (expected + max_packet - 1) / max_packet) begin
        read_check(usb2_issue, $sformatf("%s: Data stage at wLength needs %0d packets, saw %p",
          label, (expected + max_packet - 1) / max_packet, recorder.data_sizes));
      end
    end else begin
      if (packets == 0 || recorder.data_sizes[packets - 1] >= max_packet) begin
        read_check(usb2_issue, $sformatf("%s: Data stage shorter than wLength must end with a short packet: %p", label, recorder.data_sizes));
      end
      ending = expected % max_packet == 0 ? END_ZERO_LENGTH_PACKET : END_SHORT_PACKET;
      if (ending == END_ZERO_LENGTH_PACKET && (packets == 0 || recorder.data_sizes[packets - 1] != 0)) begin
        read_check(usb2_issue, $sformatf("%s: %0d-byte structure needs a zero-length packet: %p", label, expected, recorder.data_sizes));
      end
    end
    sampled_object = object;
    sampled_relation = relation;
    sampled_ending = ending;
    sampled_lost_ack = lose_ack;
    control_read_cg.sample();
    checked_reads++;
    `uvm_info("USB_HUB_CTRL_READ", $sformatf("%s: %0d bytes, packets=%p, %s/%s", label, done.completed_payload_bytes(),
      recorder.data_sizes, relation.name(), ending.name()), UVM_LOW)
  endtask

  task sweep(object_e object, byte unsigned bmrequesttype, bit [15:0] value, bit [15:0] index,
             byte unsigned reference[$], int unsigned lengths[$]);
    foreach (lengths[i]) check_read(object, bmrequesttype, value, index, reference, 16'(lengths[i]));
  endtask

  virtual task body();
    byte unsigned empty[$];
    byte unsigned device_ref[$];
    byte unsigned configuration_ref[$];
    byte unsigned hub_ref[$];
    int unsigned total;
    int unsigned hub_length;
    completed = 0;
    checked_reads = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null) begin
      `uvm_fatal("USB_HUB_CTRL_READ", "Hub control-read scenario requires topology and control endpoint")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    max_packet = usb_cfg.remote_device_cfg[0].endpoint_cfg[control_endpoint.anchor_index].max_packet_size;
    if (max_packet != 64) `uvm_fatal("USB_HUB_CTRL_READ", $sformatf("Hub EP0 wMaxPacketSize is %0d, expected 64", max_packet))
    // USB 2.0 5.5.3: a control read also ends when exactly wLength bytes arrive,
    // so an aligned wLength needs no ZLP. Allow that in the SVT EP0 model.
    begin
      svt_usb_configuration next_cfg;
      if (!$cast(next_cfg, usb_cfg.clone())) `uvm_fatal("USB_HUB_CTRL_READ", "Cannot clone host configuration")
      next_cfg.remote_device_cfg[0].endpoint_cfg[control_endpoint.anchor_index].allow_aligned_transfer_without_zero_length = 1;
      host_agent.reconfigure(next_cfg);
      usb_cfg = next_cfg;
    end
    recorder = usb_control_read_recorder_callback::type_id::create("control_read_recorder");
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(host_agent.prot, recorder);

    // References: exact-length reads after INIT.
    hub_control(8'h80, 6, 16'h0100, 0, 18, topology.device_address, "REF_DEVICE", empty, 1);
    device_ref = discovered_payload;
    hub_control(8'h80, 6, 16'h0200, 0, 9, topology.device_address, "REF_CONFIGURATION_HEADER", empty, 1);
    total = {discovered_payload[3], discovered_payload[2]};
    hub_control(8'h80, 6, 16'h0200, 0, 16'(total), topology.device_address, "REF_CONFIGURATION", empty, 1);
    configuration_ref = discovered_payload;
    hub_control(8'ha0, 6, 16'h2900, 0, 2, topology.device_address, "REF_HUB_HEADER", empty, 1);
    hub_length = discovered_payload[0];
    hub_control(8'ha0, 6, 16'h2900, 0, 16'(hub_length), topology.device_address, "REF_HUB", empty, 1);
    hub_ref = discovered_payload;

    sweep(OBJ_DEVICE, 8'h80, 16'h0100, 0, device_ref, '{1, 8, 17, 18, 19, 64, 65, 255, MAX_WLENGTH});
    sweep(OBJ_CONFIGURATION, 8'h80, 16'h0200, 0, configuration_ref, '{1, 9, total - 1, total, total + 1, 64, 255});
    sweep(OBJ_HUB, 8'ha0, 16'h2900, 0, hub_ref, '{1, 7, hub_length - 1, hub_length, hub_length + 1, 64, 255});
    // USB 2.0 9.3.5: wLength 0 means no Data stage.
    check_read(OBJ_DEVICE, 8'h80, 16'h0100, 0, device_ref, 0);
    // USB 2.0 8.6.4: the hub misses the host ACK for its last (only) Data packet.
    check_read(OBJ_DEVICE, 8'h80, 16'h0100, 0, device_ref, 18, 1'b1);
    check_read(OBJ_CONFIGURATION, 8'h80, 16'h0200, 0, configuration_ref, 255, 1'b1);
    check_read(OBJ_DEVICE, 8'h80, 16'h0100, 0, device_ref, 18);
    if (string64) begin
      if (string64_data.size() != 64) `uvm_fatal("USB_HUB_CTRL_READ", "string64 reference must be 64 bytes")
      sweep(OBJ_STRING64, 8'h80, 16'h0301, 16'h0409, string64_data, '{1, 63, 64, 65, 128, 255, MAX_WLENGTH});
      check_read(OBJ_STRING64, 8'h80, 16'h0301, 16'h0409, string64_data, 64, 1'b1);
    end

    if (langid) begin
      // USB 2.0 9.6.7: String 0 lists the LANGIDs; strings are selected by wIndex.
      // The German entry precedes the English one and is shorter; the English
      // request must return all 20 bytes of its own entry.
      sweep(OBJ_LANGID, 8'h80, 16'h0300, 0, langid_data, '{2, 6, 255});
      sweep(OBJ_STRING_EN, 8'h80, 16'h0301, 16'h0409, string_en_data, '{2, 10, 11, 19, 20, 21, 255});
      sweep(OBJ_STRING_DE, 8'h80, 16'h0301, 16'h0407, string_de_data, '{2, 9, 10, 11, 255});
    end

    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(host_agent.prot, recorder);
    `uvm_info("USB_HUB_CTRL_READ", $sformatf("Control-read scenario complete: reads=%0d coverage=%0.1f%%",
      checked_reads, control_read_cg.get_inst_coverage()), UVM_LOW)
    completed = 1;
  endtask
endclass
