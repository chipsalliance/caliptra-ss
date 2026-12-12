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
//
// One native SVT bulk or interrupt transfer to any hub-topology anchor
// (hub = 0, DEV0 = 1, DEV1 = 2). Completion is taken from the submitted
// item's own end_event, as usb_ocp_base_epn_host_seq does, so several of
// these sequences may run at once without sharing the NOTIFY_USB_TRANSFER_ENDED
// stream that usb_host_base_seq uses for single-outstanding scenarios.
//
// Expected outcomes:
//   - ACCEPT: status ACCEPT, results_status 0, exact byte count; IN data must
//     match expected_in (when supplied) or the incrementing payload pattern.
//   - STALL: the SVT host ends a USB 2.0 transfer that received STALL with
//     ABORTED status and results_status bit 4 set
//     (class_svt_usb_transfer.html, results_status bit 4).
class usb_dual_dev_ep_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_dual_dev_ep_host_seq)

  typedef enum {EXPECT_ACCEPT, EXPECT_STALL} outcome_e;

  int unsigned device_anchor_index;
  bit [6:0] device_address;
  int unsigned endpoint_anchor_index;
  bit [3:0] ep_number;
  usb_direction_e direction;
  usb_transfer_type_e transfer_type = USB_TRANSFER_TYPE_BULK;
  int unsigned max_packet_size;
  int unsigned payload_byte_count;
  logic [7:0] payload_base;
  int unsigned payload_offset;
  byte unsigned expected_in[$];
  outcome_e expected_outcome = EXPECT_ACCEPT;
  time transfer_timeout = 1ms;
  string transfer_label = "Dual-device transfer";

  svt_usb_transfer completed_transfer;
  realtime submitted_at;
  realtime ended_at;

  function new(string name = "usb_dual_dev_ep_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_DUAL_DEV_HOST";
  endfunction

  // Copy protocol identity from a bench endpoint configuration.
  function void set_endpoint(usb_endpoint_cfg endpoint);
    if (endpoint == null || !endpoint.anchor_index_valid) begin
      `uvm_fatal(report_id(), "A bench endpoint with a valid VIP anchor is required")
    end
    endpoint_anchor_index = endpoint.anchor_index;
    ep_number = 4'(endpoint.ep_number);
    direction = endpoint.direction;
    transfer_type = endpoint.transfer_type;
    max_packet_size = endpoint.max_packet_size;
  endfunction

  // Byte n of a payload stream. The n >> 8 term makes every 256-byte block
  // different, so a 512-byte HS packet read from the wrong offset miscompares.
  static function logic [7:0] stream_byte(logic [7:0] base, int unsigned stream_index);
    return base + 8'(stream_index) + 8'(stream_index >> 8);
  endfunction

  function logic [7:0] payload_byte(int unsigned byte_index);
    return stream_byte(payload_base, payload_offset + byte_index);
  endfunction

  function svt_usb_transfer::transfer_type_enum native_type();
    if (transfer_type == USB_TRANSFER_TYPE_INTERRUPT) begin
      return direction == USB_DIRECTION_IN ? svt_usb_transfer::INTERRUPT_IN_TRANSFER : svt_usb_transfer::INTERRUPT_OUT_TRANSFER;
    end
    return direction == USB_DIRECTION_IN ? svt_usb_transfer::BULK_IN_TRANSFER : svt_usb_transfer::BULK_OUT_TRANSFER;
  endfunction

  virtual task body();
    svt_usb_transfer transfer;
    svt_usb_transfer::transfer_type_enum expected_type;
    bit aligned_payload;
    bit no_zlp;
    bit ended;

    completed = 1'b0;
    if (!(transfer_type inside {USB_TRANSFER_TYPE_BULK, USB_TRANSFER_TYPE_INTERRUPT}) ||
        payload_byte_count == 0 || max_packet_size == 0 || $isunknown(payload_base)) begin
      `uvm_fatal(report_id(), $sformatf("%s: bulk/interrupt endpoint, nonzero size and known payload required", transfer_label))
    end
    resolve_host_context(1'b1);
    if (device_anchor_index >= usb_cfg.remote_device_cfg.size()) begin
      `uvm_fatal(report_id(), $sformatf("%s: device anchor %0d is not configured", transfer_label, device_anchor_index))
    end
    expected_type = native_type();
    aligned_payload = (payload_byte_count % max_packet_size) == 0;
    // USB2 5.3.2/5.7.3: an exact-length transfer needs no ZLP when the native
    // endpoint permits it; otherwise the VIP keeps its own termination rule.
    no_zlp = aligned_payload &&
             usb_cfg.remote_device_cfg[device_anchor_index].endpoint_cfg[endpoint_anchor_index].allow_aligned_transfer_without_zero_length;
    transfer = svt_usb_transfer::type_id::create("dual_dev_transfer");
    // One deadline bounds submission, the routed response and the item's end.
    ended = 1'b0;
    submitted_at = $realtime;
    fork
      begin
        fork
          begin
            submit_and_wait(transfer, expected_type, no_zlp);
            ended = 1'b1;
          end
          begin
            #(transfer_timeout);
          end
        join_any
        disable fork;
      end
    join
    if (!ended) begin
      `uvm_fatal(report_id(), $sformatf("%s did not end within %0t of submission", transfer_label, transfer_timeout))
    end
    ended_at = $realtime;
    completed_transfer = transfer;
    check_outcome(transfer);
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s %s: bytes=%0d submit=%0t end=%0t", transfer_label,
      expected_outcome == EXPECT_STALL ? "stalled as expected" : "accepted",
      transfer.completed_payload_bytes(), submitted_at, ended_at), UVM_LOW)
  endtask

  // Submit one native item and wait for its routed response and end_event.
  protected task submit_and_wait(svt_usb_transfer transfer, svt_usb_transfer::transfer_type_enum expected_type, bit no_zlp);
    uvm_sequence_item response;
    int scheduled_microframe;

    start_item(transfer, -1, p_sequencer.xfer_sequencer);
    transfer.cfg = usb_cfg;
    transfer.fix_anchors(device_anchor_index, endpoint_anchor_index, 0);
    if (direction == USB_DIRECTION_OUT) begin
      transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
      transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    end
    scheduled_microframe = -1;
    if (transfer_type == USB_TRANSFER_TYPE_INTERRUPT) begin
      transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
      transfer.reasonable_end_uframe_bus_interval.constraint_mode(0);
      // Native windows are 125 us ticks; an FS frame is eight ticks. Start in a
      // later (micro)frame so each poll is a new periodic service opportunity.
      if (usb_cfg.remote_device_cfg[device_anchor_index].connected_bus_speed == svt_usb_types::FS) begin
        scheduled_microframe = int'((((shared_status.local_host_status.micro_frame_count / 8) + 1) * 8) & 'h3fff);
      end else begin
        scheduled_microframe = int'((shared_status.local_host_status.micro_frame_count + 2) & 'h3fff);
      end
    end
    if (!transfer.randomize() with {
          xfer_type == expected_type;
          device_address == local::device_address;
          endpoint_number == local::ep_number;
          payload_intended_byte_count == local::payload_byte_count;
          local::no_zlp -> aligned_transfer_ends_with_zero_length == 0;
          if (local::scheduled_microframe >= 0) {
            start_uframe_bus_interval == local::scheduled_microframe;
            end_uframe_bus_interval == -1;
          }
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", transfer_label))
    end
    if (direction == USB_DIRECTION_OUT) begin
      for (int unsigned byte_index = 0; byte_index < payload_byte_count; byte_index++) begin
        transfer.payload.data[byte_index] = payload_byte(byte_index);
      end
    end
    `uvm_info(report_id(), $sformatf("%s submit: anchor=%0d addr=%0d ep=%0d %s %s bytes=%0d expect=%s",
      transfer_label, device_anchor_index, device_address, ep_number, direction.name(), transfer_type.name(),
      payload_byte_count, expected_outcome.name()), UVM_LOW)
    finish_item(transfer);
    get_response(response, transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != transfer.get_sequence_id() ||
        response.get_transaction_id() != transfer.get_transaction_id()) begin
      `uvm_fatal(report_id(), $sformatf("%s received a wrong routed response", transfer_label))
    end
    transfer.end_event.wait_on();
  endtask

  protected function void check_outcome(svt_usb_transfer transfer);
    string context_text;

    context_text = $sformatf("status=%s results=0x%0h type=%s addr=%0d ep=%0d bytes=%0d",
      transfer.status.name(), transfer.results_status, transfer.xfer_type.name(),
      transfer.device_address, transfer.endpoint_number, transfer.completed_payload_bytes());
    if (transfer.device_address !== device_address || transfer.endpoint_number !== ep_number ||
        transfer.xfer_type !== native_type()) begin
      `uvm_fatal(report_id(), $sformatf("%s identity changed: %s", transfer_label, context_text))
    end
    if (expected_outcome == EXPECT_STALL) begin
      if (transfer.status !== svt_sequence_item::ABORTED || transfer.results_status[4] !== 1'b1) begin
        `uvm_fatal(report_id(), $sformatf("%s expected a STALL-ended transfer: %s", transfer_label, context_text))
      end
      return;
    end
    if (transfer.status !== svt_sequence_item::ACCEPT || transfer.results_status !== '0 ||
        transfer.completed_payload_bytes() !== payload_byte_count) begin
      `uvm_fatal(report_id(), $sformatf("%s expected ACCEPT with %0d bytes: %s", transfer_label, payload_byte_count, context_text))
    end
    if (direction == USB_DIRECTION_IN) begin
      for (int unsigned byte_index = 0; byte_index < payload_byte_count; byte_index++) begin
        logic [7:0] expected_byte;
        logic [7:0] observed_byte;

        expected_byte = expected_in.size() != 0 ? expected_in[byte_index] : payload_byte(byte_index);
        observed_byte = transfer.payload.get_byte_val(byte_index);
        if (observed_byte !== expected_byte) begin
          `uvm_fatal(report_id(), $sformatf("%s IN byte %0d is 0x%02h, expected 0x%02h", transfer_label, byte_index, observed_byte, expected_byte))
        end
      end
    end
  endfunction
endclass
