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

// Sends one unsupported control OUT request and requires STALL termination.
// The DUT-side sequence programs EP0 STALL descriptors in response to the
// received SETUP packet, and this sequence verifies the resulting STALL
// handshake via the Synopsys SVT USB VIP's built-in transfer status reporting
// and protocol/link checks (enabled by default via register_default_chks = 1,
// enable_default_chks = 1 in protocolChecks.html,
// transaction/class_svt_usb_transfer.html#item_results_status,
// coverage/class_svt_usb_protocol_ep_sc.html, and
// coverage/class_svt_usb_link_20_sc.html):
//   - svt_usb_transfer::status == svt_sequence_item::ABORTED and
//     svt_usb_transfer::results_status[4] == 1'b1:
//     Verifies the USB 2.0 control transfer was aborted due to a STALL
//     handshake from the device.
//   - svt_usb_protocol_ep_sc:
//     * device_setup_payload_check, valid_device_response_check,
//       packet_error_check, data_toggle_check
//   - svt_usb_link_20_sc:
//     * unexpected_response_check
class usb_unsupported_request_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_unsupported_request_host_seq)

  localparam int unsigned SVT_USB_RESULTS_STALL_BIT = 4;
  localparam byte unsigned DEFAULT_UNSUPPORTED_REQUEST = 8'h7f;
  localparam bit [15:0] DEFAULT_REQUEST_VALUE = 16'h0000;
  localparam bit [15:0] DEFAULT_REQUEST_INDEX = 16'h0000;
  localparam int unsigned DEFAULT_PAYLOAD_BYTE_COUNT = 4;

  usb_endpoint_cfg control_endpoint;
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  time control_transfer_timeout = USB_DEFAULT_CONTROL_TRANSFER_TIMEOUT;
  byte unsigned unsupported_request = DEFAULT_UNSUPPORTED_REQUEST;
  bit [15:0] request_value = DEFAULT_REQUEST_VALUE;
  bit [15:0] request_index = DEFAULT_REQUEST_INDEX;
  int unsigned payload_byte_count = DEFAULT_PAYLOAD_BYTE_COUNT;
  // bmRequestType fields; the defaults are a standard control OUT to the device.
  svt_usb_types::setup_data_bmrequesttype_dir_enum request_direction = svt_usb_types::HOST_TO_DEVICE;
  svt_usb_types::setup_data_bmrequesttype_type_enum request_type = svt_usb_types::STANDARD;
  svt_usb_types::setup_data_bmrequesttype_recipient_enum request_recipient = svt_usb_types::BMREQ_DEVICE;
  // 1: a completion other than STALL is fatal. 0: report it in stalled and let the caller judge.
  bit expect_stall_only = 1'b1;
  bit stalled;
  // Completed with ACCEPT and no error results. With expect_stall_only = 0, a request
  // can be neither accepted nor stalled (for example NAKs until the host gives up).
  bit accepted;
  // results_status bit 5: the transfer ended on a zero-length packet, the normal
  // Status stage of a request without a Data stage.
  localparam bit [`SVT_USB_RESULTS_STATUS_SIZE - 1:0] RESULTS_ZLP_END = 'h20;

  function new(string name = "usb_unsupported_request_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_UNSUPPORTED_HOST";
  endfunction

  // Drive the unsupported SETUP and payload, then require STALL abort status.
  virtual task body();
    svt_usb_transfer request_transfer;
    svt_usb_transfer completed_transfer;
    uvm_sequence_item response;
    uvm_object completed_object;
    string failure_reason;
    bit [`SVT_USB_RESULTS_STATUS_SIZE - 1:0] expected_stall_results;

    completed = 1'b0;
    if (control_endpoint == null || !control_endpoint.anchor_index_valid) begin
      `uvm_fatal(report_id(), "An applied EP0 endpoint configuration is required")
    end
    resolve_host_context();
    request_transfer = svt_usb_transfer::type_id::create("unsupported_request");
    `uvm_info(
      report_id(),
      $sformatf(
        "Submitting unsupported control %s request 0x%02h (wValue=0x%04h wIndex=0x%04h) with %0d data bytes",
        request_direction.name(),
        unsupported_request,
        request_value,
        request_index,
        payload_byte_count
      ),
      UVM_LOW
    )

    begin_transfer_watch("Unsupported control OUT", control_transfer_timeout);
    start_item(request_transfer, -1, p_sequencer.xfer_sequencer);
    request_transfer.cfg = usb_cfg;
    if (payload_byte_count > 0 && request_direction == svt_usb_types::HOST_TO_DEVICE) begin
      request_transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
      request_transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    end
    request_transfer.fix_anchors(device_anchor(device_address), control_endpoint.anchor_index, 0);
    if (!request_transfer.randomize() with {
          xfer_type == svt_usb_transfer::CONTROL_TRANSFER;
          device_address == local::device_address;
          setup_data_bmrequesttype_dir == local::request_direction;
          setup_data_bmrequesttype_type == local::request_type;
          setup_data_bmrequesttype_recipient == local::request_recipient;
          setup_data_brequest == local::unsupported_request;
          setup_data_w_value == local::request_value;
          setup_data_w_index == local::request_index;
          setup_data_w_length == local::payload_byte_count;
          payload_intended_byte_count == local::payload_byte_count;
        }) begin
      `uvm_fatal(report_id(), "Unable to randomize unsupported control request")
    end
    if (request_direction == svt_usb_types::HOST_TO_DEVICE) begin
      for (int unsigned byte_index = 0; byte_index < payload_byte_count; byte_index++) begin
        request_transfer.payload.data[byte_index] = 8'ha0 + byte_index;
      end
    end
    finish_item(request_transfer);
    get_response(response, request_transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != request_transfer.get_sequence_id()) begin
      `uvm_fatal(report_id(), "Unsupported control OUT received an invalid routed response")
    end

    end_transfer_watch(completed_object);
    check_transfer_correlation("Unsupported control OUT", request_transfer, completed_object);
    if (!cast_completed_transfer(completed_object, completed_transfer, failure_reason)) begin
      `uvm_fatal(report_id(), $sformatf("Unsupported request completion rejected: %s", failure_reason))
    end
    expected_stall_results = '0;
    expected_stall_results[SVT_USB_RESULTS_STALL_BIT] = 1'b1;
    stalled = completed_transfer.status === svt_sequence_item::ABORTED && completed_transfer.results_status === expected_stall_results;
    accepted = completed_transfer.status === svt_sequence_item::ACCEPT && (completed_transfer.results_status & ~RESULTS_ZLP_END) === '0;
    if (!stalled && !expect_stall_only) begin
      completed = 1'b1;
      `uvm_info(report_id(), $sformatf("Request was not STALLed: status=%s results=0x%0h",
        completed_transfer.status.name(), completed_transfer.results_status), UVM_LOW)
      return;
    end
    if (!stalled) begin
      `uvm_fatal(
        report_id(),
        $sformatf(
          "Unsupported control request did not abort with STALL: status=%s results=0x%0h expected_results=0x%0h",
          completed_transfer.status.name(),
          completed_transfer.results_status,
          expected_stall_results
        )
      )
    end

    completed = 1'b1;
    `uvm_info(
      report_id(),
      $sformatf(
        "Unsupported request aborted with STALL as expected: status=%s results=0x%0h",
        completed_transfer.status.name(),
        completed_transfer.results_status
      ),
      UVM_LOW
    )
  endtask
endclass
