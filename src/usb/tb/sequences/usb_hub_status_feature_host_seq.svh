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
// Hub-recipient class requests on a configured hub (USB 2.0 11.24.2.1,
// 11.24.2.6, 11.24.2.12; Tables 11-17, 11-19, 11-20):
//   - GetHubStatus returns wHubStatus = wHubChange = 0 (embedded ports,
//     local power, no hub over-current: usb_app_hw_hub.m.vhdl hub_status(0)).
//   - ClearHubFeature(C_HUB_LOCAL_POWER / C_HUB_OVER_CURRENT) completes; it is
//     not an error to clear a change that is already clear.
//   - ClearHubFeature with any other selector, or a non-zero wIndex, is a
//     Request Error (STALL).
//   - SetHubFeature(C_HUB_*) is either a Request Error or a no-op (Table
//     11-20 note); expect_set_hub_feature selects which the image provides.
//     Any other selector is a Request Error.
//   - GetHubStatus with a non-zero wValue or wIndex is a Request Error.
//   - After every STALL the next SETUP must complete (USB 2.0 8.5.3.4).
// All requests are native SVT control transfers; STALL is checked as
// ABORTED with results_status bit 4 (class_svt_usb_transfer results_status).
class usb_hub_status_feature_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_status_feature_host_seq)

  localparam int unsigned SVT_USB_RESULTS_STALL_BIT = 4;

  // 1: the image routes SetHubFeature(C_HUB_*) to the class handler (no-op).
  bit expect_set_hub_feature;
  // 1: also require a Request Error for GetHubStatus with wLength != 4.
  bit check_wlength;
  int unsigned stall_checks;
  // Data stage of the last run_request() transfer (empty if none).
  byte unsigned last_payload[$];

  function new(string name = "usb_hub_status_feature_host_seq");
    super.new(name);
  endfunction

  function string request_name(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value, bit [15:0] index, bit [15:0] length);
    return $sformatf("bmRequestType=%02h bRequest=%0d wValue=%04h wIndex=%04h wLength=%0d", bmrequesttype, request, value, index, length);
  endfunction

  // One native control transfer that the hub must end with STALL.
  task hub_control_stall(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value,
                         bit [15:0] index, bit [15:0] length, string label);
    bit stalled;
    string outcome;

    `uvm_info("USB_HUB_STATUS", $sformatf("%s: expect STALL", label), UVM_LOW)
    run_request(bmrequesttype, request, value, index, length, label, stalled, outcome);
    if (!stalled) begin
      `uvm_fatal("USB_HUB_STATUS", $sformatf("%s: expected a Request Error (STALL), got %s", label, outcome))
    end
  endtask

  // One native control transfer; reports whether it ended with STALL.
  task run_request(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value,
                   bit [15:0] index, bit [15:0] length, string label, output bit stalled, output string outcome);
    svt_usb_transfer request_transfer;
    svt_usb_transfer completed_transfer;
    uvm_sequence_item response;
    uvm_object completed_object;
    string failure_reason;
    bit aligned_control;
    int unsigned control_max_packet_size;

    // USB 2.0 5.5.3: a data stage that delivers exactly wLength bytes ends without a zero-length packet.
    control_max_packet_size = usb_cfg.remote_device_cfg[device_anchor_index].endpoint_cfg[control_endpoint.anchor_index].max_packet_size;
    aligned_control = length != 0 && control_max_packet_size != 0 && length % control_max_packet_size == 0;
    `uvm_info("USB_HUB_STATUS", $sformatf("%s: %s", label, request_name(bmrequesttype, request, value, index, length)), UVM_LOW)
    last_payload.delete();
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
          setup_data_brequest == svt_usb_types::setup_data_brequest_enum'(request);
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == length;
          payload_start_ix == 0;
          payload_intended_byte_count == length;
          local::aligned_control -> aligned_transfer_ends_with_zero_length == 0;
        }) begin
      `uvm_fatal("USB_HUB_STATUS", $sformatf("Unable to randomize %s", label))
    end
    finish_item(request_transfer);
    get_response(response, request_transfer.get_transaction_id());
    if (response == null || response.get_sequence_id() != request_transfer.get_sequence_id()) begin
      `uvm_fatal("USB_HUB_STATUS", $sformatf("%s received an invalid routed response", label))
    end
    end_transfer_watch(completed_object);
    check_transfer_correlation(label, request_transfer, completed_object);
    if (!cast_completed_transfer(completed_object, completed_transfer, failure_reason)) begin
      `uvm_fatal("USB_HUB_STATUS", $sformatf("%s completion rejected: %s", label, failure_reason))
    end
    outcome = $sformatf("status=%s results=0x%0h bytes=%0d", completed_transfer.status.name(), completed_transfer.results_status,
      completed_transfer.payload == null ? 0 : completed_transfer.payload.byte_count);
    stalled = completed_transfer.status === svt_sequence_item::ABORTED && completed_transfer.results_status[SVT_USB_RESULTS_STALL_BIT] === 1'b1;
    if (completed_transfer.payload != null) begin
      for (int unsigned i = 0; i < completed_transfer.completed_payload_bytes(); i++) begin
        last_payload.push_back(completed_transfer.payload.data[i]);
      end
    end
    if (stalled) begin
      stall_checks++;
      `uvm_info("USB_HUB_STATUS", $sformatf("%s STALLed as required: results=0x%0h", label, completed_transfer.results_status), UVM_LOW)
    end
  endtask

  // Table 11-19 / 11-20: no local-power loss, no hub over-current, no changes.
  task get_hub_status(string label);
    byte unsigned expected[$];

    expected = '{8'h00, 8'h00, 8'h00, 8'h00};
    hub_control(8'ha0, 0, 0, 0, 4, topology.device_address, label, expected);
  endtask

  virtual task body();
    byte unsigned empty[$];
    bit [15:0] bad_clear[$];
    bit [15:0] bad_set[$];

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    get_hub_status("GET_HUB_STATUS_INITIAL");
    // 11.24.2.1: clearing an already-clear change is not an error.
    hub_control(8'h20, 1, 0, 0, 0, topology.device_address, "CLEAR_C_HUB_LOCAL_POWER", empty);
    hub_control(8'h20, 1, 1, 0, 0, topology.device_address, "CLEAR_C_HUB_OVER_CURRENT", empty);
    get_hub_status("GET_HUB_STATUS_AFTER_CLEAR");

    // Request Errors; each is followed by a request that must complete (8.5.3.4).
    bad_clear = '{16'd2, 16'd4, 16'd8, 16'd16, 16'd20, 16'hffff};
    foreach (bad_clear[i]) begin
      hub_control_stall(8'h20, 1, bad_clear[i], 0, 0, $sformatf("CLEAR_HUB_FEATURE_BAD_SELECTOR_%0d", bad_clear[i]));
      get_hub_status($sformatf("GET_HUB_STATUS_AFTER_BAD_CLEAR_%0d", i));
    end
    hub_control_stall(8'h20, 1, 0, 1, 0, "CLEAR_HUB_FEATURE_NONZERO_WINDEX");
    get_hub_status("GET_HUB_STATUS_AFTER_BAD_WINDEX");

    for (int unsigned selector = 0; selector < 2; selector++) begin
      if (expect_set_hub_feature) begin
        // Table 11-20 note: SetHubFeature may be a functional no-operation.
        hub_control(8'h20, 3, 16'(selector), 0, 0, topology.device_address, $sformatf("SET_HUB_FEATURE_%0d_NOOP", selector), empty);
      end else begin
        hub_control_stall(8'h20, 3, 16'(selector), 0, 0, $sformatf("SET_HUB_FEATURE_%0d_REQUEST_ERROR", selector));
      end
      get_hub_status($sformatf("GET_HUB_STATUS_AFTER_SET_%0d", selector));
    end
    bad_set = '{16'd2, 16'd16};
    foreach (bad_set[i]) begin
      hub_control_stall(8'h20, 3, bad_set[i], 0, 0, $sformatf("SET_HUB_FEATURE_BAD_SELECTOR_%0d", bad_set[i]));
    end

    hub_control_stall(8'ha0, 0, 1, 0, 4, "GET_HUB_STATUS_NONZERO_WVALUE");
    hub_control_stall(8'ha0, 0, 0, 1, 4, "GET_HUB_STATUS_NONZERO_WINDEX");
    if (check_wlength) begin
      hub_control_stall(8'ha0, 0, 0, 0, 2, "GET_HUB_STATUS_WLENGTH_2");
    end
    get_hub_status("GET_HUB_STATUS_FINAL");

    completed = validated_transfer_count > 0 && stall_checks > 0;
    `uvm_info("USB_HUB_STATUS", $sformatf("Hub status/feature checks complete: transfers=%0d stalls=%0d set_hub_feature=%s",
      validated_transfer_count, stall_checks, expect_set_hub_feature ? "no-op" : "STALL"), UVM_LOW)
  endtask
endclass
