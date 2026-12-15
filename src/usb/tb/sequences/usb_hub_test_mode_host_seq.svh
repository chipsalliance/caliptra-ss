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
// Records, for one device address, each IN or SETUP token and the device's
// handshake or data PID that follows it (host_agent.link_mon wire packets).
class usb_hub_test_mode_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_hub_test_mode_recorder)

  int unsigned device_address;
  bit open;
  int unsigned open_endpoint;
  svt_usb_packet::pid_name_enum open_token;
  string events[$];
  int unsigned in_naks[int unsigned];
  int unsigned in_data[int unsigned];
  int unsigned in_responses[int unsigned];

  function new(string name = "usb_hub_test_mode_recorder");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    pid = pkt.get_pid_name_val();
    if (pkt.pid_type == svt_usb_packet::TOKEN && pid != svt_usb_packet::SOF) begin
      open = (pid == svt_usb_packet::IN || pid == svt_usb_packet::SETUP) && pkt.device_address == device_address;
      open_endpoint = pkt.ept_num;
      open_token = pid;
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;

    if (!open) begin
      return;
    end
    pid = pkt.get_pid_name_val();
    events.push_back($sformatf("%s ep%0d -> %s @%0t", open_token.name(), open_endpoint, pid.name(), $time));
    if (open_token == svt_usb_packet::IN) begin
      in_responses[open_endpoint]++;
      if (pid == svt_usb_packet::NAK) begin
        in_naks[open_endpoint]++;
      end else if (pkt.pid_type == svt_usb_packet::DATA) begin
        in_data[open_endpoint]++;
      end
    end
    open = 1'b0;
  endfunction

  function int unsigned naks(int unsigned endpoint);
    return in_naks.exists(endpoint) ? in_naks[endpoint] : 0;
  endfunction

  function int unsigned data(int unsigned endpoint);
    return in_data.exists(endpoint) ? in_data[endpoint] : 0;
  endfunction

  function int unsigned responses(int unsigned endpoint);
    return in_responses.exists(endpoint) ? in_responses[endpoint] : 0;
  endfunction
endclass

// Hub SetFeature(TEST_MODE) (USB 2.0 9.4.9, Table 9-7, 7.1.20 and the December
// 2000 / May 2002 errata on Test_SE0_NAK). High speed only (7.1.20: "These
// requests are not supported for non-high-speed devices"). Needs the
// usb_hub_image_test_mode image, which adds a SetFeature(TEST_MODE) match.
//   - Reserved test selectors (00h, 06h, 3Fh, 40h, C0h, FFh) are invalid: "The
//     device will respond with a request error if the request contains an
//     invalid test selector." 05h (Test_Force_Enable, downstream ports only) is
//     not sent: if accepted it would end the test.
//   - The lower byte of wIndex must be zero (wIndex = 0301h is not TEST_MODE).
//   - SetFeature(TEST_MODE, Test_SE0_NAK) through the SVT device-framework
//     SetFeature sequence: the request must complete (status stage) and the
//     transition is "complete no later than 3 ms after the completion of the
//     status stage". Then an IN token to the hub must get NAK.
// A status stage that does not complete within 3 ms is a deviation: the SVT
// abort service retires the control transfer, and the IN NAKs seen on EP0 are
// reported. Deviations are fatal at the end with strict = 1.
class usb_hub_test_mode_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_test_mode_host_seq)

  localparam bit [7:0] TEST_SE0_NAK = 8'h03;
  localparam time ENTRY_LIMIT = 3ms;
  localparam time PROBE_LIMIT = 100us;

  bit strict;
  string deviations[$];

  function new(string name = "usb_hub_test_mode_host_seq");
    super.new(name);
  endfunction

  function void deviation(string text);
    deviations.push_back(text);
    `uvm_info("USB_HUB_TEST_MODE", {"DEVIATION ", text}, UVM_LOW)
  endfunction

  task expect_stall(bit [15:0] value, bit [15:0] index, string label, string rule);
    bit stalled;
    string outcome;

    `uvm_info("USB_HUB_TEST_MODE", $sformatf("%s: expect STALL (%s)", label, rule), UVM_LOW)
    run_request(8'h00, 3, value, index, 0, label, stalled, outcome);
    if (!stalled) begin
      deviation($sformatf("%s: %s requires a STALL; observed %s", label, rule, outcome));
    end
  endtask

  task abort_in(int unsigned endpoint, string label);
    svt_usb_protocol_service_abort_current_transfer_sequence abort_sequence;

    abort_sequence = svt_usb_protocol_service_abort_current_transfer_sequence::type_id::create({label, "_abort"});
    abort_sequence.dev_add = topology.device_address;
    abort_sequence.ep_number = endpoint;
    abort_sequence.dir_seq = svt_usb_types::IN;
    abort_sequence.force_immd_abrt = 1'b0;
    abort_sequence.start(p_sequencer.prot_service_sequencer);
  endtask

  // Interrupt IN on the hub status-change endpoint; returns after the first NAK.
  task probe_ep1_nak(usb_hub_test_mode_recorder recorder);
    svt_usb_transfer transfer;
    uvm_sequence_item response;
    int unsigned naks_before;
    bit got_nak;

    naks_before = recorder.naks(1);
    transfer = svt_usb_transfer::type_id::create("TEST_SE0_NAK_EP1_IN");
    fork
      begin
        start_item(transfer, -1, p_sequencer.xfer_sequencer);
        transfer.cfg = usb_cfg;
        transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
        if (!transfer.randomize() with {
              xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
              device_address == topology.device_address;
              endpoint_number == 1;
              payload_intended_byte_count == 1;
              aligned_transfer_ends_with_zero_length == 0;
              start_uframe_bus_interval == -1;
              end_uframe_bus_interval == -1;
            }) begin
          `uvm_fatal("USB_HUB_TEST_MODE", "Unable to randomize the EP1 IN probe")
        end
        finish_item(transfer);
        get_response(response, transfer.get_transaction_id());
      end
      begin
        fork
          begin
            // A wait on a function call is not sensitive to the recorder state.
            while (recorder.naks(1) <= naks_before) begin
              #100ns;
            end
            got_nak = 1'b1;
          end
          begin
            #(PROBE_LIMIT);
          end
        join_any
        disable fork;
        abort_in(1, "TEST_SE0_NAK_EP1_IN");
      end
    join
    if (!got_nak) begin
      deviation("Test_SE0_NAK: no NAK to an IN token on hub EP1 (7.1.20)");
    end else begin
      `uvm_info("USB_HUB_TEST_MODE", "Test_SE0_NAK: hub EP1 IN token answered with NAK", UVM_LOW)
    end
  endtask

  virtual task body();
    svt_usb_device_framework_set_feature_transfer_sequence set_feature;
    usb_hub_test_mode_recorder recorder;
    bit [7:0] reserved[$];
    bit entered;
    bit timed_out;
    int unsigned status_naks;
    int unsigned data_before;

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    if (topology.speed != USB_SPEED_HIGH) begin
      `uvm_fatal("USB_HUB_TEST_MODE", "TEST_MODE is defined for high-speed operation only (USB 2.0 7.1.20)")
    end

    reserved = '{8'h00, 8'h06, 8'h3f, 8'h40, 8'hc0, 8'hff};
    foreach (reserved[i]) begin
      expect_stall(16'd2, {reserved[i], 8'h00}, $sformatf("SET_TEST_MODE_SELECTOR_%02h", reserved[i]), "9.4.9 invalid test selector");
      get_hub_status($sformatf("GET_HUB_STATUS_AFTER_SELECTOR_%02h", reserved[i]));
    end
    expect_stall(16'd2, {TEST_SE0_NAK, 8'h01}, "SET_TEST_MODE_WINDEX_LOW_NONZERO", "9.4.9 lower byte of wIndex must be zero");
    get_hub_status("GET_HUB_STATUS_BEFORE_TEST_MODE");
    prepare_test_mode_change();

    if (host_agent.link_mon == null) begin
      `uvm_fatal("USB_HUB_TEST_MODE", "Missing SVT host link monitor")
    end
    recorder = usb_hub_test_mode_recorder::type_id::create("test_mode_recorder");
    recorder.device_address = topology.device_address;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);

    // Valid entry through the SVT device-framework SetFeature sequence.
    set_feature = svt_usb_device_framework_set_feature_transfer_sequence::type_id::create("set_feature_test_mode");
    if (!set_feature.randomize() with {
          device_address == local::topology.device_address;
          setup_data_bmrequesttype_recipient == svt_usb_types::setup_data_bmrequesttype_recipient_enum'(0);
          setup_data_w_value == 16'd2;
          setup_data_w_index == {local::TEST_SE0_NAK, 8'h00};
        }) begin
      `uvm_fatal("USB_HUB_TEST_MODE", "Unable to randomize the SVT SetFeature(TEST_MODE, Test_SE0_NAK) sequence")
    end
    `uvm_info("USB_HUB_TEST_MODE", "Starting SVT SetFeature(TEST_MODE, Test_SE0_NAK) to the hub", UVM_LOW)
    entered = 1'b0;
    timed_out = 1'b0;
    data_before = recorder.data(0);
    fork
      begin
        fork
          begin
            set_feature.start(p_sequencer.xfer_sequencer);
            entered = 1'b1;
          end
          begin
            #(ENTRY_LIMIT);
          end
        join_any
        if (!entered) begin
          timed_out = 1'b1;
          status_naks = recorder.naks(0);
          deviation($sformatf("SetFeature(TEST_MODE, Test_SE0_NAK): control transfer not complete after %0t; EP0 IN tokens answered NAK %0d of %0d times (status stage never completed, 9.4.9)",
            ENTRY_LIMIT, status_naks, recorder.responses(0)));
          abort_in(0, "SET_TEST_MODE_STATUS");
          fork
            wait (entered);
            begin
              #(ENTRY_LIMIT);
              `uvm_fatal("USB_HUB_TEST_MODE", "SVT SetFeature sequence did not return after the abort")
            end
          join_any
          disable fork;
        end
      end
    join
    `uvm_info("USB_HUB_TEST_MODE", $sformatf("SVT SetFeature(TEST_MODE) returned: EP0 IN answered DATA %0d, NAK %0d times", recorder.data(0) - data_before, recorder.naks(0)), UVM_LOW)
    // The status stage of a no-data control write is an IN answered with a zero-length DATA1 (8.5.3).
    if (!timed_out && recorder.data(0) == data_before) begin
      deviation($sformatf("SetFeature(TEST_MODE, Test_SE0_NAK): status stage never completed; EP0 IN tokens answered NAK %0d times (9.4.9: test mode follows the status stage)",
        recorder.naks(0)));
    end
    // Do not consume the ready bitmap before the permitted mode-entry interval.
    if (!timed_out && recorder.data(0) > data_before) #(ENTRY_LIMIT);
    probe_ep1_nak(recorder);
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);

    foreach (recorder.events[i]) begin
      if (i < 40) begin
        `uvm_info("USB_HUB_TEST_MODE", $sformatf("wire %0d: %s", i, recorder.events[i]), UVM_LOW)
      end
    end
    foreach (deviations[i]) begin
      `uvm_info("USB_HUB_TEST_MODE", $sformatf("Deviation %0d: %s", i, deviations[i]), UVM_LOW)
    end
    if (strict && deviations.size() != 0) begin
      `uvm_fatal("USB_HUB_TEST_MODE", $sformatf("%0d test mode deviations (see DEVIATION messages)", deviations.size()))
    end
    completed = validated_transfer_count > 0;
    `uvm_info("USB_HUB_TEST_MODE", $sformatf("Hub test mode checks complete: transfers=%0d stalls=%0d deviations=%0d",
      validated_transfer_count, stall_checks, deviations.size()), UVM_LOW)
  endtask
endclass
