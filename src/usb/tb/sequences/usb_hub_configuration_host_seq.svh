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

// Records the DATA PID of each device packet answering an IN to one endpoint.
class usb_in_data_pid_recorder extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_in_data_pid_recorder)
  bit [6:0] device_address;
  int unsigned endpoint;
  string pids[$];
  protected bit last_in;

  function new(string name = "usb_in_data_pid_recorder");
    super.new(name);
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    if (drop || packet == null || packet.pid_type != svt_usb_packet::TOKEN) return;
    last_in = packet.get_pid_name_val() == svt_usb_packet::IN && packet.device_address === device_address &&
              packet.ept_num === endpoint;
  endfunction

  virtual function void post_usb_20_packet_in_port_get(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet, ref bit drop);
    svt_usb_packet::pid_name_enum pid;
    if (packet == null || !last_in) return;
    pid = packet.get_pid_name_val();
    if (packet.pid_type == svt_usb_packet::DATA || packet.pid_type == svt_usb_packet::HANDSHAKE) pids.push_back(pid.name());
  endfunction
endclass

// Hub SetConfiguration / GetConfiguration after INIT (hub configuration value 1):
// - USB 2.0 9.4.7 Address/Configured state: zero -> Address state; the descriptor's value
//   -> Configured state; any other value -> Request Error (STALL), state unchanged.
// - USB 2.0 9.4.2: GetConfiguration returns zero in the Address state, else the value.
// - USB 2.0 9.1.1.5: "Configuring a device ... causes all of the status and configuration
//   values associated with endpoints in the affected interfaces to be set to their default
//   values. This includes setting the data toggle of any endpoint using data toggles to the
//   value DATA0." Checked on the hub status-change endpoint EP1 IN: Halt cleared and next
//   DATA packet is DATA0. Also 9.4.5: ClearFeature(ENDPOINT_HALT) resets the toggle to DATA0.
// Each EP1 poll needs a pending change: port 2 is powered and reset to set C_PORT_RESET.
class usb_hub_configuration_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_configuration_host_seq)

  typedef enum {CASE_INVALID_CONFIGURED, CASE_INVALID_ADDRESS, CASE_TO_ADDRESS, CASE_TO_CONFIGURED,
                CASE_RECONFIGURE_SAME, CASE_HALT_CLEARED_BY_CONFIG, CASE_TOGGLE_BY_CONFIG,
                CASE_TOGGLE_BY_CLEAR_HALT} case_e;
  localparam int unsigned RESULTS_STALL_BIT = 4;
  localparam byte unsigned HUB_EP1_IN = 8'h81;

  usb_in_data_pid_recorder pid_recorder;
  byte unsigned configuration;
  int unsigned failures;
  case_e sampled_case;

  covergroup configuration_cg;
    option.per_instance = 1;
    case_cp: coverpoint sampled_case;
  endgroup

  function new(string name = "usb_hub_configuration_host_seq");
    super.new(name);
    configuration_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_CONFIG";
  endfunction

  function void covered(case_e c);
    sampled_case = c;
    configuration_cg.sample();
    `uvm_info("USB_HUB_CONFIG", $sformatf("Covered %s", c.name()), UVM_LOW)
  endfunction

  // Native standard/class control request that must end in a STALL.
  task request_stall(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value, bit [15:0] index, string label);
    svt_usb_transfer request_transfer;
    svt_usb_transfer done;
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
          setup_data_bmrequesttype_dir == svt_usb_types::setup_data_bmrequesttype_dir_enum'(bmrequesttype[7]);
          setup_data_bmrequesttype_type == svt_usb_types::setup_data_bmrequesttype_type_enum'(bmrequesttype[6:5]);
          setup_data_bmrequesttype_recipient == svt_usb_types::setup_data_bmrequesttype_recipient_enum'(bmrequesttype[4:0]);
          setup_data_brequest == svt_usb_types::setup_data_brequest_enum'(request);
          setup_data_w_value == value;
          setup_data_w_index == index;
          setup_data_w_length == 0;
          payload_intended_byte_count == 0;
        }) begin
      `uvm_fatal("USB_HUB_CONFIG", $sformatf("Unable to randomize %s", label))
    end
    finish_item(request_transfer);
    get_response(response, request_transfer.get_transaction_id());
    end_transfer_watch(completed_object);
    check_transfer_correlation(label, request_transfer, completed_object);
    if (!cast_completed_transfer(completed_object, done, failure_reason)) `uvm_fatal("USB_HUB_CONFIG", failure_reason)
    if (done.status !== svt_sequence_item::ABORTED || done.results_status[RESULTS_STALL_BIT] !== 1'b1) begin
      failures++;
      `uvm_error("USB_HUB_CONFIG", $sformatf("%s: expected Request Error STALL, status=%s results=0x%0h",
        label, done.status.name(), done.results_status))
    end else begin
      `uvm_info("USB_HUB_CONFIG", $sformatf("%s: STALLed as USB 2.0 9.4.7 requires", label), UVM_LOW)
    end
  endtask

  task expect_configuration(byte unsigned value, string label);
    byte unsigned expected[$];
    expected = '{value};
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, label, expected);
  endtask

  task set_configuration(byte unsigned value, string label);
    byte unsigned empty[$];
    hub_control(0, 9, {8'b0, value}, 0, 0, topology.device_address, label, empty);
  endtask

  task expect_ep1_halt(bit halted, string label);
    byte unsigned expected[$];
    expected = '{8'(halted), 8'h00};
    hub_control(8'h82, 0, 0, HUB_EP1_IN, 2, topology.device_address, label, expected);
  endtask

  // SVT host model of EP1 IN: clear its halt and restart its data toggle, as a host does
  // after SetConfiguration or ClearFeature(ENDPOINT_HALT) (USB 2.0 9.1.1.5, 9.4.5).
  task host_endpoint_command(svt_usb_protocol_service::protocol_command_type_enum command);
    svt_usb_protocol_service service;
    time remaining;
    service = svt_usb_protocol_service::type_id::create("ep1_command");
    start_timed_item(service, p_sequencer.prot_service_sequencer, command.name(), control_transfer_timeout, remaining);
    service.service_type = svt_usb_protocol_service::CMD;
    service.protocol_command_type = command;
    service.device_address = topology.device_address;
    service.endpoint_number = 1;
    service.direction = svt_usb_types::IN;
    finish_item(service);
    if (!service.end_is_on()) service.wait_end();
  endtask

  task resync_host_ep1();
    host_endpoint_command(svt_usb_protocol_service::USB_CLEAR_EP_HALT);
    host_endpoint_command(svt_usb_protocol_service::USB_RESET_EP_SEQNUM);
  endtask

  // Power and reset port 2 so that C_PORT_RESET is pending (an EP1 bitmap bit).
  task make_change(string label);
    byte unsigned empty[$];
    realtime deadline;
    hub_control(8'h23, 3, 8, 2, 0, topology.device_address, {label, "_PORT2_POWER"}, empty);
    #(usb_cfg.tattdb * 1ps);
    hub_control(8'h23, 3, 4, 2, 0, topology.device_address, {label, "_PORT2_RESET"}, empty);
    deadline = $realtime + topology.link_timeout;
    do begin
      #(usb_cfg.tdrst * 1ps);
      get_port_status(2);
    end while (discovered_payload[2][4] !== 1'b1 && $realtime < deadline);
    if (discovered_payload[2][4] !== 1'b1) `uvm_fatal("USB_HUB_CONFIG", {label, ": C_PORT_RESET was not set"})
  endtask

  task clear_change(string label);
    byte unsigned empty[$];
    hub_control(8'h23, 1, 20, 2, 0, topology.device_address, {label, "_CLEAR_C_PORT_RESET"}, empty);
  endtask

  // One EP1 IN interrupt poll; with expect_stall the halted endpoint must STALL.
  // Returns the PID of the DATA packet that completed the poll.
  task poll_ep1(bit expect_stall, string label, output string data_pid);
    svt_usb_transfer transfer;
    int microframe;
    time remaining;
    data_pid = "";
    pid_recorder.pids.delete();
    #((topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us) * 2);
    transfer = svt_usb_transfer::type_id::create(label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, 8 * (topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us) +
      control_transfer_timeout, remaining);
    microframe = (shared_status.local_host_status.micro_frame_count + (topology.speed == USB_SPEED_FULL ? 1 : 2)) & 'h3fff;
    transfer.cfg = usb_cfg;
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
          device_address == topology.device_address;
          endpoint_number == 1;
          payload_intended_byte_count == 1;
          aligned_transfer_ends_with_zero_length == 0;
          start_uframe_bus_interval == microframe;
          end_uframe_bus_interval == -1;
          schedule_priority == 99;
        }) begin
      `uvm_fatal("USB_HUB_CONFIG", $sformatf("Unable to randomize %s", label))
    end
    run_owned_transfer(transfer, label, remaining);
    if (expect_stall) begin
      if (transfer.status !== svt_sequence_item::ABORTED || transfer.results_status[RESULTS_STALL_BIT] !== 1'b1) begin
        failures++;
        `uvm_error("USB_HUB_CONFIG", $sformatf("%s: expected STALL from the halted EP1, status=%s results=0x%0h pids=%p",
          label, transfer.status.name(), transfer.results_status, pid_recorder.pids))
      end
      return;
    end
    if (transfer.status !== svt_sequence_item::ACCEPT || transfer.completed_payload_bytes() != 1) begin
      failures++;
      `uvm_error("USB_HUB_CONFIG", $sformatf("%s: EP1 poll failed, status=%s results=0x%0h pids=%p",
        label, transfer.status.name(), transfer.results_status, pid_recorder.pids))
      return;
    end
    // The first DATA PID: a wrong toggle is ACKed and discarded, and the retry carries the other PID.
    foreach (pid_recorder.pids[i]) begin
      if (pid_recorder.pids[i] inside {"DATA0", "DATA1"}) begin
        data_pid = pid_recorder.pids[i];
        break;
      end
    end
    `uvm_info("USB_HUB_CONFIG", $sformatf("%s: bitmap=0x%02h pids=%p", label, transfer.payload.data[0], pid_recorder.pids), UVM_LOW)
  endtask

  task expect_pid(string actual, string expected, string label);
    if (actual != expected) begin
      failures++;
      `uvm_error("USB_HUB_CONFIG", $sformatf("%s: EP1 sent %s, expected %s", label, actual, expected))
    end
  endtask

  virtual task body();
    byte unsigned empty[$];
    string pid;
    string first_pid;
    completed = 0;
    failures = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || !topology.active_devices[1]) begin
      `uvm_fatal("USB_HUB_CONFIG", "Hub configuration scenario requires the hub and DEV1 on port 2")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    // SVT CMD services route responses that are not consumed; keep them from filling the
    // bounded UVM response queue and dropping later transfer responses (as usb_ep_sweep_host_seq).
    set_response_queue_depth(-1);
    pid_recorder = usb_in_data_pid_recorder::type_id::create("ep1_pid_recorder");
    pid_recorder.device_address = topology.device_address;
    pid_recorder.endpoint = 1;
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(host_agent.prot, pid_recorder);
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "INIT_CONFIGURATION", empty, 1);
    configuration = discovered_payload[0];
    if (configuration != 1) `uvm_fatal("USB_HUB_CONFIG", "Hub configuration value after INIT must be 1")

    // 9.4.7 Configured state: a value that matches no configuration is a Request Error.
    request_stall(8'h00, 9, 16'h0002, 0, "SET_CONFIGURATION_2_CONFIGURED");
    request_stall(8'h00, 9, 16'h00ff, 0, "SET_CONFIGURATION_FF_CONFIGURED");
    expect_configuration(configuration, "STILL_CONFIGURED");
    covered(CASE_INVALID_CONFIGURED);

    // Configured -> Address, invalid value in the Address state, Address -> Configured.
    set_configuration(0, "SET_CONFIGURATION_0");
    expect_configuration(0, "ADDRESS_STATE");
    covered(CASE_TO_ADDRESS);
    request_stall(8'h00, 9, 16'h0002, 0, "SET_CONFIGURATION_2_ADDRESS");
    expect_configuration(0, "STILL_ADDRESS_STATE");
    covered(CASE_INVALID_ADDRESS);
    set_configuration(configuration, "SET_CONFIGURATION_1");
    expect_configuration(configuration, "CONFIGURED_AGAIN");
    covered(CASE_TO_CONFIGURED);
    resync_host_ep1();

    // 9.1.1.5: SetConfiguration in the Configured state resets the EP1 Halt feature.
    hub_control(8'h02, 3, 0, HUB_EP1_IN, 0, topology.device_address, "SET_EP1_HALT", empty);
    expect_ep1_halt(1, "EP1_HALTED");
    poll_ep1(1, "EP1_POLL_HALTED", pid);
    set_configuration(configuration, "RECONFIGURE_SAME");
    expect_configuration(configuration, "RECONFIGURED_SAME");
    covered(CASE_RECONFIGURE_SAME);
    expect_ep1_halt(0, "EP1_HALT_CLEARED_BY_CONFIGURATION");
    covered(CASE_HALT_CLEARED_BY_CONFIG);
    resync_host_ep1();

    // 9.1.1.5: the next EP1 packet after configuration is DATA0, then DATA1.
    make_change("TOGGLE_A");
    poll_ep1(0, "EP1_POLL_AFTER_CONFIG", first_pid);
    expect_pid(first_pid, "DATA0", "FIRST_AFTER_CONFIG");
    clear_change("TOGGLE_A");
    make_change("TOGGLE_B");
    poll_ep1(0, "EP1_POLL_SECOND", pid);
    expect_pid(pid, "DATA1", "SECOND_AFTER_CONFIG");
    clear_change("TOGGLE_B");
    // Advance once more so that, without a toggle reset, the next packet would be DATA1.
    make_change("TOGGLE_C");
    poll_ep1(0, "EP1_POLL_THIRD", pid);
    expect_pid(pid, "DATA0", "THIRD_AFTER_CONFIG");
    clear_change("TOGGLE_C");
    set_configuration(configuration, "RECONFIGURE_FOR_TOGGLE");
    resync_host_ep1();
    make_change("TOGGLE_D");
    poll_ep1(0, "EP1_POLL_AFTER_RECONFIG", pid);
    expect_pid(pid, "DATA0", "FIRST_AFTER_RECONFIG");
    clear_change("TOGGLE_D");
    covered(CASE_TOGGLE_BY_CONFIG);

    // 9.4.5: ClearFeature(ENDPOINT_HALT) also resets the toggle (EP1 next toggle is DATA1 here).
    // Resync the SVT endpoint before the request, as the SVT halt/clear-feature example does.
    resync_host_ep1();
    hub_control(8'h02, 1, 0, HUB_EP1_IN, 0, topology.device_address, "CLEAR_EP1_HALT", empty);
    make_change("TOGGLE_E");
    poll_ep1(0, "EP1_POLL_AFTER_CLEAR_HALT", pid);
    expect_pid(pid, "DATA0", "FIRST_AFTER_CLEAR_HALT");
    clear_change("TOGGLE_E");
    covered(CASE_TOGGLE_BY_CLEAR_HALT);

    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(host_agent.prot, pid_recorder);
    `uvm_info("USB_HUB_CONFIG", $sformatf("Configuration scenario complete: failures=%0d coverage=%0.1f%%",
      failures, configuration_cg.get_inst_coverage()), UVM_LOW)
    completed = 1;
  endtask
endclass
