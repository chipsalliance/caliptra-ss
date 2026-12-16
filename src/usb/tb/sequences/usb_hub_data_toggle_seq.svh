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

// USB 2.0 9.4.5 / 9.1.1.5 / 5.7.5 data toggle of the hub interrupt endpoint (EP81h):
// - Successive polls alternate DATA0/DATA1.
// - "regardless of whether an endpoint has the Halt feature set, a
//   ClearFeature(ENDPOINT_HALT) request always results in the data toggle
//   being reinitialized to DATA0" (9.4.5): checked with and without halt.
// - SetConfiguration() reinitializes the endpoint toggle to DATA0 (9.1.1.5).
// The DUT data PID is read from the SVT host receive notification
// (NOTIFY_20_HOST_RX_PACKET). A pending C_PORT_RESET keeps EP81h returning data.
// The SVT clear_feature/set_configuration sequences do not restart the host
// toggle for a non-halted endpoint, so the TB does it with reset_ep_seqnum.
class usb_hub_data_toggle_host_seq extends usb_hub_status_change_poll_host_seq;
  `uvm_object_utils(usb_hub_data_toggle_host_seq)

  localparam bit [15:0] ENDPOINT_HALT = 16'd0;
  localparam bit [15:0] EP81 = 16'h0081;
  // svt_usb_transfer results_status bit 4: transfer ended by a STALL handshake.
  localparam int unsigned RESULTS_STALL_BIT = 4;

  string last_data_pid;

  function new(string name = "usb_hub_data_toggle_host_seq");
    super.new(name);
  endfunction

  // One EP81h poll; returns the DUT packet PIDs in order (DATA0, DATA1, NAK, STALL).
  // A data poll must complete as an accepted one-byte transfer; expect_stall polls
  // must end with a STALL handshake. Only an accepted poll updates last_data_pid.
  task poll_pids(string label, output string pids[$], input bit expect_stall = 1'b0);
    svt_usb_transfer transfer;
    process observer;
    time remaining;
    string seen[$];
    bit accepted;
    bit stalled;

    #(2 * frame_period());
    transfer = svt_usb_transfer::type_id::create(label);
    fork
      begin
        uvm_object rx_object;
        svt_usb_packet rx_packet;
        observer = process::self();
        forever begin
          host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(rx_object);
          if ($cast(rx_packet, rx_object)) begin
            seen.push_back(rx_packet.get_pid_name_val().name());
          end
        end
      end
    join_none
    wait (observer != null);
    start_poll(transfer, label, remaining);
    run_owned_transfer(transfer, label, remaining);
    observer.kill();
    pids = seen;
    `uvm_info("USB_HUB_DATA_TOGGLE", $sformatf("%s: DUT PIDs %p, transfer status %s", label, seen, transfer.status.name()), UVM_LOW)
    accepted = transfer.status === svt_sequence_item::ACCEPT && transfer.completed_payload_bytes() === 1 && transfer.payload != null;
    stalled = transfer.status === svt_sequence_item::ABORTED && transfer.results_status[RESULTS_STALL_BIT] === 1'b1;
    checks++;
    if (expect_stall ? !stalled : !accepted) begin
      failures++;
      `uvm_error("USB_HUB_DATA_TOGGLE", $sformatf("%s: expected %s, status=%s results=0x%0h bytes=%0d", label,
        expect_stall ? "STALL" : "accepted one-byte transfer", transfer.status.name(), transfer.results_status, transfer.completed_payload_bytes()))
      return;
    end
    foreach (seen[i]) begin
      if (accepted && seen[i] inside {"DATA0", "DATA1"}) begin
        last_data_pid = seen[i];
      end
    end
  endtask

  // Poll until the last DUT data PID is DATA0, so the next one would be DATA1.
  task prime_data1(string label);
    string pids[$];
    for (int unsigned i = 0; i < 3 && last_data_pid != "DATA0"; i++) begin
      poll_pids({label, " prime"}, pids);
    end
    if (last_data_pid != "DATA0") begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", $sformatf("%s: cannot reach DATA1-next state (last %s)", label, last_data_pid))
    end
  endtask

  task expect_first(string label, string expected);
    string pids[$];
    poll_pids(label, pids, expected == "STALL");
    checks++;
    if (pids.size() == 0 || pids[0] != expected) begin
      failures++;
      `uvm_error("USB_HUB_DATA_TOGGLE", $sformatf("%s: first DUT PID %s, expected %s", label, pids.size() ? pids[0] : "none", expected))
    end else begin
      `uvm_info("USB_HUB_DATA_TOGGLE", $sformatf("%s: first DUT PID %s as expected", label, pids[0]), UVM_LOW)
    end
  endtask

  task endpoint_feature(bit set, string label);
    bit accepted;
    if (set) begin
      svt_usb_device_framework_set_feature_transfer_sequence request;
      request = svt_usb_device_framework_set_feature_transfer_sequence::type_id::create("set_endpoint_halt");
      if (!request.randomize() with {
            device_address == topology.device_address;
            setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_ENDPOINT;
            setup_data_w_value == ENDPOINT_HALT;
            setup_data_w_index == EP81;
          }) begin
        `uvm_fatal("USB_HUB_DATA_TOGGLE", "Cannot randomize VIP SetFeature")
      end
      request.start(p_sequencer.xfer_sequencer, this);
      if (!svt_config_int_db#(bit)::get(null, "", "set_feature_xfer_status", accepted) || !accepted) begin
        `uvm_fatal("USB_HUB_DATA_TOGGLE", {label, " not accepted"})
      end
    end else begin
      svt_usb_device_framework_clear_feature_transfer_sequence request;
      request = svt_usb_device_framework_clear_feature_transfer_sequence::type_id::create("clear_endpoint_halt");
      if (!request.randomize() with {
            device_address == topology.device_address;
            setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_ENDPOINT;
            setup_data_w_value == ENDPOINT_HALT;
            setup_data_w_index == EP81;
          }) begin
        `uvm_fatal("USB_HUB_DATA_TOGGLE", "Cannot randomize VIP ClearFeature")
      end
      request.start(p_sequencer.xfer_sequencer, this);
      if (!svt_config_int_db#(bit)::get(null, "", "clear_feature_xfer_status", accepted) || !accepted) begin
        `uvm_fatal("USB_HUB_DATA_TOGGLE", {label, " not accepted"})
      end
    end
  endtask

  // Host side of 9.4.5/9.1.1.5: the SVT host restarts its EP81h toggle at DATA0
  // (USB_RESET_EP_SEQNUM: "for 2.0 resets the data toggle check").
  task reset_host_toggle();
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_toggle;
    reset_toggle = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("reset_ep81_toggle");
    reset_toggle.dev_add = topology.device_address;
    reset_toggle.ep_number = 1;
    reset_toggle.dir_seq = svt_usb_types::IN;
    reset_toggle.start(p_sequencer.prot_service_sequencer);
  endtask

  task set_configuration_one();
    svt_usb_device_framework_set_configuration_transfer_sequence request;
    bit accepted;
    request = svt_usb_device_framework_set_configuration_transfer_sequence::type_id::create("set_configuration");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == 16'd1;
        }) begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", "Cannot randomize VIP SetConfiguration")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "set_configuration_xfer_status", accepted) || !accepted) begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", "SetConfiguration(1) not accepted")
    end
  endtask

  virtual task body();
    string pids[$];
    string first;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    last_data_pid = "";
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0] || !topology.active_devices[1]) begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", "Data toggle checks require the hub topology with DEV0 and DEV1 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    set_port_feature(PORT_RESET, 2);
    poll_pids("Poll 1", pids);
    first = pids.size() ? pids[0] : "none";
    expect_first("Poll 2 (toggle alternates)", first == "DATA0" ? "DATA1" : "DATA0");

    prime_data1("ClearFeature(ENDPOINT_HALT) not halted");
    endpoint_feature(1'b0, "ClearFeature(ENDPOINT_HALT, 81h)");
    reset_host_toggle();
    expect_first("After ClearFeature(ENDPOINT_HALT) not halted", "DATA0");

    prime_data1("ClearFeature(ENDPOINT_HALT) halted");
    endpoint_feature(1'b1, "SetFeature(ENDPOINT_HALT, 81h)");
    expect_first("While halted", "STALL");
    endpoint_feature(1'b0, "ClearFeature(ENDPOINT_HALT, 81h)");
    reset_host_toggle();
    expect_first("After ClearFeature(ENDPOINT_HALT) halted", "DATA0");

    prime_data1("SetConfiguration(1)");
    set_configuration_one();
    reset_host_toggle();
    expect_first("After SetConfiguration(1)", "DATA0");

    clear_port_feature(C_PORT_RESET, 2);
    `uvm_info("USB_HUB_DATA_TOGGLE", $sformatf("%0d data toggle checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the EP81h data toggle checks.
class usb_hub_data_toggle_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_data_toggle_seq)

  bit completed;

  function new(string name = "usb_hub_data_toggle_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_data_toggle_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_DATA_TOGGLE", "Hub initialization incomplete")
    end
    host = usb_hub_data_toggle_host_seq::type_id::create("hub_data_toggle");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
