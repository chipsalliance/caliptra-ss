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

// Exercise all address patterns through native EP0 controls and explicit reset domains.
class usb_address_randomization_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_address_randomization_host_seq)
  usb_address_env_cfg address_cfg;
  usb_address_probe_policy probe;
  usb_address_setter_fifo setter_fifo;
  protected int saved_link_action;
  protected bit link_action_active;

  // Construct the host-only stimulus; passive infrastructure owns persistent checks.
  function new(string name = "usb_address_randomization_host_seq");
    super.new(name);
    address_recovery_time = SET_ADDRESS_RECOVERY;
  endfunction

  // Pace after both actor and passive-monitor status completion, avoiding
  // assumptions about their relative callback/reporting latency.
  virtual task run_control_transfer(
    svt_usb_types::setup_data_bmrequesttype_dir_enum direction,
    svt_usb_types::setup_data_brequest_enum request,
    bit [15:0] value,
    bit [15:0] index,
    bit [15:0] length,
    bit [6:0] device_address,
    int unsigned step_number,
    string label,
    byte unsigned expected_payload[$],
    bit discover_descriptor = 1'b0,
    svt_usb_types::setup_data_bmrequesttype_recipient_enum recipient = svt_usb_types::BMREQ_DEVICE,
    svt_usb_types::setup_data_bmrequesttype_type_enum request_type = svt_usb_types::STANDARD
  );
    usb_ocp_event observed;
    bit received;
    super.run_control_transfer(direction, request, value, index, length, device_address, step_number,
      label, expected_payload, discover_descriptor, recipient, request_type);
    if (request != svt_usb_types::SET_ADDRESS) return;
    `uvm_info("USB_ADDRESS_HOST", {"Waiting for passive SetAddress status completion before recovery: ", label}, UVM_LOW)
    fork begin
      fork
        begin
          setter_fifo.get(observed);
          received = 1;
        end
        begin #(control_transfer_timeout); end
      join_any
      disable fork;
    end join
    if (!received || observed == null || observed.address !== device_address ||
        observed.device_slot != device_anchor_index || observed.setup[2] !== value[7:0] || observed.setup[3] !== value[15:8]) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Missing/mismatched passive SetAddress timing evidence")
    end
    `uvm_info("USB_ADDRESS_HOST", {"Passive SetAddress status completion received; full recovery allowance follows: ", label}, UVM_LOW)
  endtask

  // Keep inherited transfer-watch checkpoints specific to this host scenario.
  virtual function string report_id();
    return "USB_ADDRESS_HOST";
  endfunction

  // An old-address probe must not be deferred until a new SETUP has committed
  // the temporary address; doing so could hide an address-transition defect.
  virtual task after_hub_address_recovery();
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Hub full SetAddress recovery elapsed: allowance=%0t; old-address probe precedes new SETUP",
      address_recovery_time), UVM_LOW)
    probe_old_address(0, 0);
  endtask

  // Cancellation must not leave a shared service warning action or probe policy active.
  virtual function void do_kill();
    if (link_action_active) begin
      p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_link_action);
      link_action_active = 0;
    end
    if (probe != null) probe.active = 0;
    super.do_kill();
  endfunction

  // Send one standard control using the selected persistent native device slot.
  task standard_control(int unsigned slot, bit [6:0] address, byte unsigned request,
                        bit [15:0] value, bit [15:0] length, string label,
                        byte unsigned expected[$], bit discovery = 0);
    device_anchor_index = slot;
    run_control_transfer(length == 0 ? svt_usb_types::HOST_TO_DEVICE : svt_usb_types::DEVICE_TO_HOST,
      svt_usb_types::setup_data_brequest_enum'(request), value, 0, length, address,
      validated_transfer_count + 1, label, expected, discovery);
  endtask

  // Probe deliberately unowned addresses without weakening any other native diagnostics.
  task probe_old_address(int unsigned slot, bit [6:0] old_address);
    bit [6:0] saved_address;
    svt_usb_transfer request;
    uvm_sequence_item response;
    uvm_object native_end;
    string label;
    resolve_host_context(1);
    saved_address = usb_cfg.remote_device_cfg[slot].device_address;
    set_slot_address(slot, old_address);
    label = $sformatf("OLD_ADDRESS_SILENCE_SLOT%0d_%02h", slot, old_address);
    probe.address = old_address;
    probe.slot = slot;
    probe.sent_setup_tokens = 0;
    probe.received_packets = 0;
    probe.recovery_valid = 1;
    probe.observed_done.reset();
    probe.active = 1;
    request = svt_usb_transfer::type_id::create(label);
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Starting bounded old-address probe: slot=%0d address=%02h; passive checker expects no DUT packet",
      slot, old_address), UVM_LOW)
    begin_transfer_watch(label, control_transfer_timeout);
    start_item(request, -1, p_sequencer.xfer_sequencer);
    request.cfg = usb_cfg;
    request.fix_anchors(slot, control_endpoint.anchor_index, 0);
    if (!request.randomize() with {
      xfer_type == svt_usb_transfer::CONTROL_TRANSFER;
      device_address == local::old_address;
      setup_data_bmrequesttype_dir == svt_usb_types::DEVICE_TO_HOST;
      setup_data_bmrequesttype_type == svt_usb_types::STANDARD;
      setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_DEVICE;
      setup_data_brequest == svt_usb_types::GET_DESCRIPTOR;
      setup_data_w_value == 16'h0100;
      setup_data_w_index == 0;
      setup_data_w_length == 18;
      payload_start_ix == 0;
      payload_intended_byte_count == 18;
    }) `uvm_fatal("USB_ADDRESS_HOST", "Cannot randomize the bounded old-address probe")
    finish_item(request);
    get_response(response, request.get_transaction_id());
    if (response == null || response.get_sequence_id() != request.get_sequence_id()) `uvm_fatal("USB_ADDRESS_HOST", "Probe response routing mismatch")
    // The existing transfer watchdog also bounds passive monitor delivery.
    probe.observed_done.wait_on();
    end_transfer_watch(native_end);
    check_transfer_correlation(label, request, native_end);
    probe.active = 0;
    set_slot_address(slot, saved_address);
    resolve_host_context(1);
    `uvm_info("USB_ADDRESS_HOST", {"Old-address probe retired; native topology restored: ", label}, UVM_LOW)
  endtask

  // Verify each already-addressed entity still returns its independent discovered identity/state.
  task verify_peers(int unsigned last_slot, int excluded_slot = -1);
    byte unsigned empty[$];
    byte unsigned expected[$];
    bit [6:0] address;
    for (int unsigned slot = 0; slot <= last_slot; slot++) begin
      if (int'(slot) == excluded_slot) continue;
      address = slot == 0 ? topology.device_address : topology.init_device_address(slot - 1);
      standard_control(slot, address, 6, 16'h0100, 18, $sformatf("IDENTITY_SLOT%0d", slot), empty, 1);
      void'(validate_standard_descriptor(discovered_payload, svt_usb_types::DESC_TYPE_DEVICE));
      expected = '{slot == 0 ? selected_configuration : 8'h00};
      standard_control(slot, address, 8, 0, 1, $sformatf("STATE_SLOT%0d", slot), expected);
    end
    device_anchor_index = 0;
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Addressed peer identity/state transfers retired through slot=%0d excluded=%0d",
      last_slot, excluded_slot), UVM_LOW)
  endtask

  // Recover through an actual native upstream USB reset, not a CSR address write.
  task reset_upstream();
    svt_usb_link_service_usb20_reset_sequence reset_sequence;
    uvm_event done;
    process observer_process;
    bit reset_completed;
    resolve_host_context(1);
    done = new("upstream_reset_done");
    reset_sequence = svt_usb_link_service_usb20_reset_sequence::type_id::create("address_upstream_reset");
    saved_link_action = p_sequencer.link_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    link_action_active = 1;
    // SVT's slash-less dropping-response regex is a UVM1800.2 glob; scope only
    // the known asynchronous service warning and restore its exact action.
    p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    `uvm_info("USB_ADDRESS_HOST", "Starting native upstream reset; waiting for actual reset completion", UVM_LOW)
    fork begin
      fork
        begin
          fork
            begin
              observer_process = process::self();
              host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
              done.trigger();
            end
          join_none
          wait (observer_process != null);
          reset_sequence.start(p_sequencer.link_service_sequencer);
          done.wait_on();
          reset_completed = 1;
        end
        begin #(topology.link_timeout); end
      join_any
      disable fork;
    end join
    p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_link_action);
    link_action_active = 0;
    if (!reset_completed) `uvm_fatal("USB_ADDRESS_HOST", "Native upstream reset timed out")
    if (address_cfg.terminal_upstream_reset) address_cfg.terminal_upstream_done.trigger();
    set_slot_address(0, 0);
    for (int unsigned i = 0; i < 2; i++) set_slot_address(i + 1, topology.init_parked_address(i));
    resolve_host_context(1);
    #(usb_cfg.trstrcy * 1ps);
    wait_for_link_enabled(topology.link_timeout);
    `uvm_info("USB_ADDRESS_HOST", "Actual upstream reset and recovery complete; only hub slot owns address zero", UVM_LOW)
  endtask

  // Disable forwarding before another domain becomes the default-address target.
  task disable_port(int unsigned index);
    byte unsigned empty[$];
    device_anchor_index = 0;
    hub_control(8'h23, 1, 1, 16'(index + 1), 0, topology.device_address, "DISABLE_DEFAULT_PORT", empty);
    get_port_status(index + 1);
    if (discovered_payload[0][1] !== 0) `uvm_fatal("USB_ADDRESS_HOST", "Port disable did not isolate the default-address target")
    set_slot_address(index + 1, topology.init_parked_address(index));
  endtask

  // Assign one child in Default/Address state; leave generic endpoint traffic unconfigured.
  task address_child(int unsigned index);
    byte unsigned empty[$];
    byte unsigned default_identity[$];
    byte unsigned unconfigured[$] = '{8'h00};
    bit [6:0] address;
    device_anchor_index = 0;
    port_index = index;
    reset_port();
    address = topology.init_device_address(index);
    standard_control(index + 1, 0, 6, 16'h0100, 18, "CHILD_DEFAULT_IDENTITY", empty, 1);
    default_identity = discovered_payload;
    void'(validate_standard_descriptor(default_identity, svt_usb_types::DESC_TYPE_DEVICE));
    standard_control(index + 1, 0, 5, 16'(address), 0, "CHILD_SET_ADDRESS", empty);
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Waiting full USB2 SetAddress recovery: child=%0d address=%02h allowance=%0t",
      index, address, address_recovery_time), UVM_LOW)
    #(address_recovery_time);
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Child SetAddress recovery elapsed: child=%0d address=%02h; probing old zero before new SETUP",
      index, address), UVM_LOW)
    set_slot_address(index + 1, address);
    probe_old_address(index + 1, 0);
    standard_control(index + 1, address, 6, 16'h0100, 18, "CHILD_ADDRESSED_IDENTITY", default_identity);
    standard_control(index + 1, address, 8, 0, 1, "CHILD_ADDRESS_STATE", unconfigured);
    probe_old_address(index + 1, 0);
    verify_peers(index + 1);
  endtask

  // End with explicit reset/default EP0 proof for both children, then the upstream hub.
  task terminal_reset();
    byte unsigned empty[$];
    bit [6:0] old_address;
    address_cfg.final_reset = 1;
    `uvm_info("USB_ADDRESS_HOST", "Starting terminal per-domain reset/default-address isolation and old-address silence", UVM_LOW)
    for (int unsigned index = 0; index < 2; index++) begin
      old_address = topology.init_device_address(index);
      device_anchor_index = 0;
      port_index = index;
      reset_port();
      probe_old_address(index + 1, old_address);
      standard_control(index + 1, 0, 6, 16'h0100, 18, "TERMINAL_CHILD_DEFAULT", empty, 1);
      void'(validate_standard_descriptor(discovered_payload, svt_usb_types::DESC_TYPE_DEVICE));
      verify_peers(index == 0 ? 2 : 0, index + 1);
      disable_port(index);
    end
    old_address = topology.device_address;
    address_cfg.terminal_upstream_reset = 1;
    address_cfg.terminal_upstream_done.reset();
    reset_upstream();
    probe_old_address(0, old_address);
    standard_control(0, 0, 6, 16'h0100, 18, "TERMINAL_HUB_DEFAULT", empty, 1);
    validate_hub_identity(discovered_payload);
    `uvm_info("USB_ADDRESS_HOST", "Terminal reset/default EP0 and old-address probe transactions retired for all three domains", UVM_LOW)
  endtask

  // Execute all four collision-free original epochs; no SetAddress in Configured state.
  virtual task body();
    completed = 0;
    if (!$cast(address_cfg, topology) || topology.active_devices !== 2'b11 || !topology.hub_enabled) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Complete address profile requires hub and both children")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    if (!uvm_config_db#(usb_address_probe_policy)::get(p_sequencer, "", "address_probe", probe) || probe == null) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Passive expected-silence policy is unavailable")
    end
    if (!uvm_config_db#(usb_address_setter_fifo)::get(p_sequencer, "", "address_setter_fifo", setter_fifo) || setter_fifo == null) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Passive SetAddress pacing FIFO is unavailable")
    end
    `uvm_info("USB_ADDRESS_HOST", "Starting four complete hub/DEV0/DEV1 address epochs with observed-only acceptance", UVM_LOW)
    for (int unsigned epoch = 0; epoch < 4; epoch++) begin
      if (epoch != 0) begin
        disable_port(0);
        disable_port(1);
        reset_upstream();
      end
      address_cfg.select_epoch(epoch);
      device_anchor_index = 0;
      validated_transfer_count = 0;
      enumerate_hub();
      probe_old_address(0, 0);
      for (int unsigned index = 0; index < 2; index++) address_child(index);
      verify_peers(2);
      `uvm_info("USB_ADDRESS_HOST", $sformatf("All epoch=%0d transfers retired: hub=%02h DEV0=%02h DEV1=%02h",
        epoch, topology.device_address, topology.init_device_address(0), topology.init_device_address(1)), UVM_LOW)
    end
    terminal_reset();
    completed = 1;
    `uvm_info("USB_ADDRESS_HOST", "Complete address stimulus retired; passive checker will report pattern/identity/reset/silence/drain totals", UVM_LOW)
  endtask
endclass
