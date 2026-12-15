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

// Exercise all address patterns: each epoch moves every entity with an in-place
// SET_ADDRESS from its previous address; children are re-admitted after each hub
// reconfiguration; one terminal reset ends the scenario.
class usb_address_randomization_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_address_randomization_host_seq)
  usb_address_env_cfg address_cfg;
  usb_address_setter_fifo setter_fifo;
  // DUT UTMI interface for the old-address silence window.
  virtual svt_usb_if mac_if;
  protected int saved_link_action;
  protected bit link_action_active;

  // Construct the host-only stimulus; passive infrastructure owns persistent checks.
  function new(string name = "usb_address_randomization_host_seq");
    super.new(name);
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
    super.run_control_transfer(direction, request, value, index, length, device_address, step_number,
      label, expected_payload, discover_descriptor, recipient, request_type);
    if (request != svt_usb_types::SET_ADDRESS) return;
    wait_set_address_evidence(label, device_address, device_anchor_index, value);
  endtask

  // Consume the passive monitor's SetAddress status completion for this request.
  task wait_set_address_evidence(string label, bit [6:0] device_address, int unsigned slot, bit [15:0] value);
    usb_ocp_event observed;
    bit received;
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
        observed.device_slot != slot || observed.setup[2] !== value[7:0] || observed.setup[3] !== value[15:8]) begin
      `uvm_fatal("USB_ADDRESS_HOST", {"Missing/mismatched passive SetAddress timing evidence: ", label})
    end
    `uvm_info("USB_ADDRESS_HOST", {"Passive SetAddress status completion received; recovery allowance follows: ", label}, UVM_LOW)
  endtask

  // Keep inherited transfer-watch checkpoints specific to this host scenario.
  virtual function string report_id();
    return "USB_ADDRESS_HOST";
  endfunction

  // Cancellation must not leave a shared service warning action active.
  virtual function void do_kill();
    if (link_action_active) begin
      p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_link_action);
      link_action_active = 0;
    end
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
  // A HS device sees reset SE0 as idle: it reverts to FS after T_SUSPEND_DET_HS
  // and chirps after T_TWTRSTHS (usb_pie.m.vhdl, about 300 us with sim timers).
  // The scaled VIP reset (150 us) ends first and falls back to FS. 1 ms covers
  // the chirp handshake and stays inside the VIP's scaled reset-check window.
  localparam time HS_UPSTREAM_RESET = 1ms;

  task reset_upstream();
    svt_usb_link_service_usb20_reset_sequence reset_sequence;
    uvm_event done;
    process observer_process;
    bit reset_completed;
    svt_usb_configuration next_cfg;
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_protocol_service_20_sof_on_sequence sof_on;
    real saved_tdrst;
    resolve_host_context(1);
    saved_tdrst = usb_cfg.tdrst;
    if (topology.speed == USB_SPEED_HIGH && usb_cfg.tdrst * 1ps < HS_UPSTREAM_RESET) begin
      if (!$cast(next_cfg, usb_cfg.clone())) `uvm_fatal("USB_ADDRESS_HOST", "Cannot clone host configuration for HS reset")
      next_cfg.tdrst = HS_UPSTREAM_RESET / 1ps;
      next_cfg.tdrst_longint = longint'(next_cfg.tdrst);
      host_agent.reconfigure(next_cfg);
      usb_cfg = next_cfg;
      `uvm_info("USB_ADDRESS_HOST", $sformatf("HS upstream reset duration raised to %0t for DUT reset detection", HS_UPSTREAM_RESET), UVM_LOW)
    end
    done = new("upstream_reset_done");
    // An SOF-on request while SOFs are already on resets the VIP SOF interval
    // timers and FS SOFs stop, so pause them across the reset and resume after.
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("address_sof_off");
    sof_off.start(p_sequencer.prot_service_sequencer);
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
        begin #(topology.link_timeout + usb_cfg.tdrst * 1ps); end
      join_any
      disable fork;
    end join
    p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_link_action);
    link_action_active = 0;
    if (!reset_completed) `uvm_fatal("USB_ADDRESS_HOST", "Native upstream reset timed out")
    if (address_cfg.terminal_upstream_reset) address_cfg.terminal_upstream_done.trigger();
    // reset_port() polls port status every tdrst, so restore the scaled value.
    if (usb_cfg.tdrst != saved_tdrst) begin
      if (!$cast(next_cfg, usb_cfg.clone())) `uvm_fatal("USB_ADDRESS_HOST", "Cannot clone host configuration to restore reset duration")
      next_cfg.tdrst = saved_tdrst;
      next_cfg.tdrst_longint = longint'(saved_tdrst);
      host_agent.reconfigure(next_cfg);
      usb_cfg = next_cfg;
    end
    set_slot_address(0, 0);
    for (int unsigned i = 0; i < 2; i++) set_slot_address(i + 1, topology.init_parked_address(i));
    resolve_host_context(1);
    #(usb_cfg.trstrcy * 1ps);
    wait_for_link_enabled(topology.link_timeout);
    sof_on = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("address_sof_on");
    sof_on.start(p_sequencer.prot_service_sequencer);
    wait_for_sof_restart();
    `uvm_info("USB_ADDRESS_HOST", "Actual upstream reset and recovery complete; only hub slot owns address zero", UVM_LOW)
  endtask

  // An SOF service issued in the same time step as SOF-on (for example the
  // old-address probe's SOF-off) leaves VIP SOF generation stopped. Wait for
  // the first SOF to leave the host so later SOF services see an idle link.
  localparam time SOF_RESTART_TIMEOUT = 2ms;

  task wait_for_sof_restart();
    bit restarted;
    restarted = 1'b0;
    fork begin
      fork
        begin
          wait (shared_status.link_usb_20_state === svt_usb_types::TRANSMIT);
          wait (shared_status.link_usb_20_state === svt_usb_types::ENABLED);
          restarted = 1'b1;
        end
        begin
          #(SOF_RESTART_TIMEOUT);
        end
      join_any
      disable fork;
    end join
    if (!restarted) begin
      `uvm_fatal("USB_ADDRESS_HOST", $sformatf("No SOF within %0t after SOF-on; state=%p", SOF_RESTART_TIMEOUT, shared_status.link_usb_20_state))
    end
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
    `uvm_info("USB_ADDRESS_HOST", $sformatf("Waiting scaled SetAddress recovery: child=%0d address=%02h allowance=%0t",
      index, address, address_recovery_time), UVM_LOW)
    #(address_recovery_time);
    set_slot_address(index + 1, address);
    standard_control(index + 1, address, 6, 16'h0100, 18, "CHILD_ADDRESSED_IDENTITY", default_identity);
    standard_control(index + 1, address, 8, 0, 1, "CHILD_ADDRESS_STATE", unconfigured);
    verify_peers(index + 1);
  endtask

  // End with explicit reset/default EP0 proof for both children, then the upstream hub.
  task terminal_reset();
    byte unsigned empty[$];
    bit [6:0] hub_old;
    address_cfg.final_reset = 1;
    `uvm_info("USB_ADDRESS_HOST", "Starting terminal per-domain reset/default-address isolation", UVM_LOW)
    for (int unsigned index = 0; index < 2; index++) begin
      device_anchor_index = 0;
      port_index = index;
      reset_port();
      standard_control(index + 1, 0, 6, 16'h0100, 18, "TERMINAL_CHILD_DEFAULT", empty, 1);
      void'(validate_standard_descriptor(discovered_payload, svt_usb_types::DESC_TYPE_DEVICE));
      verify_peers(index == 0 ? 2 : 0, index + 1);
      disable_port(index);
    end
    address_cfg.terminal_upstream_reset = 1;
    address_cfg.terminal_upstream_done.reset();
    hub_old = topology.device_address;
    reset_upstream();
    // The hub's SETUP handler writes the token address into both address
    // registers, so a SETUP to address zero would repair a stale committed
    // address. Prove the pre-reset address is dead before that request.
    probe_old_address(hub_old);
    standard_control(0, 0, 6, 16'h0100, 18, "TERMINAL_HUB_DEFAULT", empty, 1);
    validate_hub_identity(discovered_payload);
    `uvm_info("USB_ADDRESS_HOST", "Terminal reset/default EP0 transactions retired for all three domains", UVM_LOW)
  endtask

  // Re-address one entity with the VIP device-framework SET_ADDRESS sequence
  // (USB 2.0 9.4.6: Address state keeps Address state with the new address).
  // The VIP does not update its own routing, so the slot is reconfigured after recovery.
  task vip_set_address(int unsigned slot, bit [6:0] old_address, bit [6:0] new_address, string label);
    svt_usb_device_framework_set_address_transfer_sequence set_address;
    set_address = svt_usb_device_framework_set_address_transfer_sequence::type_id::create(label);
    if (!set_address.randomize() with {
          device_address == local::old_address;
          setup_data_w_value == 16'(local::new_address);
        }) begin
      `uvm_fatal("USB_ADDRESS_HOST", {"Cannot randomize VIP SET_ADDRESS: ", label})
    end
    `uvm_info("USB_ADDRESS_HOST", $sformatf("%s: VIP SET_ADDRESS slot=%0d %02h -> %02h", label, slot, old_address, new_address), UVM_LOW)
    set_address.start(p_sequencer.xfer_sequencer, this);
    if (set_address.req == null || set_address.req.status != svt_sequence_item::ACCEPT) begin
      `uvm_fatal("USB_ADDRESS_HOST", {"VIP SET_ADDRESS did not complete: ", label})
    end
    wait_set_address_evidence(label, old_address, slot, 16'(new_address));
    #(address_recovery_time);
    set_slot_address(slot, new_address);
  endtask

  // Send SET_CONFIGURATION with the VIP device-framework sequence, then read it
  // back; the VIP keeps its request handle local, and the scoreboard rejects failed completions.
  task vip_set_configuration(int unsigned slot, bit [6:0] address, byte unsigned configuration, string label);
    svt_usb_device_framework_set_configuration_transfer_sequence set_configuration;
    byte unsigned expected[$];
    set_configuration = svt_usb_device_framework_set_configuration_transfer_sequence::type_id::create(label);
    if (!set_configuration.randomize() with {
          device_address == local::address;
          setup_data_w_value == 16'(local::configuration);
        }) begin
      `uvm_fatal("USB_ADDRESS_HOST", {"Cannot randomize VIP SET_CONFIGURATION: ", label})
    end
    `uvm_info("USB_ADDRESS_HOST", $sformatf("%s: VIP SET_CONFIGURATION address=%02h value=%0d", label, address, configuration), UVM_LOW)
    set_configuration.start(p_sequencer.xfer_sequencer, this);
    expected = '{configuration};
    standard_control(slot, address, 8, 0, 1, {label, "_READBACK"}, expected);
  endtask

  // USB 2.0 9.2.6.3: a vacated address must not be answered once the new address is committed.
  task probe_old_address(bit [6:0] address);
    usb_old_address_probe probe;
    svt_usb_status link_status;
    probe = usb_old_address_probe::type_id::create("old_address_probe");
    link_status = p_sequencer.get_shared_status(this);
    probe.run(p_sequencer, mac_if, address, topology.speed == USB_SPEED_FULL ? svt_usb_types::FS : svt_usb_types::HS, this,
      link_status);
  endtask

  // By design, Dev0/Dev1 accept both old and new addresses after SET_ADDRESS until the
  // next SETUP commits one of them (usb_reg_if.m.vhdl reg_dev_addr/reg_dev_addr_tmp).
  // This avoids a deadlock if the status-stage handshake is corrupted
  // (chipsalliance/usb2#159). Commit the new address before probing the old one.
  task confirm_new_address(int unsigned slot, bit [6:0] address, string label);
    byte unsigned empty[$];
    standard_control(slot, address, 6, 16'h0100, 18, label, empty, 1);
    void'(validate_standard_descriptor(discovered_payload, svt_usb_types::DESC_TYPE_DEVICE));
  endtask

  // Move all three entities to the next epoch with in-place SET_ADDRESS, without an
  // upstream bus reset; the hub reconfiguration then requires child re-admission.
  // Each move targets the address freed by the previous one, so addresses stay distinct.
  task move_epoch(int unsigned epoch);
    bit [6:0] hub_old;
    bit [6:0] dev0_old;
    bit [6:0] dev1_old;
    hub_old = topology.device_address;
    dev0_old = topology.init_device_address(0);
    dev1_old = topology.init_device_address(1);
    address_cfg.select_epoch(epoch);
    vip_set_address(2, dev1_old, topology.init_device_address(1), $sformatf("EPOCH%0d_DEV1_SET_ADDRESS", epoch));
    confirm_new_address(2, topology.init_device_address(1), $sformatf("EPOCH%0d_DEV1_IDENTITY", epoch));
    probe_old_address(dev1_old);
    vip_set_address(1, dev0_old, topology.init_device_address(0), $sformatf("EPOCH%0d_DEV0_SET_ADDRESS", epoch));
    confirm_new_address(1, topology.init_device_address(0), $sformatf("EPOCH%0d_DEV0_IDENTITY", epoch));
    probe_old_address(dev0_old);
    // USB 2.0 9.4.6/9.4.7: SET_ADDRESS is unspecified in Configured state, so
    // return the hub to Address state first and reconfigure it afterwards.
    vip_set_configuration(0, hub_old, 0, $sformatf("EPOCH%0d_HUB_DECONFIGURE", epoch));
    vip_set_address(0, hub_old, topology.device_address, $sformatf("EPOCH%0d_HUB_SET_ADDRESS", epoch));
    vip_set_configuration(0, topology.device_address, selected_configuration, $sformatf("EPOCH%0d_HUB_RECONFIGURE", epoch));
    probe_old_address(hub_old);
    // USB 2.0 11.5.1.1/11.5.1.2: deconfiguring and reconfiguring the hub leaves its
    // ports Powered-off, so re-admit both children at their new epoch addresses.
    for (int unsigned index = 0; index < 2; index++) begin
      address_child(index);
    end
    verify_peers(2);
    `uvm_info("USB_ADDRESS_HOST", $sformatf("All epoch=%0d moves retired: hub=%02h DEV0=%02h DEV1=%02h",
      epoch, topology.device_address, topology.init_device_address(0), topology.init_device_address(1)), UVM_LOW)
  endtask

  // Enumerate once, then move through the remaining epochs; one terminal reset.
  virtual task body();
    completed = 0;
    if (!$cast(address_cfg, topology) || topology.active_devices !== 2'b11 || !topology.hub_enabled) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Complete address profile requires hub and both children")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    if (!uvm_config_db#(usb_address_setter_fifo)::get(p_sequencer, "", "address_setter_fifo", setter_fifo) || setter_fifo == null) begin
      `uvm_fatal("USB_ADDRESS_HOST", "Passive SetAddress pacing FIFO is unavailable")
    end
    `uvm_info("USB_ADDRESS_HOST", "Starting hub/DEV0/DEV1 address epochs: enumerate once, then re-address each epoch", UVM_LOW)
    address_cfg.select_epoch(0);
    device_anchor_index = 0;
    validated_transfer_count = 0;
    enumerate_hub();
    for (int unsigned index = 0; index < 2; index++) begin
      address_child(index);
    end
    verify_peers(2);
    probe_old_address(0);
    `uvm_info("USB_ADDRESS_HOST", $sformatf("All epoch=0 transfers retired: hub=%02h DEV0=%02h DEV1=%02h",
      topology.device_address, topology.init_device_address(0), topology.init_device_address(1)), UVM_LOW)
    for (int unsigned epoch = 1; epoch < 4; epoch++) begin
      move_epoch(epoch);
    end
    terminal_reset();
    completed = 1;
    `uvm_info("USB_ADDRESS_HOST", "Complete address stimulus retired; passive checker will report identity/reset/drain totals", UVM_LOW)
  endtask
endclass
