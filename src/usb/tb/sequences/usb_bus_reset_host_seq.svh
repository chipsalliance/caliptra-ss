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

// Compose native entry/reset services; observe host reset intervals through recovery.
class usb_bus_reset_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_bus_reset_host_seq)

  bit l1;
  bit legacy_lpm_confirmed;
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;
  // Optional bench topology; with the hub enabled the reset also re-parks the hub's children.
  usb_env_cfg topology;
  time scenario_timeout = 100ms;
  uvm_event dut_suspended;
  uvm_event reset_completed;
  uvm_event recovery_completed;
  int unsigned reset_intervals;
  int unsigned reset_interval_ends;
  int unsigned native_completions;
  int unsigned reset_exits;
  protected int saved_protocol_action;
  protected int saved_link_action;
  protected bit protocol_action_active;
  protected bit link_action_active;
  protected process service_completion_observer;
  // Default-OFF, read-only native-state diagnostics for the isolated FS/L1 run.
  protected bit native_gate_diag_enabled = 1'b0;
  protected bit native_gate_fresh_armed;
  protected int unsigned native_gate_lpm_changes;
  protected process native_gate_lpm_observer;
  protected process native_gate_fresh_observer;

  // Construct one host companion for either admitted suspend origin.
  function new(string name = "usb_bus_reset_host_seq");
    super.new(name);
  endfunction

  // Stable ID for entry, reset and post-enumeration interval accounting.
  virtual function string report_id();
    return "USB_BUS_RESET_HOST";
  endfunction

  // Emit actual public native state, never a DUT/shadow read or inferred gate.
  protected function void native_gate_checkpoint(string marker);
    if (!native_gate_diag_enabled) return;
    `uvm_info("USB_NATIVE_GATE",
      $sformatf("%s realtime_ns=%0.3f link=%s(%0d) power=%s(%0d) reset_drive/end/complete/exit=%0d/%0d/%0d/%0d lpm_changes=%0d",
        marker, $realtime / 1ns, shared_status.link_usb_20_state.name(), shared_status.link_usb_20_state,
        shared_status.link_usb_20_power_state.name(), shared_status.link_usb_20_power_state,
        reset_intervals, reset_interval_ends, native_completions, reset_exits, native_gate_lpm_changes), UVM_LOW)
  endfunction

  // Kill only diagnostic children; a finishing child clears its own handle first.
  protected function void stop_native_gate_observers();
    if (!native_gate_diag_enabled) return;
    native_gate_fresh_armed = 1'b0;
    if (native_gate_lpm_observer != null) begin
      native_gate_lpm_observer.kill();
      native_gate_lpm_observer = null;
    end
    if (native_gate_fresh_observer != null) begin
      native_gate_fresh_observer.kill();
      native_gate_fresh_observer = null;
    end
  endfunction

  // Parse the sole opt-in; disabled diagnostics do not inspect native event handles.
  protected function void configure_native_gate_diag();
    uvm_cmdline_processor clp;
    string args[$];

    native_gate_diag_enabled = 1'b0;
    clp = uvm_cmdline_processor::get_inst();
    if (clp.get_arg_matches("/^\\+usb_native_gate_diag($|=)/", args) == 0) return;
    if (args.size() != 1) fail_reset("Supply at most one +usb_native_gate_diag=0|1");
    case (args[0])
      "+usb_native_gate_diag=0": native_gate_diag_enabled = 1'b0;
      "+usb_native_gate_diag=1": native_gate_diag_enabled = 1'b1;
      default: fail_reset("Supported native gate diagnostic syntax is +usb_native_gate_diag=0|1");
    endcase
    if (!native_gate_diag_enabled) return;
    if (!l1 || !(usb_cfg.remote_device_cfg[device_anchor(device_address)].connected_bus_speed === svt_usb_types::FS)) fail_reset("Native gate diagnostics require the FS/L1 reset origin");
    if (shared_status.NOTIFY_LINK20_LPM_STATE_CHANGE == null) begin
      fail_reset("Native gate diagnostic capability missing: NOTIFY_LINK20_LPM_STATE_CHANGE");
    end
    if (host_agent.prot.NOTIFY_PROTOCOL_SERVICE_ENDED == null) begin
      fail_reset("Native gate diagnostic capability missing: NOTIFY_PROTOCOL_SERVICE_ENDED");
    end
  endfunction

  // Restore exact service-only actions on normal completion, local failure or kill.
  protected function void restore_service_actions(bit protocol = 1'b1, bit link = 1'b1);
    if (protocol) begin
      if (service_completion_observer != null) begin
        service_completion_observer.kill();
        service_completion_observer = null;
      end
      if (protocol_action_active) begin
        p_sequencer.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_protocol_action);
        protocol_action_active = 1'b0;
      end
    end
    if (link && link_action_active) begin
      p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_link_action);
      link_action_active = 1'b0;
    end
  endfunction

  // Keep the original fatal policy while closing any outstanding service scope.
  protected function void fail_reset(string message);
    stop_native_gate_observers();
    restore_service_actions();
    `uvm_fatal(report_id(), message)
  endfunction

  // UVM kill/stop_sequences must not leave the service-sequencer action changed.
  virtual function void do_kill();
    stop_native_gate_observers();
    restore_service_actions();
    super.do_kill();
  endfunction

  // Serialize one native request and wait for its documented actual completion.
  // The scenario watchdog bounds both submission and this prearmed event wait.
  protected task run_protocol_service(svt_usb_protocol_service_base_sequence service_sequence, string purpose);
    uvm_event service_done;

    if (service_sequence == null || protocol_action_active || service_completion_observer != null ||
        host_agent.prot.NOTIFY_PROTOCOL_SERVICE_ENDED == null) begin
      fail_reset("Protocol service requires one outstanding request and a native completion notification");
    end
    service_done = new("service_done");
    saved_protocol_action = p_sequencer.prot_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    protocol_action_active = 1'b1;
    p_sequencer.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    fork
      begin
        service_completion_observer = process::self();
        host_agent.prot.NOTIFY_PROTOCOL_SERVICE_ENDED.wait_trigger();
        service_done.trigger();
      end
    join_none
    wait (service_completion_observer != null);
    `uvm_info(report_id(), {"Submitting native service and awaiting actual completion: ", purpose}, UVM_LOW)
    service_sequence.start(p_sequencer.prot_service_sequencer);
    service_done.wait_on();
    // IEEE1800.2 wait_on(delta=1) also lets already-waiting response callbacks retire.
    // Native completion, not this delta synchronization, proves the service ended.
    service_done.wait_on(1'b1);
    restore_service_actions(1'b1, 1'b0);
    `uvm_info(report_id(), {"Native service completed; exact warning action restored: ", purpose}, UVM_LOW)
  endtask

  // Retire traffic first, then prearm native observations before entering L1/L2.
  virtual task body();
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_protocol_service_usb_20_lpm_sequence lpm;
    svt_usb_link_service_port_reset_while_suspend_sequence l2_reset;
    svt_usb_link_service_port_reset_while_l1suspend_sequence l1_reset;
    svt_usb_configuration default_address_cfg;
    uvm_event reset_service_ended;
    process entry_observer;
    process drive_observer;
    process completion_observer;
    process exit_observer;
    process ack_observer;
    process sof_observer;
    process watchdog;
    bit entered;
    bit requested;
    bit lpm_requested;
    bit lpm_ack;
    bit post_reset_sof_done;
    realtime reset_started_at;

    completed = 1'b0;
    reset_intervals = 0;
    reset_interval_ends = 0;
    native_completions = 0;
    reset_exits = 0;
    resolve_host_context(1'b1);
    if (dut_suspended == null || reset_completed == null || recovery_completed == null ||
        host_agent.link == null || host_agent.prot == null || scenario_timeout == 0) begin
      fail_reset("Reset requires native link/protocol observation, coordination events and a finite bound");
    end
    if (!(usb_cfg.remote_device_cfg[device_anchor(device_address)].connected_bus_speed === svt_usb_types::FS) || device_address == 0 ||
        !((usb_cfg.tdrst == usb_vip_cfg_builder::vip_ps(USB_FS_RESET_DURATION)) === 1'b1) ||
        !((usb_cfg.tdrst >= usb_cfg.tdrst_min && usb_cfg.tdrst <= usb_cfg.tdrst_max) === 1'b1)) begin
      fail_reset("Reset requires an addressed FS device and coherent native FS1500us drive/check bounds");
    end
    if (l1 && (!legacy_lpm_confirmed || !(usb_cfg.select_lpm_errata_mode === 1'b0))) begin
      fail_reset("L1 reset requires on-wire discovery of legacy LPM; BESL is not claimed");
    end
    if (host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET == null || host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED == null ||
        host_agent.link.NOTIFY_L1_EXIT_VIA_RESET == null || host_agent.link.NOTIFY_L2_EXIT_VIA_RESET == null ||
        host_agent.link.NOTIFY_BUS_IS_L1SUSPENDED == null || host_agent.prot.NOTIFY_20_HOST_RX_PACKET == null) begin
      fail_reset("Documented host reset-drive/completion/exit and LPM packet notifications are required");
    end
    if (host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.is_on()) begin
      fail_reset("A reset interval was already active before the target epoch");
    end
    configure_native_gate_diag();
    if (l1 && host_agent.link.NOTIFY_TX_PACKET_ENDED == null) begin
      fail_reset("Post-L1-reset SOF synchronization requires native TX packet completion");
    end
    reset_service_ended = new("reset_service_ended");
    if (native_gate_diag_enabled) begin
      native_gate_fresh_armed = 1'b0;
      native_gate_lpm_changes = 0;
      `uvm_info("USB_NATIVE_GATE", "Passive FS/L1 diagnostics enabled; waiting for native state events under the existing scenario deadline", UVM_LOW)
      // These children start at the original startup wait below, without a new producer wait.
      fork
        begin
          native_gate_lpm_observer = process::self();
          forever begin
            shared_status.NOTIFY_LINK20_LPM_STATE_CHANGE.wait_trigger();
            native_gate_lpm_changes++;
            native_gate_checkpoint("GATE_LPM_CHANGE");
          end
        end
        begin
          native_gate_fresh_observer = process::self();
          wait (native_gate_fresh_armed);
          host_agent.prot.NOTIFY_PROTOCOL_SERVICE_ENDED.wait_trigger();
          native_gate_checkpoint("GATE_FRESH_SOF_ON_DONE");
          native_gate_fresh_observer = null;
          stop_native_gate_observers();
        end
      join_none
    end
    // See SVT0.0.11 svt_usb_link NOTIFY_* and reset-while-suspend class references.
    // These consume native observations, not another link/PHY state machine.
    fork
      begin
        entry_observer = process::self();
        if (l1) begin
          host_agent.link.NOTIFY_BUS_IS_L1SUSPENDED.wait_trigger();
          wait (shared_status.link_usb_20_state === svt_usb_types::L1SUSPENDED);
        end else begin
          wait (shared_status.link_usb_20_state === svt_usb_types::SUSPENDED);
        end
        entered = 1'b1;
        `uvm_info(report_id(), $sformatf("Native host L%0d admitted; waiting for DUT suspend status", l1 ? 1 : 2), UVM_LOW)
        if (l1) wait (shared_status.link_usb_20_state !== svt_usb_types::L1SUSPENDED);
        else wait (shared_status.link_usb_20_state !== svt_usb_types::SUSPENDED);
        if (!requested) fail_reset("Native link left the admitted origin before the target reset request");
      end
      begin
        drive_observer = process::self();
        forever begin
          host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_on();
          reset_intervals++;
          reset_started_at = $realtime;
          if (!requested || !entered || reset_intervals != 1) begin
            fail_reset($sformatf("Unexpected native reset interval: requested=%b entered=%b count=%0d",
              requested, entered, reset_intervals));
          end
          `uvm_info(report_id(), "Target native host reset-drive interval began; recovery writes remain gated", UVM_LOW)
          host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_off();
          reset_interval_ends++;
          `uvm_info(report_id(), $sformatf("Native reset-drive interval ended: elapsed=%0t count=%0d",
            $realtime - reset_started_at, reset_interval_ends), UVM_LOW)
        end
      end
      begin
        completion_observer = process::self();
        forever begin
          host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
          native_completions++;
          if (!requested || native_completions != 1) fail_reset("Unexpected or repeated native reset completion");
          reset_service_ended.trigger();
          `uvm_info(report_id(), "Native host protocol reset completion observed", UVM_LOW)
        end
      end
      begin
        exit_observer = process::self();
        forever begin
          if (l1) host_agent.link.NOTIFY_L1_EXIT_VIA_RESET.wait_trigger();
          else host_agent.link.NOTIFY_L2_EXIT_VIA_RESET.wait_trigger();
          reset_exits++;
          if (!requested || !entered || reset_exits != 1) fail_reset("Unexpected native EXIT_VIA_RESET notification");
          `uvm_info(report_id(), $sformatf("Native host L%0d_EXIT_VIA_RESET observed", l1 ? 1 : 2), UVM_LOW)
        end
      end
      begin
        uvm_object observed_object;
        svt_usb_packet packet;

        ack_observer = process::self();
        if (l1) begin
          while (!lpm_ack) begin
            host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(observed_object);
            if (!$cast(packet, observed_object) || packet == null) fail_reset("Native RX notification lacks a USB packet");
            if (lpm_requested && packet.get_pid_name_val() === svt_usb_packet::ACK) lpm_ack = 1'b1;
          end
          `uvm_info(report_id(), "Native host RX observed the LPM ACK in the isolated entry window", UVM_LOW)
        end
      end
      begin
        uvm_object observed_object;
        svt_usb_packet packet;

        sof_observer = process::self();
        if (l1) begin
          `uvm_info(report_id(), "Arming native TX completion listener before L1 entry/reset; pre-reset packets are excluded", UVM_LOW)
          while (!post_reset_sof_done) begin
            // SVT0.0.11 svt_usb_link: ENDED proves transmission, not queueing/start.
            host_agent.link.NOTIFY_TX_PACKET_ENDED.wait_trigger_data(observed_object);
            if (reset_intervals == 1 && !host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.is_on()) begin
              if (!$cast(packet, observed_object) || packet == null) fail_reset("Native TX completion lacks a USB packet");
              if (packet.get_pid_name_val() === svt_usb_packet::SOF) begin
                post_reset_sof_done = 1'b1;
                `uvm_info(report_id(), "First target post-reset SOF transmission completed; SOF-OFF may follow reset status proof", UVM_LOW)
              end
            end
          end
        end
      end
      begin
        watchdog = process::self();
        #(scenario_timeout);
        fail_reset($sformatf("Reset/recovery timed out: entry=%b ACK=%b post_reset_sof_done=%b drive/end/complete/exit=%0d/%0d/%0d/%0d state=%s",
          entered, lpm_ack, post_reset_sof_done, reset_intervals, reset_interval_ends,
          native_completions, reset_exits, shared_status.link_usb_20_state.name()));
      end
    join_none
    wait (entry_observer != null && drive_observer != null && completion_observer != null &&
          exit_observer != null && ack_observer != null && sof_observer != null && watchdog != null);

    // Restore only SVT's intended service-response suppression for this lifetime:
    // its slash-less ".*" catcher pattern is treated as a glob by UVM1800.2.
    `uvm_info(report_id(), $sformatf("Starting native L%0d entry at address=%0d; reset drive=%0.0f ps",
      l1 ? 1 : 2, device_address, usb_cfg.tdrst), UVM_LOW)
    if (l1) begin
      lpm = svt_usb_protocol_service_usb_20_lpm_sequence::type_id::create("lpm");
      lpm.blinkstate = 4'h1;
      lpm.dev_address = device_address;
      lpm.lpm_hird = 4'h1;
      lpm.lpm_bremotewake = 1'b0;
      lpm_requested = 1'b1;
      run_protocol_service(lpm, "Legacy LPM entry");
    end else begin
      sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("sof_off");
      run_protocol_service(sof_off, "L2 entry SOF-OFF");
    end
    `uvm_info(report_id(), "Entry service returned; waiting for actual native/DUT admission before reset", UVM_LOW)
    wait (entered && (!l1 || lpm_ack));
    dut_suspended.wait_on();
    if ((l1 && !(shared_status.link_usb_20_state === svt_usb_types::L1SUSPENDED)) ||
        (!l1 && !(shared_status.link_usb_20_state === svt_usb_types::SUSPENDED))) begin
      fail_reset("Native origin changed before reset service submission");
    end
    requested = 1'b1;
    `uvm_info(report_id(), "Admitted origin confirmed; starting native reset with random delay/prerequisites disabled", UVM_LOW)
    saved_link_action = p_sequencer.link_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    link_action_active = 1'b1;
    p_sequencer.link_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    if (l1) begin
      l1_reset = svt_usb_link_service_port_reset_while_l1suspend_sequence::type_id::create("l1_reset");
      l1_reset.enable_rand_delay = 1'b0;
      l1_reset.enable_rand_prereq = 1'b0;
      l1_reset.start(p_sequencer.link_service_sequencer);
    end else begin
      l2_reset = svt_usb_link_service_port_reset_while_suspend_sequence::type_id::create("l2_reset");
      l2_reset.enable_rand_delay = 1'b0;
      l2_reset.enable_rand_prereq = 1'b0;
      l2_reset.start(p_sequencer.link_service_sequencer);
    end
    `uvm_info(report_id(), "Native reset service returned; awaiting interval end, completion, exit proof and ENABLED", UVM_LOW)
    wait (reset_interval_ends == 1 && native_completions == 1 && reset_exits == 1 &&
          shared_status.link_usb_20_state === svt_usb_types::ENABLED);
    reset_service_ended.wait_on();
    reset_service_ended.wait_on(1'b1);
    restore_service_actions(1'b0, 1'b1);
    if (native_gate_diag_enabled) native_gate_checkpoint("GATE_RESET_DONE");
    if (l1) begin
      // LPM leaves the native SOF processor ON; the unchanged consumer owns SOF-ON.
      // Do not cancel its automatic restart while the first SOF still owns link access.
      `uvm_info(report_id(), "Waiting for first post-reset SOF TX completion before SOF-OFF under the existing scenario deadline", UVM_LOW)
      wait (post_reset_sof_done);
      sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("post_reset_sof_off");
      run_protocol_service(sof_off, "Post-L1-reset SOF-OFF before the unchanged enumeration consumer");
      if (native_gate_diag_enabled) native_gate_checkpoint("GATE_SOF_OFF_DONE");
    end
    if (!$cast(default_address_cfg, usb_cfg.clone())) fail_reset("Unable to clone native host configuration");
    if (topology != null && topology.hub_enabled) begin
      // The upstream reset returns the hub to address zero; children stay parked until the hub is rediscovered.
      if (default_address_cfg.remote_device_cfg_size != 3) fail_reset("Hub reset fixture requires the hub and two child native peers");
      foreach (default_address_cfg.remote_device_cfg[slot]) begin
        if (default_address_cfg.remote_device_cfg[slot] == null) fail_reset("Hub reset fixture has a null native peer");
      end
      default_address_cfg.remote_device_cfg[0].device_address = 0;
      for (int unsigned slot = 1; slot < 3; slot++) begin
        default_address_cfg.remote_device_cfg[slot].device_address = topology.init_parked_address(slot - 1);
        default_address_cfg.remote_device_cfg[slot].connected_hub_device_address = 0;
      end
    end else begin
      if (default_address_cfg.remote_device_cfg_size != 1 || default_address_cfg.remote_device_cfg[0] == null) begin
        fail_reset("Reset fixture requires one hub_bypass native peer");
      end
      default_address_cfg.remote_device_cfg[0].device_address = 0;
    end
    host_agent.reconfigure(default_address_cfg);
    usb_cfg = default_address_cfg;
    // Arm only the passive listener; do not wait on it or gate the consumer.
    if (native_gate_diag_enabled) native_gate_fresh_armed = 1'b1;
    reset_completed.trigger();
    `uvm_info(report_id(), "Native reset complete; peer description address=0 without another reset; guard remains active", UVM_LOW)
    recovery_completed.wait_on();
    if (reset_intervals != 1 || reset_interval_ends != 1 || native_completions != 1 || reset_exits != 1 ||
        host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.is_on()) begin
      fail_reset("Exactly one target reset interval is required through post-reset enumeration and checked recovery");
    end
    entry_observer.kill();
    drive_observer.kill();
    completion_observer.kill();
    exit_observer.kill();
    ack_observer.kill();
    sof_observer.kill();
    watchdog.kill();
    stop_native_gate_observers();
    completed = 1'b1;
    `uvm_info(report_id(), "Native one-reset guard retired after fresh enumeration and checked traffic: drive/end/complete/exit=1/1/1/1", UVM_LOW)
  endtask
endclass
