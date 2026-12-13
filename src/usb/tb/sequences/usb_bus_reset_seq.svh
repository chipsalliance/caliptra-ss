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

// Exercise one admitted FS suspend/reset epoch using the retained EP0 service.
class usb_bus_reset_seq extends usb_resume_recovery_seq;
  `uvm_object_utils(usb_bus_reset_seq)

  bit l1;
  bit completed;
  time suspend_timeout = USB_FS_L2_HOST_CYCLE_TIMEOUT;
  time scenario_timeout = 100ms;
  logic [31:0] raw_reset_command;
  logic [31:0] raw_reset_interrupts;
  bit raw_snapshot_captured;

  // Construct shared orchestration without another controller/reset engine.
  function new(string name = "usb_bus_reset_seq");
    super.new(name);
  endfunction

  // Require retirement after the corresponding native host consumer has joined.
  task check_ep0_retired(usb_init_seq service);
    usb_ep_entry_t entry;

    read_endpoint_entry(service.ep0_in_endpoint, entry);
    if (!(entry.active === 1'b0)) `uvm_fatal("USB_BUS_RESET", "EP0 IN work did not retire before the epoch boundary")
    read_endpoint_entry(service.ep0_out_endpoint, entry);
    if (!(entry.active === 1'b0)) `uvm_fatal("USB_BUS_RESET", "EP0 OUT work did not retire before the epoch boundary")
    `uvm_info("USB_BUS_RESET", $sformatf("EP0 native consumer joined and both entries retired; cumulative SETUP count=%0d",
      service.serviced_request_count), UVM_LOW)
  endtask

  // Snapshot actual frontdoor return data once, while every recovery writer is gated.
  task capture_raw_reset_state();
    logic [31:0] reset_mask;
    logic [31:0] suspend_mask;
    uvm_reg_field address_field;
    uvm_reg_field speed_field;

    if (raw_snapshot_captured) `uvm_fatal("USB_BUS_RESET", "Only one raw snapshot is allowed per target reset")
    `uvm_info("USB_BUS_RESET", "Native reset completed; capturing raw UVM_FRONTDOOR data before ALL software recovery writes", UVM_LOW)
    ral_read32("raw_reset.DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, raw_reset_command);
    ral_read32("raw_reset.INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, raw_reset_interrupts);
    raw_snapshot_captured = 1'b1;
    reset_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C);
    suspend_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS) |
                   ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.LPM_SUS);
    address_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR;
    speed_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.Speed;
    `uvm_info("USB_BUS_RESET", $sformatf("RAW before recovery: DEVCMDSTAT=%08h INTSTAT=%08h address=%0d speed=%0d suspend_masked=%08h",
      raw_reset_command, raw_reset_interrupts, (raw_reset_command & ral_field_mask(address_field)) >> address_field.get_lsb_pos(),
      (raw_reset_command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos(), raw_reset_command & suspend_mask), UVM_LOW)
    // Section B requires raw observation, not an undocumented DEV_ADDR autoclear.
    if ($isunknown(raw_reset_command) || $isunknown(raw_reset_interrupts) ||
        !((raw_reset_command & reset_mask) === reset_mask) || !((raw_reset_command & suspend_mask) === 32'b0) ||
        !(2'((raw_reset_command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos()) === 2'b01)) begin
      `uvm_fatal("USB_BUS_RESET", "Raw reset indication/FS speed/suspend exit invalid before software-assisted recovery")
    end
  endtask

  // An upstream reset resets the hub, not DEV0: rediscover the hub, then reset the
  // DEV0 port so DEV0 sees its own bus reset before the raw snapshot.
  task recover_hub_after_reset();
    usb_hub_image image;
    usb_hub_init_host_seq hub_sequence;
    usb_hub_init_host_seq::operation_e operations[2];
    int unsigned no_csr_offsets[$];

    image = usb_hub_image::type_id::create("reset_hub_image");
    if (!image.build(p_sequencer.cfg.speed, USB_HUB_FIFO_SIZE, no_csr_offsets) || !image.valid) begin
      `uvm_fatal("USB_BUS_RESET", "Cannot build the expected hub fixture for post-reset discovery")
    end
    operations = '{usb_hub_init_host_seq::ENUMERATE_HUB, usb_hub_init_host_seq::RESET_PORT};
    foreach (operations[index]) begin
      hub_sequence = usb_hub_init_host_seq::type_id::create("post_reset_hub_operation");
      hub_sequence.topology = p_sequencer.cfg;
      hub_sequence.fixture = image.fixture_info();
      hub_sequence.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
      hub_sequence.operation = operations[index];
      hub_sequence.port_index = 0;
      hub_sequence.start(p_sequencer.host_sequencer);
      if (!hub_sequence.completed) `uvm_fatal("USB_BUS_RESET", $sformatf("Post-reset hub %s incomplete", operations[index].name()))
    end
    `uvm_info("USB_BUS_RESET", "Hub rediscovered and DEV0 port reset after the upstream reset", UVM_LOW)
  endtask

  // Initial enumeration runs ONCE; post-reset enumeration reuses its service only.
  virtual task body();
    usb_init_seq service;
    usb_lpm_capability_host_seq discovery;
    usb_bus_reset_host_seq reset_host;
    usb_init_host_seq enumeration;
    uvm_event dut_suspended;
    uvm_event reset_completed;
    uvm_event recovery_completed;
    logic [31:0] command;
    logic [31:0] suspend_mask;
    logic [31:0] address_mask;
    logic [31:0] expected_address;
    int unsigned request_count;

    completed = 1'b0;
    raw_snapshot_captured = 1'b0;
    if (!(p_sequencer.cfg.speed === USB_SPEED_FULL) || p_sequencer.cfg.init_device_address(0) == 0) begin
      `uvm_fatal("USB_BUS_RESET", "This admitted-reset batch requires an FS device with a nonzero enumeration address")
    end
    `uvm_info("USB_BUS_RESET", $sformatf("Starting admitted FS L%0d reset: cycle_bound=%0t whole_bound=%0t; initial init runs once",
      l1 ? 1 : 2, suspend_timeout, scenario_timeout), UVM_LOW)
    service = usb_init_seq::type_id::create("service");
    service.lpm_supported = l1;
    usb_initialize_seq::start_dev0(service, m_sequencer, this);
    if (!(service.completed === 1'b1)) `uvm_fatal("USB_BUS_RESET", "Initial enumeration incomplete")
    if (l1) begin
      `uvm_info("USB_BUS_RESET", "Discovering legacy LPM on wire before admitting the L1 reset origin", UVM_LOW)
      discovery = usb_lpm_capability_host_seq::type_id::create("discovery");
      discovery.control_endpoint = service.ep0_out_endpoint;
      discovery.device_address = p_sequencer.cfg.init_device_address(0);
      discovery.device_anchor_index = p_sequencer.cfg.init_device_anchor(0);
      discovery.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
      request_count = service.serviced_request_count + usb_lpm_capability_host_seq::DISCOVERY_REQUEST_COUNT;
      fork
        discovery.start(p_sequencer.host_sequencer);
        service.service_ep0(request_count);
      join
      if (!(discovery.completed === 1'b1) || !(discovery.legacy_lpm_mode === 1'b1) ||
          !(service.serviced_request_count === request_count)) begin
        `uvm_fatal("USB_BUS_RESET", "Reset from L1 requires completed legacy LPM discovery, not a BESL assumption")
      end
    end
    run_recovery_transfer("Pre-reset addressed bulk OUT");
    clear_endpoint_interrupt(get_endpoint(1, USB_DIRECTION_OUT));
    check_ep0_retired(service);
    address_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR);
    expected_address = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR, p_sequencer.cfg.init_device_address(0));
    ral_read32("Pre-reset addressed state", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if (!((command & address_mask) === expected_address)) `uvm_fatal("USB_BUS_RESET", "Initial addressed traffic lacks nonzero CSR address proof")
    check_device_speed("Pre-reset FS admission");
    suspend_mask = l1 ? ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.LPM_SUS) :
                        ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS);
    dut_suspended = new("dut_suspended");
    reset_completed = new("reset_completed");
    recovery_completed = new("recovery_completed");
    reset_host = usb_bus_reset_host_seq::type_id::create("reset_host");
    reset_host.l1 = l1;
    if (l1) reset_host.legacy_lpm_confirmed = discovery.legacy_lpm_mode;
    reset_host.device_address = p_sequencer.cfg.init_device_address(0);
    reset_host.topology = p_sequencer.cfg;
    reset_host.scenario_timeout = scenario_timeout;
    reset_host.dut_suspended = dut_suspended;
    reset_host.reset_completed = reset_completed;
    reset_host.recovery_completed = recovery_completed;

    // No EP0 service survives the joined initial/discovery consumers. Arming
    // rejects any other active caller, and future callers block before W1C.
    service.begin_reset_observation(suspend_timeout + USB_FS_LINK_TIMEOUT + (p_sequencer.cfg.hub_enabled ? USB_FS_ENUMERATION_BUDGET : 0));
    fork
      reset_host.start(p_sequencer.host_sequencer);
      begin
        poll_csr_bits("Admitted DUT suspend origin", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT,
          suspend_mask, 1'b1, suspend_timeout, command);
        `uvm_info("USB_BUS_RESET", $sformatf("DUT L%0d admitted while recovery is gated: DEVCMDSTAT=%08h", l1 ? 1 : 2, command), UVM_LOW)
        dut_suspended.trigger();
        `uvm_info("USB_BUS_RESET", "Waiting for native target reset completion; no recovery/status-clear writes are permitted", UVM_LOW)
        reset_completed.wait_on();
        if (p_sequencer.cfg.hub_enabled) recover_hub_after_reset();
        capture_raw_reset_state();
        service.end_reset_observation();
        service.handle_bus_reset(raw_reset_command);
        if (!(service.bus_reset_serviced === 1'b1) || !service.dut_ep0_ready.is_on() ||
            service.device_address_shadow != 0 || service.current_configuration != 0) begin
          `uvm_fatal("USB_BUS_RESET", "Software-assisted address-zero/EP0 recovery did not complete after the raw snapshot")
        end
        `uvm_info("USB_BUS_RESET", "Raw capture complete, then software reset recovery; starting fresh enumeration-only host consumer", UVM_LOW)
        enumeration = usb_init_host_seq::type_id::create("post_reset_enumeration");
        enumeration.control_endpoint = service.ep0_out_endpoint;
        // Recovery completed above; latest native enumerator needs no DUT readiness input.
        enumeration.device_address = p_sequencer.cfg.init_device_address(0);
        enumeration.device_anchor_index = p_sequencer.cfg.init_device_anchor(0);
        enumeration.start_sof = !p_sequencer.cfg.hub_enabled;
        enumeration.link_timeout = p_sequencer.cfg.link_timeout;
        enumeration.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
        request_count = service.serviced_request_count + service.expected_setup_request_count();
        fork
          enumeration.start(p_sequencer.host_sequencer);
          service.service_ep0(request_count);
        join
        if (!(enumeration.completed === 1'b1) || enumeration.validated_transfer_count != service.expected_setup_request_count() ||
            service.serviced_request_count != request_count || service.current_configuration != enumeration.selected_configuration ||
            service.current_configuration == 0 || service.device_address_shadow != p_sequencer.cfg.init_device_address(0)) begin
          `uvm_fatal("USB_BUS_RESET", "Fresh post-reset consumer/configuration/cumulative EP0 count invalid")
        end
        check_ep0_retired(service);
        ral_read32("Post-reset addressed state", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
        if (!((command & address_mask) === expected_address)) `uvm_fatal("USB_BUS_RESET", "Fresh enumeration failed actual addressed CSR readback")
        recovery_payload_base = 8'h60;
        run_recovery_transfer("Post-reset reenumerated bulk OUT");
        clear_endpoint_interrupt(get_endpoint(1, USB_DIRECTION_OUT));
        recovery_completed.trigger();
      end
    join
    if (!(reset_host.completed === 1'b1) || !raw_snapshot_captured) `uvm_fatal("USB_BUS_RESET", "Native reset proof or raw observation incomplete")
    completed = 1'b1;
    `uvm_info("USB_BUS_RESET", $sformatf("FS L%0d reset scenario completed: init_once, raw snapshot, fresh enumeration, checked recovery, target_resets=%0d",
      l1 ? 1 : 2, reset_host.reset_intervals), UVM_LOW)
  endtask
endclass
