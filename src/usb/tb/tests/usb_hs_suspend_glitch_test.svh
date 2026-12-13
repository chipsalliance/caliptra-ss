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
// USB 2.0 7.1.7.6: after HS idle the device reverts to FS and samples the line
// TWTRSTHS later to choose suspend (J) or reset (SE0). This test makes LineState
// change within the DUT's 3.2 us debounce just before that sample. The device
// must still decide on the stable line, suspend at its normal time while
// remembering HS (chipsalliance/usb2#160), and not wait for its bus-event timer
// to saturate. It then checks recovery to HS through a native port reset while
// suspended, after the native reset interval, its HS handshake and link enable.
// With the hub enabled it owns the upstream port: suspend is observed on UTMI
// SuspendM and speed on hub CONTROL, since DEV0 only sees its downstream port.
//   +usb_suspend_glitch=0  positive control: no glitch
class usb_hs_suspend_glitch_seq extends usb_base_seq;
  `uvm_object_utils(usb_hs_suspend_glitch_seq)

  // DUT TWTRSTHS with G_SIM_CHIRP_TIMERS=1 (usb_pie.m.vhdl:209, usb_top_tb.sv:298).
  localparam time DUT_TWTRSTHS = 100us;
  // Glitch ends inside the 3.2 us debounce window that precedes the sample.
  localparam time GLITCH_LEAD = 1500ns;
  localparam time GLITCH_WIDTH = 200ns;
  // DUT LineState debounce before the sample (3.2 us).
  localparam time DUT_DEBOUNCE = 3200ns;
  // UTMI 1.05 Table 1 LineState encoding.
  localparam logic [1:0] LINESTATE_SE0 = 2'b00;
  localparam logic [1:0] LINESTATE_J = 2'b01;
  localparam time SUSPEND_TIMEOUT = 6ms;
  localparam time RESET_TIMEOUT = 2ms;
  // Normal suspend follows TWTRSTHS + TWTRSM (200 us); bus-event timer saturation takes 3.072 ms.
  localparam time SATURATION_MIN = 3ms;

  bit glitch = 1'b1;
  bit completed;

  function new(string name = "usb_hs_suspend_glitch_seq");
    super.new(name);
  endfunction

  task drive_line(svt_usb_physical_service::physical_command_type_enum command);
    svt_configuration base_cfg;
    svt_usb_configuration host_cfg;
    svt_usb_physical_service service;

    p_sequencer.host_sequencer.get_cfg(base_cfg);
    if (!$cast(host_cfg, base_cfg)) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "SVT host configuration is unavailable")
    end
    service = svt_usb_physical_service::type_id::create("service");
    service.speed = host_cfg.speed;
    service.cfg = host_cfg;
    if (!service.randomize() with { physical_command == command; device_address == 0; }) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "Unable to randomize the physical service")
    end
    p_sequencer.host_sequencer.usb_20_phys_service_sequencer.execute_item(service);
  endtask

  // command holds the upstream device status: hub CONTROL with the hub, else DEV0 DEVCMDSTAT.
  task check_speed(string label, logic [31:0] command, logic [1:0] expected);
    uvm_reg_field speed_field;

    if (p_sequencer.cfg.hub_enabled) begin
      speed_field = p_sequencer.reg_model.combo.hub.CONTROL.Speed;
    end else begin
      speed_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.Speed;
    end
    if (2'((command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos()) !== expected) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("%s: expected Speed=%0d (1=FS 2=HS); %s=0x%08h", label, expected, speed_field.get_parent().get_name(), command))
    end
    `uvm_info("USB_SUSPEND_GLITCH", $sformatf("%s: Speed=%0d %s=0x%08h", label, expected, speed_field.get_parent().get_name(), command), UVM_LOW)
  endtask

  // The hub has no suspend status CSR; its upstream port suspend drives UTMI SuspendM low.
  task wait_suspendm(string label, logic value, time timeout);
    fork
      begin
        fork
          wait (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.SuspendM === value);
          begin
            #(timeout);
            `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("%s: UTMI SuspendM did not become %b within %0t", label, value, timeout))
          end
        join_any
        disable fork;
      end
    join
    `uvm_info("USB_SUSPEND_GLITCH", $sformatf("%s: UTMI SuspendM=%b", label, value), UVM_LOW)
  endtask

  // Read the upstream device status that check_speed() decodes.
  task read_upstream_status(string label, output logic [31:0] command);
    if (p_sequencer.cfg.hub_enabled) begin
      ral_read32(label, p_sequencer.reg_model.combo.hub.CONTROL, command);
    end else begin
      ral_read32(label, p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    end
  endtask

  virtual task body();
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_link_service_port_reset_while_suspend_sequence l2_reset;
    svt_usb_agent host_agent;
    svt_usb_status shared_status;
    logic [31:0] command;
    logic [31:0] dsus_mask;
    time sample_entry;
    time t2;
    time glitch_se0 = 0;
    time glitch_j = 0;
    bit se0_seen;
    bit j_seen;
    bit reset_drive_ended;
    bit reset_completed;

    completed = 1'b0;
    dsus_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS);
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("sof_off");
    sof_off.start(p_sequencer.host_sequencer.prot_service_sequencer);

    // HS_IDLE -> WF_SUSPEND_OR_RST is the first switch of the DUT to FS XcvrSelect.
    wait (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.XcvrSelect[0] === 1'b1);
    sample_entry = $time;
    `uvm_info("USB_SUSPEND_GLITCH", $sformatf("DUT reverted to FS after HS idle; glitch=%0b", glitch), UVM_LOW)
    if (glitch) begin
      // Synopsys short_reset pattern: glitch SE0, then drive J explicitly
      // because the remote UTMI PHY LineState is driven externally.
      #(DUT_TWTRSTHS - GLITCH_LEAD);
      t2 = sample_entry + DUT_TWTRSTHS;
      if (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.LineState !== LINESTATE_J) begin
        `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("Expected idle J before the glitch; LineState=%b",
          p_sequencer.usb_20_mac_if.utmi_dut_mac_if.LineState))
      end
      // Prove the glitch reaches the DUT LineState inside the debounce window before T2.
      fork
        begin
          wait (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.LineState === LINESTATE_SE0);
          glitch_se0 = $time;
          se0_seen = 1'b1;
          wait (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.LineState === LINESTATE_J);
          glitch_j = $time;
          j_seen = 1'b1;
        end
      join_none
      drive_line(svt_usb_physical_service::DRIVE_SE0);
      #(GLITCH_WIDTH);
      drive_line(svt_usb_physical_service::DRIVE_J);
      if ($time < t2) begin
        #(t2 - $time);
      end
      if (!(se0_seen && j_seen && glitch_se0 >= t2 - DUT_DEBOUNCE && glitch_j < t2)) begin
        `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("LineState glitch not inside the debounce window before T2=%0t: SE0 at %0t, J at %0t",
          t2, glitch_se0, glitch_j))
      end
      `uvm_info("USB_SUSPEND_GLITCH", $sformatf("LineState glitch SE0 at %0t, J at %0t, before the DUT sample at T2=%0t",
        glitch_se0, glitch_j, t2), UVM_LOW)
    end

    if (p_sequencer.cfg.hub_enabled) begin
      wait_suspendm("Hub upstream suspend", 1'b0, SUSPEND_TIMEOUT);
      read_upstream_status("Suspended hub CONTROL", command);
    end else begin
      poll_csr_bits("DEVCMDSTAT.DSUS set", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, dsus_mask, 1'b1, SUSPEND_TIMEOUT, command);
    end
    if (($time - sample_entry) >= SATURATION_MIN) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("Suspend %0t after FS reversion: the device waited for timer saturation (glitch=%0b)", $time - sample_entry, glitch))
    end
    // USB 2.0 7.1.7.6: a device suspended from HS remembers HS.
    check_speed("Suspended", command, 2'b10);

    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent())) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "SVT host agent is unavailable")
    end
    shared_status = p_sequencer.host_sequencer.get_shared_status(this);
    if (shared_status == null || host_agent.link == null || host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET == null ||
        host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED == null) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "Native host reset notifications are unavailable")
    end
    // Arm the native reset observers before the service starts, as usb_bus_reset_host_seq does.
    fork
      begin
        host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_on();
        host_agent.link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_off();
        reset_drive_ended = 1'b1;
      end
      begin
        host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
        reset_completed = 1'b1;
      end
    join_none
    l2_reset = svt_usb_link_service_port_reset_while_suspend_sequence::type_id::create("l2_reset");
    l2_reset.enable_rand_delay = 1'b0;
    l2_reset.enable_rand_prereq = 1'b0;
    l2_reset.start(p_sequencer.host_sequencer.link_service_sequencer);
    // Check recovery only after the reset interval, its HS handshake and link enable.
    fork
      begin
        fork
          wait (reset_drive_ended && reset_completed && shared_status.link_usb_20_state === svt_usb_types::ENABLED);
          begin
            #(RESET_TIMEOUT);
            `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("Port reset did not complete: drive_ended=%0b completed=%0b link=%s",
              reset_drive_ended, reset_completed, shared_status.link_usb_20_state.name()))
          end
        join_any
        disable fork;
      end
    join
    `uvm_info("USB_SUSPEND_GLITCH", $sformatf("Native port reset completed; host link ENABLED at HS=%0b", shared_status.host_hi_speed), UVM_LOW)
    if (!(shared_status.host_hi_speed === 1'b1)) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "Host link did not return to HS after the port reset")
    end
    if (p_sequencer.cfg.hub_enabled) begin
      // An upstream reset resets the hub; DEV0 stays behind its disabled downstream port.
      wait_suspendm("Hub upstream resume", 1'b1, RESET_TIMEOUT);
      read_upstream_status("Hub CONTROL after port reset", command);
    end else begin
      poll_csr_bits("DEVCMDSTAT.DSUS clear", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, dsus_mask, 1'b0, RESET_TIMEOUT, command);
      poll_csr_bits("DEVCMDSTAT.DRES_C set", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT,
        ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C), 1'b1, RESET_TIMEOUT, command);
    end
    check_speed("After port reset", command, 2'b10);
    completed = 1'b1;
  endtask
endclass

class usb_hs_suspend_glitch_test extends usb_init_test;
  `uvm_component_utils(usb_hs_suspend_glitch_test)

  function new(string name = "usb_hs_suspend_glitch_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 12ms;
  endfunction

  // INIT needs DEV0 active; DEV1 may also be.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b01, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    if (cfg.speed != USB_SPEED_HIGH) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "Requires +usb_speed=HS")
    end
    // T1 is taken from the DUT UTMI XcvrSelect.
    cfg.require_phy_if(USB_PHY_UTMI);
  endfunction

  task run_phase(uvm_phase phase);
    usb_hs_suspend_glitch_seq glitch_sequence;
    int unsigned glitch = 1;

    phase.raise_objection(this);
    super.run_phase(phase);
    void'($value$plusargs("usb_suspend_glitch=%d", glitch));
    glitch_sequence = usb_hs_suspend_glitch_seq::type_id::create("glitch_sequence", this);
    glitch_sequence.glitch = (glitch != 0);
    glitch_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_completed && glitch_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
