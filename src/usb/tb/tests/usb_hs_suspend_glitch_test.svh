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
// change within the DUT's 3.2 us debounce just before that sample, so the DUT
// reads an inconsistent line, takes neither branch, and recovers only through
// its bus-event timer saturation path to FS_IDLE (usb_pie.m.vhdl:1224-1231).
// It then checks the DUT still suspends, and recovers to HS through a native
// port reset while suspended.
//   +usb_suspend_glitch=0  positive control: no glitch, the DUT stays HS in suspend
class usb_hs_suspend_glitch_seq extends usb_base_seq;
  `uvm_object_utils(usb_hs_suspend_glitch_seq)

  // DUT TWTRSTHS with G_SIM_CHIRP_TIMERS=1 (usb_pie.m.vhdl:208, usb_top_tb.sv:298).
  localparam time DUT_TWTRSTHS = 100us;
  // Glitch ends inside the 3.2 us debounce window that precedes the sample.
  localparam time GLITCH_LEAD = 1500ns;
  localparam time GLITCH_WIDTH = 200ns;
  // Timer saturation (3.072 ms), then FS suspend detection and entry.
  localparam time SUSPEND_TIMEOUT = 6ms;
  localparam time RESET_TIMEOUT = 2ms;
  // Without the glitch, suspend follows TWTRSTHS + TWTRSM; with it, saturation is required.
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

  task check_speed(string label, logic [31:0] command, logic [1:0] expected);
    uvm_reg_field speed_field;

    speed_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.Speed;
    if (2'((command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos()) !== expected) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("%s: expected Speed=%0d (1=FS 2=HS); DEVCMDSTAT=0x%08h", label, expected, command))
    end
    `uvm_info("USB_SUSPEND_GLITCH", $sformatf("%s: Speed=%0d DEVCMDSTAT=0x%08h", label, expected, command), UVM_LOW)
  endtask

  virtual task body();
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_link_service_port_reset_while_suspend_sequence l2_reset;
    logic [31:0] command;
    logic [31:0] dsus_mask;
    time sample_entry;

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
      drive_line(svt_usb_physical_service::DRIVE_SE0);
      #(GLITCH_WIDTH);
      drive_line(svt_usb_physical_service::DRIVE_J);
      `uvm_info("USB_SUSPEND_GLITCH", "LineState glitch driven before the DUT suspend/reset sample", UVM_LOW)
    end

    poll_csr_bits("DEVCMDSTAT.DSUS set", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, dsus_mask, 1'b1, SUSPEND_TIMEOUT, command);
    if (glitch != (($time - sample_entry) >= SATURATION_MIN)) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", $sformatf("Suspend %0t after FS reversion does not match glitch=%0b", $time - sample_entry, glitch))
    end
    // The saturation path sets FS (usb_pie.m.vhdl:1231); a normal suspend keeps HS.
    check_speed("Suspended", command, glitch ? 2'b01 : 2'b10);

    l2_reset = svt_usb_link_service_port_reset_while_suspend_sequence::type_id::create("l2_reset");
    l2_reset.enable_rand_delay = 1'b0;
    l2_reset.enable_rand_prereq = 1'b0;
    l2_reset.start(p_sequencer.host_sequencer.link_service_sequencer);
    poll_csr_bits("DEVCMDSTAT.DSUS clear", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, dsus_mask, 1'b0, RESET_TIMEOUT, command);
    poll_csr_bits("DEVCMDSTAT.DRES_C set", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT,
      ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C), 1'b1, RESET_TIMEOUT, command);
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

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    if (cfg.speed != USB_SPEED_HIGH) begin
      `uvm_fatal("USB_SUSPEND_GLITCH", "Requires +usb_speed=HS")
    end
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
