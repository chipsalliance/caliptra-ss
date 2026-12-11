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
// USB 2.0 7.1.7.7: the host may signal resume at any time. USB 2.0 7.1.7.6: a
// device suspended from HS must resume at HS without a reset. The SVT host
// suspends, then starts a native resume whose K begins before the DUT's HS
// suspend/reset sample (T2, TWTRSTHS after the DUT reverts to FS). After the
// host returns to HS, the DUT must be awake at HS and receive SOFs
// (chipsalliance/usb2#160).
//   +usb_resume_k_before_t2_ns=N  K starts N ns before T2 (negative: after T2)

// The host suspends before the DUT reverts to FS (200 us of idle), so its
// resume can start before T2; resume K lasts the USB 2.0 TDRSMDN of 20 ms.
class usb_hs_early_resume_vip_cfg_builder extends usb_vip_cfg_builder;
  `uvm_object_utils(usb_hs_early_resume_vip_cfg_builder)

  function new(string name = "usb_hs_early_resume_vip_cfg_builder");
    super.new(name);
  endfunction

  protected virtual function void configure_timers();
    svt_usb_configuration cfgs[2];

    super.configure_timers();
    cfgs[0] = host_cfg;
    cfgs[1] = device_phy_cfg;
    foreach (cfgs[i]) begin
      cfgs[i].tinactivity = vip_ps(150us);
      cfgs[i].tdrsmdn = vip_ps(20ms);
      cfgs[i].tdrsmdn_min = cfgs[i].tdrsmdn;
      cfgs[i].tdrsmdn_nom = cfgs[i].tdrsmdn;
      cfgs[i].tdrsmdn_longint = longint'(cfgs[i].tdrsmdn);
      cfgs[i].tdrsmdn_min_longint = cfgs[i].tdrsmdn_longint;
      cfgs[i].tdrsmdn_nom_longint = cfgs[i].tdrsmdn_longint;
    end
  endfunction
endclass

class usb_hs_early_resume_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_hs_early_resume_host_seq)

  // DUT TWTRSTHS with G_SIM_CHIRP_TIMERS=1 (usb_pie.m.vhdl:209, usb_top_tb.sv:298).
  localparam time DUT_TWTRSTHS = 100us;
  // Native resume service latency is a few ns; allow one debounce period.
  localparam time K_START_TOLERANCE = 1us;

  virtual svt_usb_if mac_if;
  int k_before_t2_ns;
  time k_start;

  function new(string name = "usb_hs_early_resume_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_EARLY_RESUME";
  endfunction

  virtual task body();
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_protocol_service_20_sof_on_sequence sof_on;
    svt_usb_link_service_clear_suspend_sequence resume;
    time t1;
    time t2;
    time k_target;

    resolve_host_context(1'b1);
    k_start = 0;
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("sof_off");
    sof_off.start(p_sequencer.prot_service_sequencer);
    // HS_IDLE -> WF_SUSPEND_OR_RST is the first switch of the DUT to FS XcvrSelect.
    wait (mac_if.utmi_dut_mac_if.XcvrSelect[0] === 1'b1);
    t1 = $time;
    t2 = t1 + DUT_TWTRSTHS;
    k_target = t2 - k_before_t2_ns * 1ns;
    wait (shared_status.link_usb_20_state === svt_usb_types::SUSPENDED);
    if ($time > k_target) begin
      `uvm_fatal(report_id(), $sformatf("Host suspended at %0t, after the requested resume start %0t", $time, k_target))
    end
    #(k_target - $time);
    // A K already on the line would be timestamped at k_target and hide an early start.
    if (mac_if.utmi_dut_mac_if.LineState === 2'b10) begin
      `uvm_fatal(report_id(), $sformatf("LineState is already K at the requested resume start %0t", k_target))
    end
    fork
      begin
        wait (mac_if.utmi_dut_mac_if.LineState === 2'b10);
        k_start = $time;
      end
    join_none
    `uvm_info(report_id(), $sformatf("T1=%0t T2=%0t; starting native resume for K at %0t", t1, t2, k_target), UVM_LOW)
    resume = svt_usb_link_service_clear_suspend_sequence::type_id::create("resume");
    resume.start(p_sequencer.link_service_sequencer);
    sof_on = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("sof_on");
    sof_on.start(p_sequencer.prot_service_sequencer);
    wait (shared_status.link_usb_20_state === svt_usb_types::ENABLED);
    if (k_start == 0 || k_start < k_target || k_start > k_target + K_START_TOLERANCE) begin
      `uvm_fatal(report_id(), $sformatf("Resume K started at %0t, not at the requested %0t", k_start, k_target))
    end
    `uvm_info(report_id(), $sformatf("Resume K started at %0t (%0d ns before T2; negative is after); host ENABLED at HS=%0b",
      k_start, (longint'(t2) - longint'(k_start)) / longint'(1ns), shared_status.host_hi_speed), UVM_LOW)
    completed = 1'b1;
  endtask
endclass

class usb_hs_early_resume_seq extends usb_base_seq;
  `uvm_object_utils(usb_hs_early_resume_seq)

  localparam time SETTLE = 1ms;
  // HS frame number advances every 1 ms; two frames must pass in this window.
  localparam time FRAME_WINDOW = 2500us;
  // 2.5 ms plus the register read time allows at most four frame increments.
  localparam int unsigned FRAME_DELTA_MIN = 2;
  localparam int unsigned FRAME_DELTA_MAX = 4;

  int k_before_t2_ns;
  bit completed;

  function new(string name = "usb_hs_early_resume_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_hs_early_resume_host_seq host_sequence;
    logic [31:0] command;
    logic [31:0] info_first;
    logic [31:0] info_second;
    uvm_reg_field speed_field;
    uvm_reg_field frame_field;
    uvm_reg_field addr_field;
    int unsigned frame_first;
    int unsigned frame_second;

    completed = 1'b0;
    speed_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.Speed;
    frame_field = p_sequencer.reg_model.combo.dev0_csr.INFO.FRAME_NR;
    addr_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR;
    host_sequence = usb_hs_early_resume_host_seq::type_id::create("host_sequence");
    host_sequence.mac_if = p_sequencer.usb_20_mac_if;
    host_sequence.k_before_t2_ns = k_before_t2_ns;
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_EARLY_RESUME", "Host resume sequence returned incomplete")
    end

    #(SETTLE);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info_first);
    #(FRAME_WINDOW);
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info_second);
    frame_first = (info_first & ral_field_mask(frame_field)) >> frame_field.get_lsb_pos();
    frame_second = (info_second & ral_field_mask(frame_field)) >> frame_field.get_lsb_pos();
    `uvm_info("USB_EARLY_RESUME", $sformatf("After host resume: DEVCMDSTAT=0x%08h FRAME_NR %0d -> %0d", command, frame_first, frame_second), UVM_LOW)
    if (2'((command & ral_field_mask(speed_field)) >> speed_field.get_lsb_pos()) !== 2'b10) begin
      `uvm_fatal("USB_EARLY_RESUME", $sformatf("Device did not resume at HS (USB 2.0 7.1.7.6); DEVCMDSTAT=0x%08h", command))
    end
    if ((command & ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS)) != 0) begin
      `uvm_fatal("USB_EARLY_RESUME", $sformatf("Device is still suspended after host resume; DEVCMDSTAT=0x%08h", command))
    end
    // A resume is not a reset: no reset indication, and the INIT address is kept.
    if ((command & ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C)) != 0) begin
      `uvm_fatal("USB_EARLY_RESUME", $sformatf("Bus reset indicated during host resume; DEVCMDSTAT=0x%08h", command))
    end
    if (7'((command & ral_field_mask(addr_field)) >> addr_field.get_lsb_pos()) !== p_sequencer.cfg.init_device_address(0)) begin
      `uvm_fatal("USB_EARLY_RESUME", $sformatf("Device address changed during host resume: expected %0d; DEVCMDSTAT=0x%08h",
        p_sequencer.cfg.init_device_address(0), command))
    end
    // Modulo 2^11 allows wraparound; the upper bound rejects a backward jump.
    if (!(((frame_second - frame_first) & 11'h7ff) inside {[FRAME_DELTA_MIN:FRAME_DELTA_MAX]})) begin
      `uvm_fatal("USB_EARLY_RESUME", $sformatf("Device did not receive %0d-%0d SOFs after resume: FRAME_NR %0d -> %0d",
        FRAME_DELTA_MIN, FRAME_DELTA_MAX, frame_first, frame_second))
    end
    completed = 1'b1;
  endtask
endclass

class usb_hs_early_resume_test extends usb_init_test;
  `uvm_component_utils(usb_hs_early_resume_test)

  function new(string name = "usb_hs_early_resume_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 40ms;
  endfunction

  function void build_phase(uvm_phase phase);
    usb_vip_cfg_builder::type_id::set_type_override(usb_hs_early_resume_vip_cfg_builder::get_type());
    super.build_phase(phase);
  endfunction

  // The resume checks read DEV0 status, so DEV0 must be active; DEV1 may also be.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b01, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    if (cfg.speed != USB_SPEED_HIGH) begin
      `uvm_fatal("USB_EARLY_RESUME", "Requires +usb_speed=HS")
    end
    // T1 is taken from the DUT UTMI XcvrSelect.
    cfg.require_phy_if(USB_PHY_UTMI);
  endfunction

  task run_phase(uvm_phase phase);
    usb_hs_early_resume_seq resume_sequence;
    int k_before_t2_ns;

    phase.raise_objection(this);
    super.run_phase(phase);
    if (!$value$plusargs("usb_resume_k_before_t2_ns=%d", k_before_t2_ns)) begin
      `uvm_fatal("USB_EARLY_RESUME", "Supply +usb_resume_k_before_t2_ns=N")
    end
    resume_sequence = usb_hs_early_resume_seq::type_id::create("resume_sequence", this);
    resume_sequence.k_before_t2_ns = k_before_t2_ns;
    resume_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_completed && resume_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
