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

`ifndef CALIPTRA_SS_USB_OCP_SETUP_TERMINATION_TEST_SVH
`define CALIPTRA_SS_USB_OCP_SETUP_TERMINATION_TEST_SVH
class caliptra_ss_usb_ocp_setup_termination_test
    extends caliptra_ss_usb_ocp_setup_supersession_test;
    `uvm_component_utils(caliptra_ss_usb_ocp_setup_termination_test)

    protected svt_usb_agent_configuration timer_profile;

    function new(string name = "caliptra_ss_usb_ocp_setup_termination_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    protected function void check_timer_profile(
        input svt_usb_configuration actual, input string label);
        real actual_timers[$], expected_timers[$];
        string names[$] = '{"tdrst", "tdrst_min", "tdrst_max",
            "tdcnn", "tdetrst", "tsigatt", "tfilt", "tfiltse0",
            "tuch_hs", "tuch_suspend", "tuchend", "twtdch", "twtfs",
            "tdchbit", "tdchse0", "twtrev", "twths", "twtrstfs",
            "twtrsths", "twtclk", "trstrcy", "tinactivity",
            "usb_20_device_timeout_control_hs", "usb_20_utmi_device_timeout_control_hs"};
        string values;
        logic matched;
        if ((actual == null) || (timer_profile == null)) begin
            `uvm_error("SETUP_TERMINATION_RESET_PROFILE", "Timer configuration unavailable")
            `uvm_fatal("SETUP_TERMINATION_RESET_PROFILE", "Functional profile cannot be qualified")
            return;
        end
        actual_timers = '{actual.tdrst, actual.tdrst_min, actual.tdrst_max,
            actual.tdcnn, actual.tdetrst, actual.tsigatt, actual.tfilt, actual.tfiltse0,
            actual.tuch_hs, actual.tuch_suspend, actual.tuchend, actual.twtdch, actual.twtfs,
            actual.tdchbit, actual.tdchse0, actual.twtrev, actual.twths, actual.twtrstfs,
            actual.twtrsths, actual.twtclk, actual.trstrcy, actual.tinactivity,
            actual.usb_20_device_timeout_control_hs, actual.usb_20_utmi_device_timeout_control_hs};
        expected_timers = '{timer_profile.tdrst, timer_profile.tdrst_min, timer_profile.tdrst_max,
            timer_profile.tdcnn, timer_profile.tdetrst, timer_profile.tsigatt,
            timer_profile.tfilt, timer_profile.tfiltse0, timer_profile.tuch_hs,
            timer_profile.tuch_suspend, timer_profile.tuchend, timer_profile.twtdch,
            timer_profile.twtfs, timer_profile.tdchbit, timer_profile.tdchse0,
            timer_profile.twtrev, timer_profile.twths, timer_profile.twtrstfs,
            timer_profile.twtrsths, timer_profile.twtclk, timer_profile.trstrcy,
            timer_profile.tinactivity, timer_profile.usb_20_device_timeout_control_hs,
            timer_profile.usb_20_utmi_device_timeout_control_hs};
        matched = 1;
        values = "";
        foreach (actual_timers[i]) begin
            values = {values, $sformatf(" %s=%0.0f", names[i], actual_timers[i])};
            // These public configuration attributes are real picosecond
            // values, not four-state signals. Compare with the API profile
            // plus the intentional shared inactivity margin.
            if (actual_timers[i] != expected_timers[i]) begin
                matched = 0;
                `uvm_error("SETUP_TERMINATION_RESET_PROFILE", $sformatf(
                    "%s %s=%0.0f ps expected effective functional profile=%0.0f ps",
                    label, names[i], actual_timers[i], expected_timers[i]))
            end
        end
        `uvm_info("SETUP_TERMINATION_RESET_PROFILE", $sformatf(
            "FUNCTIONAL_MODEL profile=USB_VIP_SCALEDOWN_TIMER_VALUES+tinactivity_300us target=%s timers_ps:%s",
            label, values), UVM_NONE)
        if (matched !== 1'b1)
            `uvm_fatal("SETUP_TERMINATION_RESET_PROFILE", "Timer override/copy changed the effective functional profile")
    endfunction

    virtual function void build_phase(uvm_phase phase);
        svt_usb_protocol::type_id::set_inst_override(
            caliptra_ss_usb_stale_publication_protocol::get_type(),
            {get_full_name(), ".env.host_agent.prot"});
        super.build_phase(phase);
        // Functional reset ownership/model compatibility only, NOT physical
        // root-port timing compliance or a normative compression mapping.
        // Inherited setup is finished; child env build has not yet published
        // host_cfg or cloned dev_cfg into remote_cfg. Reapply the coordinated
        // API profile, then restore the shared between-SOF inactivity margin.
        timer_profile = svt_usb_agent_configuration::type_id::create("timer_profile", this);
        timer_profile.set_timer_values(svt_usb_configuration::USB_VIP_SCALEDOWN_TIMER_VALUES);
        timer_profile.tinactivity = caliptra_ss_usb_shared_cfg::USB_TIMER_300US_PS;
        // set_timer_values leaves these inherited response-timeout overrides
        // unchanged. Restore the two clean reference defaults on BOTH roles
        // before profile application and remote cloning; retain strict checks.
        cfg.host_cfg.usb_20_device_timeout_control_hs =
            timer_profile.usb_20_device_timeout_control_hs;
        cfg.host_cfg.usb_20_utmi_device_timeout_control_hs =
            timer_profile.usb_20_utmi_device_timeout_control_hs;
        cfg.dev_cfg.usb_20_device_timeout_control_hs =
            timer_profile.usb_20_device_timeout_control_hs;
        cfg.dev_cfg.usb_20_utmi_device_timeout_control_hs =
            timer_profile.usb_20_utmi_device_timeout_control_hs;
        cfg.host_cfg.set_timer_values(svt_usb_configuration::USB_VIP_SCALEDOWN_TIMER_VALUES);
        cfg.dev_cfg.set_timer_values(svt_usb_configuration::USB_VIP_SCALEDOWN_TIMER_VALUES);
        // Raw scaled inactivity is shorter than standard HS SOF spacing.
        // Match shared setup on BOTH roles without changing SOF cadence.
        cfg.host_cfg.tinactivity = caliptra_ss_usb_shared_cfg::USB_TIMER_300US_PS;
        cfg.dev_cfg.tinactivity = caliptra_ss_usb_shared_cfg::USB_TIMER_300US_PS;
        check_timer_profile(cfg.host_cfg, "host_before_publication");
        check_timer_profile(cfg.dev_cfg, "remote_template_before_clone");
        `uvm_info("SETUP_TERMINATION_RESET_TIMING",
            "FUNCTIONAL_MODEL scaled VIP profile + tinactivity=300us; reset remains 1ms; recovery uses inherited 20us settling + fresh SOF qualification; NOT physical root-50ms or full 10ms recovery compliance",
            UVM_NONE)
        mixed_checker.mode = "TERMINATION";
        uvm_config_db#(bit)::set(null, "", "usb_setup_termination_stimulus_completed", 0);
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_ocp_setup_termination_sequence::type_id::get());
    endfunction

    virtual function void connect_phase(uvm_phase phase);
        caliptra_ss_usb_stale_publication_protocol gate;
        super.connect_phase(phase);
        if (!$cast(gate, env.host_agent.prot))
            `uvm_fatal("SETUP_TERMINATION_GATE", "Host protocol gate override not installed")
        uvm_config_db#(caliptra_ss_usb_stale_publication_protocol)::set(
            null, "*", "usb_termination_gate", gate);
    endfunction

    virtual function void start_of_simulation_phase(uvm_phase phase);
        svt_configuration host_base_cfg, remote_base_cfg;
        svt_usb_configuration active_host_cfg, active_remote_cfg;
        svt_usb_link_service_sequencer link_service_seq;
        super.start_of_simulation_phase(phase);
        link_service_seq = env.host_agent.virt_sequencer.link_service_sequencer;
        if (link_service_seq == null) begin
            `uvm_error("SETUP_TERMINATION_RESPONSE_REPORT", "Actual link-service sequencer unavailable")
            `uvm_fatal("SETUP_TERMINATION_RESPONSE_REPORT", "Cannot elevate native response warnings")
            return;
        end
        if (link_service_seq.get_full_name() !=
            {env.host_agent.get_full_name(), ".link_service_sequencer"}) begin
            `uvm_error("SETUP_TERMINATION_RESPONSE_REPORT", "Link-service handle does not identify the actual host sequencer")
            `uvm_fatal("SETUP_TERMINATION_RESPONSE_REPORT", "Cannot qualify response warning target")
            return;
        end
        // Elevate only this sequencer's native ID; preserve messages and
        // occurrences without guessing response ownership or suppressing it.
        link_service_seq.set_report_severity_id_override(
            UVM_WARNING, "Sequencer", UVM_ERROR);
        // Inspect current VIP configuration copies, not just config_db inputs.
        // Both getters are read-only; do not reconfigure a running link.
        env.host_agent.virt_sequencer.get_cfg(host_base_cfg);
        env.host_agent.get_remote_cfg(remote_base_cfg);
        if (!$cast(active_host_cfg, host_base_cfg) ||
            !$cast(active_remote_cfg, remote_base_cfg)) begin
            `uvm_error("SETUP_TERMINATION_RESET_PROFILE", "Active host/remote configuration unavailable")
            `uvm_fatal("SETUP_TERMINATION_RESET_PROFILE", "Cannot qualify the published functional profile")
            return;
        end
        check_timer_profile(active_host_cfg, "active_host_before_link");
        check_timer_profile(active_remote_cfg, "active_remote_before_link");
    endfunction

    virtual function void check_phase(uvm_phase phase);
        bit completed;
        super.check_phase(phase);
        if (!uvm_config_db#(bit)::get(
            null, "", "usb_setup_termination_stimulus_completed", completed) ||
            (completed !== 1'b1))
            `uvm_error("SETUP_TERMINATION_INCOMPLETE", "Directed termination stimulus did not retire all eight cases")
    endfunction
endclass
`endif
