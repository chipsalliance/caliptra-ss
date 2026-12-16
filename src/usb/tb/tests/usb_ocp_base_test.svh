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

class usb_ocp_base_test extends usb_base_test;
  `uvm_component_utils(usb_ocp_base_test)
  string peer_service_mode;
  string peer_request = "read";

  function new(string name = "usb_ocp_base_test", uvm_component parent = null);
    super.new(name,parent);
    test_timeout = 3s;
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    if (peer_service_mode != "") begin
      // Leave RAND unpinned unless an explicit PHY overrides it; default to UTMI.
      if ($test$plusargs("usb_phy_if=ULPI"))
        cfg.require_phy_if(USB_PHY_ULPI);
      else if ($test$plusargs("usb_phy_if=UTMI") || !$test$plusargs("usb_phy_if=RAND"))
        cfg.require_phy_if(USB_PHY_UTMI);
      cfg.axi_delay_random = 0;
    end
  endfunction

  function void build_phase(uvm_phase phase);
    uvm_cmdline_processor cli;
    string args[$];
    int l2_faults = 0;
    int hub_faults = 0;
    int setup_retries = 0;
    int retry_naks = 0;
    int peer_pid_canaries = 0;
    int cms_discovery_profiles = 0;
    int cms_count_profiles = 0;
    int parameter_profiles = 0;
    int parameter_samples = 0;
    int peer_requests = 0;
    int peer_write_release_options = 0;
    int unsigned peer_write_release_us = 5;
    cli = uvm_cmdline_processor::get_inst();
    cli.get_args(args);
    foreach (args[i]) begin
      if (uvm_is_match("+usb_ocp_unsupported_parameter*",args[i])) begin
        parameter_profiles++;
        if (get_type_name() != "usb_ocp_unsupported_parameter_test" ||
            parameter_profiles != 1 || args[i] != "+usb_ocp_unsupported_parameter=stage2")
          `uvm_fatal("OCP_PARAMETER_GUARD", "Select exactly the stage2 scalar profile on its owning test")
      end
      if (uvm_is_match("+usb_ocp_parameter_samples*",args[i])) begin
        parameter_samples++;
        if (get_type_name() != "usb_ocp_unsupported_parameter_test" ||
            parameter_samples != 1 ||
            args[i] != "+usb_ocp_parameter_samples=32")
          `uvm_fatal("OCP_PARAMETER_GUARD", "Capability sample count belongs only to the stage2 scalar test")
      end
      if (uvm_is_match("+usb_ocp_cms_discovery*",args[i])) begin
        cms_discovery_profiles++;
        if (get_type_name() != "usb_ocp_bringup_test" || cms_discovery_profiles != 1 ||
            !(args[i] inside {"+usb_ocp_cms_discovery=check",
                              "+usb_ocp_cms_discovery=type_fault"}))
          `uvm_fatal("OCP_CMS_GUARD", "Select one CMS discovery profile on the FIFO bringup test")
      end
      if (uvm_is_match("+usb_ocp_cms_count*",args[i])) begin
        cms_count_profiles++;
        if (get_type_name() != "usb_ocp_bringup_test" || cms_count_profiles != 1 ||
            !(args[i] inside {"+usb_ocp_cms_count=1","+usb_ocp_cms_count=17",
                              "+usb_ocp_cms_count=255"}))
          `uvm_fatal("OCP_CMS_GUARD", "Select one count1/17/255 advertisement on the CMS discovery test")
      end
      if (uvm_is_match("+usb_ocp_ep0_retry_nak*",args[i])) begin
        retry_naks++;
        if (get_type_name() != "usb_ocp_ep0_retry_test" || retry_naks != 1 ||
            !(args[i] inside {"+usb_ocp_ep0_retry_nak=out",
                              "+usb_ocp_ep0_retry_nak=in",
                              "+usb_ocp_ep0_retry_nak=status"}))
          `uvm_fatal("OCP_EP0_RETRY_NAK", "Native NAK controls require one owned retry variant")
      end
      if (uvm_is_match("+usb_ocp_peer_pid_error_canary*",args[i])) begin
        peer_pid_canaries++;
        if (get_type_name() != "usb_ocp_dev1_ep0_overlap_test" ||
            !$test$plusargs("usb_ocp_peer_setup_retry") || peer_pid_canaries != 1 ||
            !(args[i] inside {"+usb_ocp_peer_pid_error_canary=repeat",
                              "+usb_ocp_peer_pid_error_canary=unrelated"}))
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Native PID-error canaries require delayed peer replay")
      end
      if (uvm_is_match("+usb_ocp_peer_setup_retry*",args[i])) begin
        setup_retries++;
        if (get_type_name() != "usb_ocp_dev1_ep0_overlap_test" || setup_retries != 1 ||
            !(args[i] inside {"+usb_ocp_peer_setup_retry",
                              "+usb_ocp_peer_setup_retry=immediate"}))
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Select one peer SETUP retry on the dev1 EP0 test")
      end
      if (uvm_is_match("+usb_ocp_peer_service*",args[i])) begin
        if (get_type_name() != "usb_ocp_dev1_ep0_overlap_test" || peer_service_mode != "" ||
            !$test$plusargs("usb_ocp_peer_setup_retry=immediate") ||
            $test$plusargs("usb_ocp_peer_pid_error_canary") ||
            !(args[i] inside {"+usb_ocp_peer_service=fast","+usb_ocp_peer_service=hold",
                              "+usb_ocp_peer_service=hold_badcrc"}))
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Select fast, hold, or hold_badcrc only with immediate DEV1 SETUP replay")
        case (args[i])
          "+usb_ocp_peer_service=fast": peer_service_mode = "fast";
          "+usb_ocp_peer_service=hold": peer_service_mode = "hold";
          "+usb_ocp_peer_service=hold_badcrc": peer_service_mode = "hold_badcrc";
        endcase
      end
      if (uvm_is_match("+usb_ocp_peer_request*",args[i])) begin
        string prefix = "+usb_ocp_peer_request=";
        peer_requests++;
        if (peer_requests != 1 ||
            !(args[i] inside {"+usb_ocp_peer_request=read","+usb_ocp_peer_request=write",
                              "+usb_ocp_peer_request=replace"}))
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Select one peer request: read, write, or replace")
        peer_request = args[i].substr(prefix.len(),args[i].len()-1);
      end
      if (uvm_is_match("+usb_ocp_peer_write_release_us*",args[i])) begin
        string prefix = "+usb_ocp_peer_write_release_us=";
        string value;
        peer_write_release_options++;
        if (peer_write_release_options != 1 || args[i].len() <= prefix.len() ||
            args[i].substr(0,prefix.len()-1) != prefix)
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Specify +usb_ocp_peer_write_release_us once with a delay in us")
        value = args[i].substr(prefix.len(),args[i].len()-1);
        for (int j = 0; j < value.len(); j++)
          if (!(value.getc(j) inside {[8'h30:8'h39]}))
            `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Peer write release latency must be decimal")
        if (value.len() > 3 || !(value.atoi() inside {[1:100]}))
          `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Peer write release latency must be 1 to 100 us")
        peer_write_release_us = value.atoi();
      end
      if (uvm_is_match("+usb_ocp_l2_fault*",args[i])) begin
        l2_faults++;
        if (get_type_name() != "usb_ocp_suspend_resume_test" || l2_faults != 1 ||
            !(args[i] inside {"+usb_ocp_l2_fault=dsus","+usb_ocp_l2_fault=response"}))
          `uvm_fatal("OCP_L2_NEGATIVE", "Select one owned DSUS/response comparison control")
      end
      if (uvm_is_match("+usb_ocp_fs_hub_fault*",args[i])) begin
        hub_faults++;
        if (get_type_name() != "usb_ocp_dev1_epn_fs_overlap_test" || hub_faults != 1 ||
            args[i] != "+usb_ocp_fs_hub_fault=missing_interface")
          `uvm_fatal("OCP_FS_GUARD", "Missing-interface comparison control requires the FS EPN test")
      end
    end
    if ((peer_requests != 0 && !(peer_service_mode inside {"hold","hold_badcrc"})) ||
        (peer_write_release_options != 0 && peer_request != "write"))
      `uvm_fatal("OCP_SETUP_RETRY_GUARD",
        "+usb_ocp_peer_request requires hold or hold_badcrc, and write owns release latency")
    if (cms_count_profiles != 0 && cms_discovery_profiles != 1)
      `uvm_fatal("OCP_CMS_GUARD", "CMS count programming requires the discovery profile")
    if (get_type_name() == "usb_ocp_unsupported_parameter_test" && parameter_profiles != 1)
      `uvm_fatal("OCP_PARAMETER_GUARD", "Scalar testcase requires explicit stage2 selection")
    // Reject private FIFO selectors on other OCP tests before any actors.
    void'(usb_ocp_fifo_backpressure_epn_checker::ocp_check_control_args(
      get_type_name() == "usb_ocp_fifo_backpressure_epn_test"));
    if (get_type_name() != "usb_ocp_fifo_backpressure_epn_test")
      void'(usb_ocp_fifo_backpressure_ep0_checker::ocp_check_control_args(
        get_type_name() == "usb_ocp_fifo_backpressure_ep0_test"));
    // These instance overrides exist only when this OCP base test is selected.
    usb_env::type_id::set_inst_override(usb_ocp_base_env::get_type(),{get_full_name(),".env"});
    usb_env_cfg::type_id::set_inst_override(usb_ocp_base_env_cfg::get_type(),"env_cfg");
    usb_vip_cfg_builder::type_id::set_inst_override(usb_ocp_base_vip_cfg_builder::get_type(),"vip_cfg_builder");
    super.build_phase(phase);
    if (peer_service_mode != "") begin
      usb_ocp_base_env_cfg cfg;
      string axi_delay;
      if (!$cast(cfg,env_cfg) || cfg.full_speed || cfg.speed != USB_SPEED_HIGH ||
          (cfg.phy_if_required && cfg.phy_if != cfg.required_phy_if))
        `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Paired DEV1 service requires HS and must honor any pinned PHY")
      if ($value$plusargs("usb_axi_delay_random=%s",axi_delay) && axi_delay == "1")
        `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Paired DEV1 service requires deterministic AXI delays")
      cfg.peer_service = usb_ocp_peer_service_callback::type_id::create("peer_service");
      cfg.peer_service.mode = peer_service_mode;
      cfg.peer_service.phy_if = cfg.phy_if;
      cfg.peer_service.request_mode = peer_request;
      cfg.peer_service.write_release_delay_ps = usb_time_ps(peer_write_release_us * 1us);
      if (!uvm_config_db#(virtual usb_packet_memory_monitor_if)::get(
            this,"","dev1_memory_monitor_vif",cfg.peer_service.sram_vif) ||
          cfg.peer_service.sram_vif == null)
        `uvm_fatal("OCP_SETUP_RETRY_GUARD", "Missing DEV1 packet-SRAM write monitor")
      // The DEV1 packet SRAM is 64 bits wide; its port addresses 8-byte words.
      cfg.peer_service.setup_sram_word = usb_ocp_firmware_base_seq::SETUP_BUFFER / 8;
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    usb_ocp_base_env ocp_env;
    usb_ocp_base_env_cfg cfg;
    super.connect_phase(phase);
    if (peer_service_mode != "hold_badcrc" && peer_request == "read") return;
    if (!$cast(cfg,env_cfg) || cfg.peer_service == null ||
        !$cast(ocp_env,env) || ocp_env.observer == null ||
        ocp_env.scoreboard == null || ocp_env.scoreboard.model == null)
      `uvm_fatal("OCP_PEER_SERVICE", "Missing selected passive observer or predictor")
    ocp_env.observer.peer_service = cfg.peer_service;
    ocp_env.scoreboard.model.peer_service = cfg.peer_service;
  endfunction
endclass
