// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// you may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Provides common construction, configuration, timeout, completion, and final
// pass/fail reporting for standalone USB UVM tests. Derived tests must set
// scenario_completed only after all scenario-specific checking has finished.
//
// The test owns the environment configuration: build_phase creates usb_env_cfg
// for +usb_speed=HS|FS (default HS) and optional +usb_chirp_kj_pairs=0..2 (FS
// only), lets the derived test adjust it through
// configure_env_cfg(), resolves +usb_phy_if=UTMI|ULPI|RAND (default UTMI),
// applies topology/mask CLI selections, enforces separate
// scenario requirements/fixture checks, and publishes it through uvm_config_db.
// Legacy speed-dependent virtual endpoint construction keeps its original order.
//
// Whole-test timeout, highest precedence first:
//   1. +UVM_TIMEOUT=<ns>[,YES|NO] on the command line (standard UVM plusarg,
//      applied by uvm_root before this build_phase runs).
//   2. uvm_config_db#(time) "test_timeout" set for this test by a parent.
//   3. The scenario/speed default from its constructor and full_speed_timeout().
class usb_base_test extends uvm_test;
  `uvm_component_utils(usb_base_test)

  usb_env env;
  usb_env_cfg env_cfg;
  usb_scenario_requirements scenario_requirements;
  bit scenario_completed;

  // Whole-test budget. Scenarios supply constructor and FS defaults;
  // apply_test_timeout() resolves caller overrides and applies the result.
  time test_timeout = USB_DEFAULT_TEST_TIMEOUT;

  function new(string name = "usb_base_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Hook for a derived test to change the default configuration, for example
  // to advertise a different endpoint layout, before the environment uses it.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
  endfunction

  // Declare scenario intent separately from the configuration defaults above.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
  endfunction

  // Optional fixture-specific validation after selection and before env creation.
  virtual function void validate_scenario_cfg(usb_env_cfg cfg);
  endfunction

  // Allow each scenario to budget FS scheduling without overriding caller timeouts.
  virtual function time full_speed_timeout();
    return USB_FS_ENUMERATION_BUDGET + test_timeout;
  endfunction

  function void build_phase(uvm_phase phase);
    string speed_mode = "HS";
    string hub_options[$];
    string active_options[$];
    uvm_cmdline_processor clp = uvm_cmdline_processor::get_inst();

    super.build_phase(phase);
    env_cfg = usb_env_cfg::type_id::create("env_cfg");
    void'($value$plusargs("usb_speed=%s", speed_mode));
    case (speed_mode)
      "HS": env_cfg.build_endpoint_cfgs();
      "FS": env_cfg.select_full_speed();
      default: `uvm_fatal("USB_SPEED", $sformatf("+usb_speed must be HS or FS, not '%s'", speed_mode))
    endcase
    // FS only, checked by usb_env_cfg::validate(): the host answers the device chirp with N < 3 Chirp K-J pairs.
    void'($value$plusargs("usb_chirp_kj_pairs=%d", env_cfg.hs_chirp_kj_pairs));
    configure_env_cfg(env_cfg);
    resolve_phy_if(clp);
    scenario_requirements = usb_scenario_requirements::type_id::create("scenario_requirements", this);
    configure_scenario_requirements(scenario_requirements);
    if (clp.get_arg_values("+usb_hub=", hub_options) > 1) begin
      `uvm_fatal("USB_CFG", "Specify +usb_hub only once; duplicate selections are ambiguous")
    end
    if (hub_options.size() != 0) begin
      case (hub_options[0])
        "0": env_cfg.hub_enabled = 0;
        "1": env_cfg.hub_enabled = 1;
        default: `uvm_fatal("USB_CFG", "+usb_hub must be exactly 0 or 1")
      endcase
    end
    if (clp.get_arg_values("+usb_active_devices=", active_options) > 1) begin
      `uvm_fatal("USB_CFG", "Specify +usb_active_devices only once; duplicate selections are ambiguous")
    end
    if (active_options.size() != 0) begin
      case (active_options[0])
        "0": env_cfg.active_devices = 2'b00;
        "1": env_cfg.active_devices = 2'b01;
        "2": env_cfg.active_devices = 2'b10;
        "3": env_cfg.active_devices = 2'b11;
        default: `uvm_fatal("USB_CFG", "+usb_active_devices must be exactly 0, 1, 2 or 3")
      endcase
    end
    resolve_hub_image_modes(clp);
    scenario_requirements.check(env_cfg);
    env_cfg.validate();
    validate_scenario_cfg(env_cfg);
    if (env_cfg.speed == USB_SPEED_FULL) test_timeout = full_speed_timeout();
    apply_test_timeout();
    uvm_config_db#(usb_env_cfg)::set(this, "env", "cfg", env_cfg);
    `uvm_info("USB_TEST", $sformatf("%s configured: timeout=%0t %s", get_type_name(), test_timeout, env_cfg.convert2string()), UVM_LOW)
    `uvm_info("USB_TEST", {"Environment configuration:\n", env_cfg.sprint()}, UVM_HIGH)
    `uvm_info("USB_HUB_IMAGE_MODE", "Effective common hub image operation: N/A until the common hub-image entry is invoked", UVM_LOW)

    env = usb_env::type_id::create("env", this);
  endfunction

  // Resolve +usb_phy_if=UTMI|ULPI|RAND (default UTMI) after derived test
  // requirements, then lock the selection in usb_top_tb before PHY lock.
  // RAND in a regression template is a default: one explicit UTMI or ULPI on
  // the command line overrides it for debug. Conflicting explicit values fail.
  function void resolve_phy_if(uvm_cmdline_processor clp);
    string phy_options[$];
    string explicit_options[$];
    string phy_request = "<none>";
    virtual usb_phy_sel_if phy_sel;
    bit ok;

    void'(clp.get_arg_values("+usb_phy_if=", phy_options));
    foreach (phy_options[i]) begin
      if (phy_options[i] == "UTMI" || phy_options[i] == "ULPI") begin
        if (explicit_options.size() != 0 && explicit_options[0] != phy_options[i]) begin
          `uvm_fatal("USB_PHY_IF", $sformatf("Conflicting +usb_phy_if=%s and +usb_phy_if=%s", explicit_options[0], phy_options[i]))
        end
        explicit_options.push_back(phy_options[i]);
      end else if (phy_options[i] != "RAND") begin
        `uvm_fatal("USB_PHY_IF", $sformatf("+usb_phy_if must be UTMI, ULPI or RAND, not '%s'", phy_options[i]))
      end
    end
    if (explicit_options.size() != 0) begin
      phy_request = explicit_options[0];
      if (phy_options.size() > explicit_options.size()) begin
        `uvm_info("USB_PHY_IF", $sformatf("+usb_phy_if=%s overrides +usb_phy_if=RAND", phy_request), UVM_LOW)
      end
    end else if (phy_options.size() != 0) begin
      phy_request = "RAND";
    end
    if (phy_options.size() == 0) begin
      // The soft default selects UTMI unless the test requires another PHY.
      ok = env_cfg.randomize();
    end else begin
      case (phy_request)
        "UTMI": ok = env_cfg.randomize() with { phy_if == USB_PHY_UTMI; };
        "ULPI": ok = env_cfg.randomize() with { phy_if == USB_PHY_ULPI; };
        default: begin
          env_cfg.phy_if_default_c.constraint_mode(0);
          ok = env_cfg.randomize();
        end
      endcase
    end
    if (!ok) begin
      `uvm_fatal("USB_PHY_IF", $sformatf("+usb_phy_if=%s conflicts with %s, which requires %s",
                                         phy_request, get_type_name(), env_cfg.required_phy_if.name()))
    end
    if (!uvm_config_db#(virtual usb_phy_sel_if)::get(this, "", "phy_sel_vif", phy_sel) || phy_sel == null) begin
      `uvm_fatal("USB_PHY_IF", "Missing phy_sel_vif from usb_top_tb")
    end
    phy_sel.ulpi = (env_cfg.phy_if == USB_PHY_ULPI);
    phy_sel.locked = 1'b1;
    `uvm_info("USB_PHY_IF", $sformatf("+usb_phy_if=%s selected %s", phy_request, env_cfg.phy_if.name()), UVM_LOW)
  endfunction

  // Resolve typed transport/verification once after derived defaults and before pre-env policy checks.
  function void resolve_hub_image_modes(uvm_cmdline_processor clp);
    string init_options[$], verify_options[$];
    if (clp.get_arg_values("+usb_hub_image_init=", init_options) > 1) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "Specify +usb_hub_image_init only once")
    end
    if (clp.get_arg_values("+usb_hub_image_verify=", verify_options) > 1) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "Specify +usb_hub_image_verify only once")
    end
    if (init_options.size() != 0) begin
      case (init_options[0])
        "memory": env_cfg.hub_image_init = USB_HUB_IMAGE_MEMORY;
        "frontdoor": env_cfg.hub_image_init = USB_HUB_IMAGE_FRONTDOOR;
        default: `uvm_fatal("USB_HUB_IMAGE_MODE", "+usb_hub_image_init must be memory or frontdoor")
      endcase
    end
    if (verify_options.size() == 0) begin
      env_cfg.hub_image_verify = (env_cfg.hub_image_init === USB_HUB_IMAGE_MEMORY) ?
                                USB_HUB_IMAGE_LOCAL_MEMORY : USB_HUB_IMAGE_FRONTDOOR_READBACK;
    end else begin
      case (verify_options[0])
        "memory": env_cfg.hub_image_verify = USB_HUB_IMAGE_LOCAL_MEMORY;
        "frontdoor": env_cfg.hub_image_verify = USB_HUB_IMAGE_FRONTDOOR_READBACK;
        default: `uvm_fatal("USB_HUB_IMAGE_MODE", "+usb_hub_image_verify must be memory or frontdoor")
      endcase
    end
  endfunction

  // Resolve the whole-test timeout (see the class header for precedence) and
  // leave test_timeout holding the value actually in force. Without
  // +UVM_TIMEOUT the value is locked so components cannot extend it.
  function void apply_test_timeout();
    uvm_cmdline_processor clp = uvm_cmdline_processor::get_inst();
    string timeout_args[$];
    string source = "test default";

    if (uvm_config_db#(time)::get(this, "", "test_timeout", test_timeout)) begin
      source = "uvm_config_db";
    end
    if (clp.get_arg_values("+UVM_TIMEOUT=", timeout_args) > 0) begin
      `uvm_info("USB_TEST", $sformatf("+UVM_TIMEOUT=%s supersedes the %s timeout of %0t", timeout_args[0], source, test_timeout), UVM_LOW)
      source = "+UVM_TIMEOUT";
    end else begin
      uvm_root::get().set_timeout(test_timeout, 0);
    end
    test_timeout = uvm_root::get().phase_timeout;
    `uvm_info("USB_TEST", $sformatf("Whole-test timeout %0t from %s", test_timeout, source), UVM_LOW)
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (!scenario_completed) begin
      `uvm_fatal("USB_INCOMPLETE", "Selected USB test did not complete its scenario")
    end
  endfunction

  function void report_phase(uvm_phase phase);
    uvm_report_server reports;

    super.report_phase(phase);
    reports = uvm_report_server::get_server();
    if (scenario_completed &&
        reports.get_severity_count(UVM_ERROR) == 0 &&
        reports.get_severity_count(UVM_FATAL) == 0) begin
      `uvm_info("USB_TEST_PASS", $sformatf("%s completed all required checks", get_type_name()), UVM_NONE)
      $display("* TESTCASE PASSED");
    end else begin
      `uvm_info("USB_TEST_FAIL", "USB scenario did not satisfy the pass criteria", UVM_NONE)
      $display("* TESTCASE FAILED");
    end
  endfunction
endclass
