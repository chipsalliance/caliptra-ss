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

// Require the complete three-entity address profile, never a reduced hub/DEV0 subset.
class usb_address_randomization_test extends usb_hub_init_test;
  `uvm_component_utils(usb_address_randomization_test)

  // Preserve standard test objection ownership and environment factory overrides.
  function new(string name = "usb_address_randomization_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Keep all three entities mandatory despite the shared INIT subset policy.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  // Install extensions before the shared base constructs configuration/environment.
  virtual function void build_phase(uvm_phase phase);
    usb_address_env_cfg address_cfg;
    usb_env_cfg::type_id::set_type_override(usb_address_env_cfg::get_type());
    usb_env::type_id::set_type_override(usb_address_env::get_type());
    super.build_phase(phase);
    // Persistent controller services share the resolved whole-test budget.
    if (!$cast(address_cfg, env_cfg)) begin
      `uvm_fatal("USB_ADDRESS_TEST", "Address epoch configuration is required")
    end
    address_cfg.scenario_timeout = test_timeout;
  endfunction

  // CLI conflicts remain fatal through the existing hub/active-set requirements.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    test_timeout = 2s;
    // Old-address probes deliberately receive no reply; the UTMI silence window is the oracle.
    cfg.vip_disable_expected_timeout_check = 1'b1;
  endfunction

  // Run only the registered full scenario; compile/runtime/coverage remain separate.
  virtual task run_phase(uvm_phase phase);
    usb_address_randomization_seq scenario;
    scenario_completed = 0;
    phase.raise_objection(this);
    `uvm_info("USB_ADDRESS_TEST", "Waiting for common reset admission before starting address stimulus", UVM_LOW)
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_ADDRESS_TEST", "Address randomization requires an active SVT host agent")
    end
    `uvm_info("USB_ADDRESS_TEST", "Reset admitted; starting complete hub/DEV0/DEV1 address-pattern scenario with passive checking", UVM_LOW)
    scenario = usb_address_randomization_seq::type_id::create("address_scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    if (!scenario_completed) `uvm_fatal("USB_ADDRESS_TEST", "Complete address scenario returned incomplete")
    `uvm_info("USB_ADDRESS_TEST", "Address stimulus and services retired; passive DUT-response checking remains active", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
