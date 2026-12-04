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

// Hub-only, both-device profile. Defaults choose the scenario; requirements
// independently reject conflicting CLI selections before env construction.
class usb_hub_init_test extends usb_init_test;
  `uvm_component_utils(usb_hub_init_test)

  // Construct the shared HS/FS hub profile.
  function new(string name = "usb_hub_init_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Allow the exact-DEV0 profile to reuse policy/default construction.
  virtual function bit [1:0] scenario_devices();
    return 2'b11;
  endfunction

  // Supply defaults only; CLI processing remains in the common base.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.hub_enabled = 1;
    cfg.active_devices = scenario_devices();
  endfunction

  // Require the scenario's exact active set, rather than repairing overrides.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_hub();
    requirements.require_active_devices(scenario_devices(), scenario_devices());
  endfunction
endclass
