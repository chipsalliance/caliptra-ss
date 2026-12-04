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

// Scenario intent is independent of selected cfg values and CLI overrides.
// The default policy imposes no extra scenario constraints on legacy consumers.
class usb_scenario_requirements extends uvm_object;
  typedef enum {ANY_TOPOLOGY, HUB_BYPASS_REQUIRED, HUB_REQUIRED} topology_e;
  topology_e topology = ANY_TOPOLOGY;
  bit [1:0] required_devices = 2'b00;
  bit [1:0] allowed_devices = 2'b11;

  `uvm_object_utils_begin(usb_scenario_requirements)
    `uvm_field_enum(topology_e, topology, UVM_DEFAULT)
    `uvm_field_int(required_devices, UVM_DEFAULT)
    `uvm_field_int(allowed_devices, UVM_DEFAULT)
  `uvm_object_utils_end

  // Construct an unconstrained, factory-replaceable policy.
  function new(string name = "usb_scenario_requirements");
    super.new(name);
  endfunction

  // Require a hub without silently enabling it in the selected configuration.
  function void require_hub();
    topology = HUB_REQUIRED;
  endfunction

  // Require hub_bypass upstream operation without changing cfg.
  function void require_hub_bypass();
    topology = HUB_BYPASS_REQUIRED;
  endfunction

  // Set minimum and allowed device sets; equal masks express exact intent.
  function void require_active_devices(int unsigned required, int unsigned allowed = 3);
    if (required > 3 || allowed > 3) `uvm_fatal("USB_REQUIREMENTS", "Active-device requirements must use two-device masks 0-3")
    required_devices = 2'(required);
    allowed_devices = 2'(allowed);
  endfunction

  // Return a precise conflict without modifying either policy or selection.
  virtual function string conflict_message(usb_env_cfg cfg);
    if (cfg == null) return "Scenario requirements need a configuration";
    if ((required_devices & ~allowed_devices) !== 2'b00) return "Required devices are outside the allowed device set";
    case (topology)
      ANY_TOPOLOGY: ;
      HUB_BYPASS_REQUIRED: if (cfg.hub_enabled) return "Scenario requires hub_bypass topology";
      HUB_REQUIRED: if (!cfg.hub_enabled) return "Scenario requires hub-enabled topology";
      default: return "Unknown scenario topology requirement";
    endcase
    if ((cfg.active_devices & required_devices) !== required_devices) begin
      return $sformatf("Scenario requires active devices %02b, selected %02b", required_devices, cfg.active_devices);
    end
    if ((cfg.active_devices & ~allowed_devices) !== 2'b00) begin
      return $sformatf("Scenario allows only devices %02b, selected %02b", allowed_devices, cfg.active_devices);
    end
    return "";
  endfunction

  // Enforce intent after all caller/CLI selection, before construction or traffic.
  function void check(usb_env_cfg cfg);
    string reason;
    reason = conflict_message(cfg);
    if (reason != "") `uvm_fatal("USB_REQUIREMENTS", reason)
    `uvm_info("USB_REQUIREMENTS", $sformatf("Scenario requirements satisfied: %s; selected hub=%b active_devices=%02b",
      convert2string(), cfg.hub_enabled, cfg.active_devices), UVM_LOW)
  endfunction

  // Describe effective intent for normal-log checkpoints.
  virtual function string convert2string();
    return $sformatf("topology=%s required=%02b allowed=%02b", topology.name(), required_devices, allowed_devices);
  endfunction
endclass
