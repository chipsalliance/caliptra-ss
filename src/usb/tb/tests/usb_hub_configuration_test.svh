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

// USB 2.0 9.1.1.5, 9.4.2, 9.4.5, 9.4.7 hub SetConfiguration/GetConfiguration.
// See usb_hub_configuration_host_seq.
class usb_hub_configuration_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_configuration_test)

  function new(string name = "usb_hub_configuration_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 40ms;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_hub_configuration_host_seq host_sequence;
    scenario_completed = 0;
    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_HUB_CONFIG_TEST", "The hub configuration test requires an active SVT host agent")
    end
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) `uvm_fatal("USB_HUB_CONFIG_TEST", "Hub INIT did not complete")
    host_sequence = usb_hub_configuration_host_seq::type_id::create("configuration_host");
    host_sequence.topology = env.cfg;
    host_sequence.control_endpoint = env.cfg.ep0_out_cfg;
    host_sequence.start(env.virtual_sequencer.host_sequencer);
    scenario_completed = host_sequence.completed;
    if (!scenario_completed) `uvm_fatal("USB_HUB_CONFIG_TEST", "Hub configuration scenario returned incomplete")
    phase.drop_objection(this);
  endtask
endclass
