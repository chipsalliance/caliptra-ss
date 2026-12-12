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

// USB 2.0 11.9, 11.24.2.2, 11.24.2.7.1.3, 11.24.2.7.2.3, 11.24.2.13 hub selective suspend
// and resume of a downstream port. The embedded devices' DEVCMDSTAT.DSUS is read between
// phases. See usb_hub_port_suspend_host_seq.
class usb_hub_port_suspend_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_port_suspend_test)

  function new(string name = "usb_hub_port_suspend_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 20ms;
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    // The suspended-port probe deliberately receives no reply; the UTMI silence window is the oracle.
    cfg.vip_disable_expected_timeout_check = 1'b1;
  endfunction

  task check_dsus(bit dev0, bit dev1, string label);
    usb_dev_suspend_status_seq status;
    status = usb_dev_suspend_status_seq::type_id::create("dev_suspend_status");
    status.start(env.virtual_sequencer);
    if (status.dsus[0] !== dev0 || status.dsus[1] !== dev1) begin
      `uvm_error("USB_HUB_SUSPEND", $sformatf("%s: DEVCMDSTAT.DSUS DEV0=%0b DEV1=%0b, expected %0b %0b",
        label, status.dsus[0], status.dsus[1], dev0, dev1))
    end else begin
      `uvm_info("USB_HUB_SUSPEND", $sformatf("%s: DEVCMDSTAT.DSUS DEV0=%0b DEV1=%0b as expected", label, dev0, dev1), UVM_LOW)
    end
  endtask

  task run_phase_seq(usb_hub_port_suspend_host_seq host_sequence, usb_hub_port_suspend_host_seq::phase_e phase);
    host_sequence.phase = phase;
    host_sequence.start(env.virtual_sequencer.host_sequencer);
    if (!host_sequence.completed) `uvm_fatal("USB_HUB_SUSPEND_TEST", $sformatf("Phase %s returned incomplete", phase.name()))
  endtask

  virtual task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_hub_port_suspend_host_seq host_sequence;
    scenario_completed = 0;
    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_HUB_SUSPEND_TEST", "The hub port suspend test requires an active SVT host agent")
    end
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) `uvm_fatal("USB_HUB_SUSPEND_TEST", "Hub INIT did not complete")
    host_sequence = usb_hub_port_suspend_host_seq::type_id::create("suspend_host");
    host_sequence.topology = env.cfg;
    host_sequence.control_endpoint = env.cfg.ep0_out_cfg;
    host_sequence.mac_if = env.virtual_sequencer.usb_20_mac_if;
    check_dsus(0, 0, "AFTER_INIT");
    run_phase_seq(host_sequence, usb_hub_port_suspend_host_seq::PHASE_SUSPEND);
    check_dsus(1, 0, "PORT1_SUSPENDED");
    run_phase_seq(host_sequence, usb_hub_port_suspend_host_seq::PHASE_RESUME);
    check_dsus(0, 0, "PORT1_RESUMED");
    run_phase_seq(host_sequence, usb_hub_port_suspend_host_seq::PHASE_DISABLED);
    scenario_completed = 1;
    phase.drop_objection(this);
  endtask
endclass
