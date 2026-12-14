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

class usb_hub_class_timing_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_class_timing_test)

  // Six timed requests, each allowed the full USB 2.0 9.2.6.4 limits (see usb_hub_class_timing_seq).
  localparam int unsigned TIMED_REQUESTS = 6;

  function new(string name = "usb_hub_class_timing_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = TIMED_REQUESTS * (usb_hub_class_timing_seq::TIMED_TRANSFER_LIMIT + USB_FS_CONTROL_TRANSFER_TIMEOUT) + 20ms;
  endfunction

  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_hub_class_timing_seq host;
    phase.raise_objection(this);
    super.run_phase(phase);
    if (!scenario_completed) `uvm_fatal("USB_CLASS_TIME", "Hub INIT failed")
    scenario_completed = 0;
    host = usb_hub_class_timing_seq::type_id::create("host");
    host.topology = env.cfg;
    host.control_endpoint = env.cfg.ep0_out_cfg;
    host.start(env.virtual_sequencer.host_sequencer);
    scenario_completed = host.completed;
    phase.drop_objection(this);
  endtask
endclass
