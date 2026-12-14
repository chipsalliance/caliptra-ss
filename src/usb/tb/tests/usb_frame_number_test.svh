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

class usb_frame_number_test extends usb_hub_init_test;
  `uvm_component_utils(usb_frame_number_test)

  function new(string name = "usb_frame_number_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 15ms;
  endfunction

  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11);
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_frame_number_seq frames;
    phase.raise_objection(this);
    super.run_phase(phase);
    if (!scenario_completed) `uvm_fatal("USB_FRAME", "Hub INIT did not complete")
    scenario_completed = 0;
    frames = usb_frame_number_seq::type_id::create("frames", this);
    frames.host_agent = env.host_agent;
    frames.host_cfg = env.vip_cfg_builder.host_cfg;
    frames.start(env.virtual_sequencer);
    scenario_completed = frames.completed;
    phase.drop_objection(this);
  endtask
endclass
