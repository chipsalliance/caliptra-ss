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

class usb_addr_field_test extends usb_hub_init_test;
  `uvm_component_utils(usb_addr_field_test)

  function new(string name = "usb_addr_field_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void build_phase(uvm_phase phase);
    usb_env_cfg::type_id::set_type_override(usb_addr_field_cfg::get_type());
    super.build_phase(phase);
  endfunction

  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    usb_endpoint_cfg ep_in;
    super.configure_env_cfg(cfg);
    ep_in = cfg.get_endpoint(1, USB_DIRECTION_IN);
    ep_in.allow_aligned_transfer_without_zero_length = 1;
    test_timeout = 1s;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_addr_field_seq addr_seq;

    phase.raise_objection(this);
    env.wait_for_reset();
    addr_seq = usb_addr_field_seq::type_id::create("addr_seq");
    addr_seq.lane_timeout = env_cfg.speed == USB_SPEED_FULL ? 10ms : 2ms;
    addr_seq.start(env.virtual_sequencer);
    scenario_completed = addr_seq.completed;
    phase.drop_objection(this);
  endtask
endclass
