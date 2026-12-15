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

class usb_hub_port_power_host_limitation_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_port_power_host_limitation_test)

  function new(string name = "usb_hub_port_power_host_limitation_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 200ms;
  endfunction

  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_hub_init_seq init;
    usb_hub_port_power_host_limitation_seq host;
    uvm_event stop;

    phase.raise_objection(this);
    env.wait_for_reset();
    stop = new("stop_ep0");
    init = usb_hub_init_seq::type_id::create("init");
    foreach (init.controller_initializers[dev]) begin
      usb_init_seq child = usb_init_seq::type_id::create($sformatf("dev%0d_service", dev));
      child.device_index = dev;
      child.copy_fixture_configuration(init);
      child.service_stop = stop;
      child.persistent_service_timeout = test_timeout;
      init.controller_initializers[dev] = child;
    end
    init.start(env.virtual_sequencer);
    if (!init.completed) `uvm_fatal("USB_PORT_RECOVERY", "Hub INIT failed")
    host = usb_hub_port_power_host_limitation_seq::type_id::create("host");
    host.topology = env.cfg;
    host.control_endpoint = env.cfg.ep0_out_cfg;
    host.start(env.virtual_sequencer.host_sequencer);
    stop.trigger();
    wait (init.controller_initializers[0].completed && init.controller_initializers[1].completed);
    scenario_completed = host.completed;
    phase.drop_objection(this);
  endtask
endclass
