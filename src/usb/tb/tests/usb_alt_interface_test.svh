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

class usb_alt_interface_test extends usb_hub_init_test;
  `uvm_component_utils(usb_alt_interface_test)

  function new(string name = "usb_alt_interface_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 200ms;
  endfunction

  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.endpoint_cfgs.delete();
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_iso_in", 1, USB_DIRECTION_IN, USB_TRANSFER_TYPE_ISOCHRONOUS, 64, 1, 1'b1, 0, 0)));
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_iso_out", 1, USB_DIRECTION_OUT, USB_TRANSFER_TYPE_ISOCHRONOUS, 64, 1, 1'b1, 0, 0)));
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_alt_interface_seq scenario;
    phase.raise_objection(this);
    env.wait_for_reset();
    scenario = usb_alt_interface_seq::type_id::create("scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    phase.drop_objection(this);
  endtask
endclass
