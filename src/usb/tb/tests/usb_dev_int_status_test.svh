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

// USB_DEV_INT_STATUS_RW on both children behind the hub: INTSETSTAT read and
// write-1-to-set, and the DEVCMDSTAT.INTONNAK_AO/AI/CO/CI NAK interrupt paths.
class usb_dev_int_status_test extends usb_hub_init_test;
  `uvm_component_utils(usb_dev_int_status_test)

  function new(string name = "usb_dev_int_status_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // The scenario enumerates and drives both children.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.endpoint_cfgs.delete();
    // One maximum-size packet per transfer ends without a ZLP (USB 2.0 5.8.3).
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_bulk_in", 1, USB_DIRECTION_IN,
      USB_TRANSFER_TYPE_BULK, cfg.bulk_max_packet_size(), 1, 1'b1)));
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_bulk_out", 1, USB_DIRECTION_OUT,
      USB_TRANSFER_TYPE_BULK, cfg.bulk_max_packet_size(), 1, 1'b1)));
    test_timeout = 1s;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_dev_int_status_seq scenario;

    phase.raise_objection(this);
    `uvm_info("USB_INT_STATUS_TEST", $sformatf("Starting interrupt status scenario; timeout=%0t", test_timeout), UVM_LOW)
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_INT_STATUS_TEST", "The interrupt status scenario requires an active SVT host agent")
    end
    scenario = usb_dev_int_status_seq::type_id::create("dev_int_status");
    scenario.scenario_timeout = test_timeout;
    scenario.phase_timeout = env_cfg.speed == USB_SPEED_FULL ? 10ms : 1ms;
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    `uvm_info("USB_INT_STATUS_TEST", "Interrupt status scenario returned; entering final checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
