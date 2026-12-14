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

// Configure every physical endpoint index (EP1-EP14 IN and OUT) as bulk on
// both children, then sweep them concurrently with the hub status endpoint.
class usb_ep_index_sweep_test extends usb_hub_init_test;
  `uvm_component_utils(usb_ep_index_sweep_test)

  function new(string name = "usb_ep_index_sweep_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // The sweep enumerates and drives both children.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.endpoint_cfgs.delete();
    // NBPHYSEP counts EP1-EPn in both directions.
    for (int unsigned ep_number = 1; ep_number <= USB_DEV0_NBPHYSEP / 2; ep_number++) begin
      // Exact-size bulk transfers end without a ZLP in both directions (USB 2.0 5.8.3).
      void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint($sformatf("ep%0d_bulk_in", ep_number), ep_number,
        USB_DIRECTION_IN, USB_TRANSFER_TYPE_BULK, cfg.bulk_max_packet_size(), 1, 1'b1)));
      void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint($sformatf("ep%0d_bulk_out", ep_number), ep_number,
        USB_DIRECTION_OUT, USB_TRANSFER_TYPE_BULK, cfg.bulk_max_packet_size(), 1, 1'b1)));
    end
    cfg.hub_status_change_poll = 1'b1;
    test_timeout = 1s;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_ep_index_sweep_seq sweep;

    phase.raise_objection(this);
    `uvm_info("USB_EP_SWEEP_TEST", $sformatf("Starting endpoint-index sweep; timeout=%0t", test_timeout), UVM_LOW)
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_EP_SWEEP_TEST", "The endpoint sweep requires an active SVT host agent")
    end
    sweep = usb_ep_index_sweep_seq::type_id::create("ep_index_sweep");
    sweep.scenario_timeout = test_timeout;
    sweep.lane_timeout = env_cfg.speed == USB_SPEED_FULL ? 10ms : 2ms;
    sweep.start(env.virtual_sequencer);
    scenario_completed = sweep.completed;
    `uvm_info("USB_EP_SWEEP_TEST", "Endpoint-index sweep returned; entering final checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
