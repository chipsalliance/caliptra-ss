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
//
// Hub topology with DEV0 and DEV1: EPLISTSTART / DATABUFSTART base sweep
// (usb_dma_address_sweep_seq).
class usb_dma_address_sweep_test extends usb_hub_init_test;
  `uvm_component_utils(usb_dma_address_sweep_test)

  function new(string name = "usb_dma_address_sweep_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 60ms;
  endfunction

  // The sweep moves the bases of both device controllers.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  task run_phase(uvm_phase phase);
    usb_dma_address_sweep_seq scenario_sequence;

    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_DMA_SWEEP_TEST", "The DMA base sweep requires an active SVT host agent")
    end
    scenario_sequence = usb_dma_address_sweep_seq::type_id::create("scenario_sequence");
    `uvm_info("USB_DMA_SWEEP_TEST", $sformatf("Starting DMA base sweep; timeout=%0t", test_timeout), UVM_LOW)
    scenario_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
