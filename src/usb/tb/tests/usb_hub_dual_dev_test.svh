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
// Hub topology with DEV0 and DEV1 active. Runs usb_hub_dual_dev_seq:
//   +usb_dual_dev_scenario=traffic (default): concurrent endpoint traffic on
//     both devices and cross-device EPSKIP while the peer device moves data.
//   +usb_dual_dev_scenario=toggle: endpoint halt and toggle reset to DATA0 on
//     DEV0, DEV1 and the hub status-change endpoint.
//   +usb_dual_dev_scenario=toggle_explicit: firmware TR/TV toggle clear and
//     set on a generic bulk endpoint, single and double buffered.
class usb_hub_dual_dev_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_dual_dev_test)

  function new(string name = "usb_hub_dual_dev_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 40ms;
  endfunction

  // Phase A splits bulk IN into exact-length one-packet transfers; USB 2.0
  // 5.8.3 ends such a transfer without a zero-length packet.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    foreach (cfg.endpoint_cfgs[index]) begin
      if (cfg.endpoint_cfgs[index].transfer_type == USB_TRANSFER_TYPE_BULK &&
          cfg.endpoint_cfgs[index].direction == USB_DIRECTION_IN) begin
        cfg.endpoint_cfgs[index].allow_aligned_transfer_without_zero_length = 1'b1;
      end
    end
  endfunction

  task run_phase(uvm_phase phase);
    usb_hub_dual_dev_seq scenario_sequence;
    string scenario_name;

    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_DUAL_DEV_TEST", "The dual-device scenario requires an active SVT host agent")
    end
    scenario_sequence = usb_hub_dual_dev_seq::type_id::create("scenario_sequence");
    if (!$value$plusargs("usb_dual_dev_scenario=%s", scenario_name)) begin
      scenario_name = "traffic";
    end
    case (scenario_name)
      "traffic": begin
        scenario_sequence.scenario = usb_hub_dual_dev_seq::SCENARIO_TRAFFIC;
      end
      "toggle": begin
        scenario_sequence.scenario = usb_hub_dual_dev_seq::SCENARIO_TOGGLE;
      end
      "toggle_explicit": begin
        scenario_sequence.scenario = usb_hub_dual_dev_seq::SCENARIO_TOGGLE_EXPLICIT;
      end
      default: begin
        `uvm_fatal("USB_DUAL_DEV_TEST", $sformatf("Unknown +usb_dual_dev_scenario=%s", scenario_name))
      end
    endcase
    `uvm_info("USB_DUAL_DEV_TEST", $sformatf("Starting dual-device scenario %s; timeout=%0t", scenario_name, test_timeout), UVM_LOW)
    scenario_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_sequence.completed;
    `uvm_info("USB_DUAL_DEV_TEST", "Dual-device sequence returned; entering final UVM checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
