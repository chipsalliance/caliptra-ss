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

class usb_ocp_warm_reset_test extends usb_ocp_base_test;
  `uvm_component_utils(usb_ocp_warm_reset_test)
  usb_ocp_warm_reset_control control;
  usb_ocp_warm_reset_catcher reset_catcher;

  function new(string name = "usb_ocp_warm_reset_test", uvm_component parent = null);
    super.new(name,parent);
  endfunction

  function void build_phase(uvm_phase phase);
    control = usb_ocp_warm_reset_control::type_id::create("warm_reset_control");
    uvm_config_db#(usb_ocp_warm_reset_control)::set(this,"env*","warm_reset_control",control);
    usb_ocp_observer::type_id::set_inst_override(
      usb_ocp_warm_reset_observer::get_type(),{get_full_name(),".env.observer"});
    usb_ocp_scoreboard::type_id::set_inst_override(
      usb_ocp_warm_reset_scoreboard::get_type(),{get_full_name(),".env.scoreboard"});
    super.build_phase(phase);
  endfunction

  task run_phase(uvm_phase phase);
    usb_ocp_warm_reset_seq scenario;
    phase.raise_objection(this);
    env.wait_for_reset();
    if (!uvm_config_db#(virtual usb_bus_reset_if)::get(env,"","bus_reset_vif",control.reset_vif))
      `uvm_fatal("OCP_WARM_RESET", "Missing subsystem global-reset interface")
    reset_catcher = usb_ocp_warm_reset_catcher::type_id::create("reset_tail_catcher");
    reset_catcher.control = control;
    reset_catcher.reporter = env.host_agent.prot;
    uvm_report_cb::add(env.host_agent.prot,reset_catcher);
    if ($test$plusargs("usb_ocp_warm_reset_report_negative")) begin
      env.host_agent.prot.uvm_report_error(
        "register_fail:PROTOCOL TRANSACTOR:IN-LINE:rx_packet_routed_check",
        {"Description: Detect Unexpected Packet - Can't tell where ",
         "this packet should go, No device with matching address found!"});
      `uvm_fatal("OCP_WARM_RESET_NEGATIVE", "Unowned routing-report sensitivity control must fail")
    end
    scenario = usb_ocp_warm_reset_seq::type_id::create("warm_reset_campaign");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed;
    uvm_report_cb::delete(env.host_agent.prot,reset_catcher);
    phase.drop_objection(this);
  endtask
endclass
