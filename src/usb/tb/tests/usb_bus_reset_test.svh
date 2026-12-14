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

// Select one admitted FS reset origin without duplicating fixture engines.
class usb_bus_reset_test extends usb_base_test;
  `uvm_component_utils(usb_bus_reset_test)

  bit l1;

  // Construct a test with base-owned timeout, objections and final checking.
  function new(string name = "usb_bus_reset_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Require the single DEV0 fixture in either topology.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b01, 2'b01);
  endfunction

  // Resolve the scenario before native VIP construction; reject unsupported origins.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    string origin;
    string origin_values[$];
    uvm_cmdline_processor clp;

    clp = uvm_cmdline_processor::get_inst();
    if (clp.get_arg_values("+usb_reset_origin=", origin_values) != 1) begin
      `uvm_fatal("USB_BUS_RESET_TEST", "Supply exactly one +usb_reset_origin=L2|L1")
    end
    origin = origin_values[0];
    case (origin)
      "L2": l1 = 1'b0;
      "L1": l1 = 1'b1;
      default: `uvm_fatal("USB_BUS_RESET_TEST", "Only admitted L2 and legacy-LPM L1 reset origins are supported")
    endcase
    if (!(cfg.speed === USB_SPEED_FULL)) `uvm_fatal("USB_BUS_RESET_TEST", "This reset batch requires +usb_speed=FS")
    if (l1) cfg.lpm_timing_policy = usb_env_cfg::USB_LPM_TIMING_LEGACY_HIRD1;
    `uvm_info("USB_BUS_RESET_TEST", $sformatf("Selected FS L%0d reset with existing native FS1500us timing and retained EP0 service",
      l1 ? 1 : 2), UVM_LOW)
  endfunction

  // Two enumerations (plus two hub enumerations with the hub), optional discovery,
  // two bulk checks and one native reset cycle.
  virtual function time full_speed_timeout();
    return (env_cfg.hub_enabled ? 4 : 2) * USB_FS_ENUMERATION_BUDGET + (l1 ? USB_FS_LPM_DISCOVERY_BUDGET : 0) +
      USB_FS_L2_HOST_CYCLE_TIMEOUT + USB_FS_LINK_TIMEOUT + 2 * USB_FS_TRANSFER_TIMEOUT + USB_FS_FRAME_PERIOD;
  endfunction

  // Run one factory-created leaf; the base checks completion and final severities.
  task run_phase(uvm_phase phase);
    usb_bus_reset_seq reset_sequence;

    phase.raise_objection(this);
    `uvm_info("USB_BUS_RESET_TEST", $sformatf("Starting admitted reset scenario L%0d; whole-test timeout=%0t", l1 ? 1 : 2, test_timeout), UVM_LOW)
    env.wait_for_reset();
    reset_sequence = usb_bus_reset_seq::type_id::create("reset_sequence");
    reset_sequence.l1 = l1;
    reset_sequence.suspend_timeout = USB_FS_L2_HOST_CYCLE_TIMEOUT;
    reset_sequence.scenario_timeout = test_timeout;
    reset_sequence.start(env.virtual_sequencer);
    scenario_completed = reset_sequence.completed;
    `uvm_info("USB_BUS_RESET_TEST", "Reset scenario returned after one-reset proof and checked recovery; entering final checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
