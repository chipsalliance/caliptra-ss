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

// Tests USB 2.0 LPM ECN 2.1, 2.2 (2.2.1, 2.2.2) and LPM Errata 2.2.1 token validation.
class usb_lpm_token_test extends usb_base_test;
  `uvm_component_utils(usb_lpm_token_test)

  function new(string name = "usb_lpm_token_test", uvm_component parent = null);
    super.new(name);
    test_timeout = 8ms;
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.lpm_timing_policy = usb_env_cfg::USB_LPM_TIMING_LEGACY_HIRD1;
    cfg.recovery_transfer_timeout = cfg.speed == USB_SPEED_FULL ? USB_FS_L1_CYCLE_TIMEOUT : USB_DEFAULT_LINK_TIMEOUT;
  endfunction

  virtual function time full_speed_timeout();
    return 25ms;
  endfunction

  task run_phase(uvm_phase phase);
    usb_lpm_token_seq lpm_sequence;

    phase.raise_objection(this);
    `uvm_info("USB_LPM_TOK_TEST", $sformatf("Starting LPM-2.2 token validation test; timeout=%0t", test_timeout), UVM_LOW)
    env.wait_for_reset();
    lpm_sequence = usb_lpm_token_seq::type_id::create("lpm_sequence");
    lpm_sequence.l1_case_timeout = env_cfg.speed == USB_SPEED_FULL ? USB_FS_L1_CYCLE_TIMEOUT : 1ms;
    lpm_sequence.start(env.virtual_sequencer);
    scenario_completed = lpm_sequence.completed;
    `uvm_info("USB_LPM_TOK_TEST", "LPM-2.2 token validation sequence returned", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
