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

// Tests USB 2.0 8.4.4, 8.7.1, 8.7.3, 5.8.3, and 8.5.3 data packet framing, CRC16, PID, and overrun validation.
class usb_data_packet_validation_test extends usb_base_test;
  `uvm_component_utils(usb_data_packet_validation_test)

  function new(string name = "usb_data_packet_validation_test", uvm_component parent = null);
    super.new(name);
    test_timeout = 5ms;
  endfunction

  virtual function time full_speed_timeout();
    return 15ms;
  endfunction

  task run_phase(uvm_phase phase);
    usb_data_packet_validation_seq seq;

    phase.raise_objection(this);
    `uvm_info("USB_DATA_VAL_TEST", $sformatf("Starting USB2-8.4.4 data packet validation test; timeout=%0t", test_timeout), UVM_LOW)
    env.wait_for_reset();
    seq = usb_data_packet_validation_seq::type_id::create("data_packet_validation_seq");
    seq.transfer_timeout = (env_cfg.speed == USB_SPEED_FULL) ? 4ms : 500us;
    seq.start(env.virtual_sequencer);
    scenario_completed = seq.completed;
    `uvm_info("USB_DATA_VAL_TEST", "USB2-8.4.4 data packet validation sequence returned", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
