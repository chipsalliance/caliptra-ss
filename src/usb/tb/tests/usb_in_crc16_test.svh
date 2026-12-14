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

class usb_in_crc16_test extends usb_init_test;
  `uvm_component_utils(usb_in_crc16_test)

  function new(string name = "usb_in_crc16_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    usb_endpoint_cfg ep_in;
    super.configure_env_cfg(cfg);
    ep_in = cfg.get_endpoint(1, USB_DIRECTION_IN);
    ep_in.allow_aligned_transfer_without_zero_length = 1;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_in_crc16_seq crc_seq;
    phase.raise_objection(this);
    super.run_phase(phase);
    if (!scenario_completed) `uvm_fatal("USB_IN_CRC", "INIT did not complete")
    scenario_completed = 0;
    crc_seq = usb_in_crc16_seq::type_id::create("crc_seq");
    crc_seq.start(env.virtual_sequencer);
    scenario_completed = crc_seq.completed;
    phase.drop_objection(this);
  endtask
endclass
