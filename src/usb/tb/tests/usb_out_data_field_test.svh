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

class usb_out_data_field_test extends usb_init_test;
  `uvm_component_utils(usb_out_data_field_test)

  function new(string name = "usb_out_data_field_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 200ms;
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_out_data_field_seq field_seq;
    phase.raise_objection(this);
    env.wait_for_reset();
    field_seq = usb_out_data_field_seq::type_id::create("field_seq");
    field_seq.start(env.virtual_sequencer);
    scenario_completed = field_seq.completed;
    phase.drop_objection(this);
  endtask
endclass
