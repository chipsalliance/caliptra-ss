// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// USB 2.0 8.5.1 PING flow control (Figures 8-28, 8-29) on DEV0 EP1
// bulk OUT at high speed (usb_ping_flow_seq), after INIT.
class usb_ping_flow_test extends usb_init_test;
  `uvm_component_utils(usb_ping_flow_test)

  function new(string name = "usb_ping_flow_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_ping_flow_seq scenario;

    phase.raise_objection(this);
    env.wait_for_reset();
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_PING_TEST", "INIT did not complete")
    end
    scenario = usb_ping_flow_seq::type_id::create("scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed && scenario.failures == 0;
    phase.drop_objection(this);
  endtask
endclass
