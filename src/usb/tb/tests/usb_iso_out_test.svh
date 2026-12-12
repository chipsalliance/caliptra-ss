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

// USB 2.0 8.5.5 isochronous OUT on DEV0 EP1 (usb_iso_out_seq), using the
// usb_periodic_test isochronous endpoint layout (+usb_periodic_type=ISO).
class usb_iso_out_test extends usb_periodic_test;
  `uvm_component_utils(usb_iso_out_test)

  function new(string name = "usb_iso_out_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  virtual function time full_speed_timeout();
    return super.full_speed_timeout() + 10 * USB_FS_PERIODIC_TRANSFER_TIMEOUT;
  endfunction

  task run_phase(uvm_phase phase);
    usb_iso_out_seq scenario;
    phase.raise_objection(this);
    env.wait_for_reset();
    scenario = usb_iso_out_seq::type_id::create("scenario");
    scenario.start(env.virtual_sequencer);
    scenario_completed = scenario.completed && scenario.failures == 0;
    phase.drop_objection(this);
  endtask
endclass
