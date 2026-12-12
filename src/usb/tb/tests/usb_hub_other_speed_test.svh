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

// USB 2.0 9.6.2/9.6.4 Device_Qualifier and Other_Speed_Configuration (+usb_hub=1).
class usb_hub_other_speed_test extends usb_base_test;
  `uvm_component_utils(usb_hub_other_speed_test)

  // Hub, DEV0 and DEV1 initialization plus about 20 descriptor requests.
  localparam int unsigned CONTROL_TRANSFER_BOUND = 72;
  localparam time HS_INIT_OVERHEAD = 2ms;

  function new(string name = "usb_hub_other_speed_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = HS_INIT_OVERHEAD + CONTROL_TRANSFER_BOUND * USB_DEFAULT_CONTROL_TRANSFER_TIMEOUT;
  endfunction

  virtual function time full_speed_timeout();
    return 3 * USB_FS_ENUMERATION_BUDGET + CONTROL_TRANSFER_BOUND * USB_FS_CONTROL_TRANSFER_TIMEOUT;
  endfunction

  task run_phase(uvm_phase phase);
    usb_hub_other_speed_seq sequence_handle;

    phase.raise_objection(this);
    env.wait_for_reset();
    sequence_handle = usb_hub_other_speed_seq::type_id::create("hub_other_speed_sequence");
    sequence_handle.start(env.virtual_sequencer);
    scenario_completed = sequence_handle.completed;
    if (!scenario_completed) begin
      `uvm_error("USB_HUB_OTHER_SPEED_TEST", "Hub other-speed descriptor sequence reported failures")
    end
    phase.drop_objection(this);
  endtask
endclass
