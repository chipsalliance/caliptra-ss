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

// Factory-enable the standard analysis FIFO for observed SetAddress pacing.
class usb_address_setter_fifo extends uvm_tlm_analysis_fifo #(usb_ocp_event);
  `uvm_component_utils(usb_address_setter_fifo)

  // Reuse the native unbounded analysis FIFO implementation without cloning it.
  function new(string name = "usb_address_setter_fifo", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Show readiness without adding stimulus or objections to the passive channel.
  virtual task run_phase(uvm_phase phase);
    `uvm_info("USB_ADDRESS_FIFO", "Passive SetAddress FIFO ready for one serialized host pacing waiter", UVM_LOW)
  endtask

  // Every observed setter must be consumed by its one serialized host waiter.
  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (used() != 0) `uvm_error("USB_ADDRESS_FIFO", "Unconsumed SetAddress timing/correlation evidence")
    `uvm_info("USB_ADDRESS_FIFO", $sformatf("SetAddress observation FIFO status: pending=%0d", used()), UVM_LOW)
  endfunction
endclass
