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

// Extend the shared sequencer only for the optional address control/acknowledgment TLM path.
class usb_address_virtual_sequencer extends usb_virtual_sequencer;
  `uvm_component_utils(usb_address_virtual_sequencer)
  uvm_analysis_port #(usb_address_epoch_item) address_commands;
  uvm_tlm_analysis_fifo #(usb_address_epoch_item) address_status;

  // Keep the default virtual sequencer unchanged for every existing consumer.
  function new(string name, uvm_component parent);
    super.new(name, parent);
    address_commands = new("address_commands", this);
    address_status = new("address_status", this);
  endfunction
endclass
