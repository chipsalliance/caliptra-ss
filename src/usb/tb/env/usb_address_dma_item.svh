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

// One authoritative passive full-address DMA sample, including physical memory context and quiescent heartbeats.
class usb_address_dma_item extends uvm_sequence_item;
  `uvm_object_utils(usb_address_dma_item)
  int unsigned source_id;
  logic request;
  logic grant;
  logic write;
  logic [31:0] address;
  logic [31:0] list_program;
  logic [31:0] data_program;
  logic [31:0] physical_address;
  logic memory_request;
  logic memory_write;
  logic traffic_active;
  bit idle_confirmed;
  bit reset_observed;

  // Construct through the factory for monitor fanout.
  function new(string name = "usb_address_dma_item");
    super.new(name);
  endfunction
endclass
