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

// Scenario commands and checker acknowledgments cross analysis paths, not checker hierarchy.
class usb_address_epoch_item extends uvm_sequence_item;
  `uvm_object_utils(usb_address_epoch_item)
  typedef enum {QUIESCE, BEGIN_EPOCH, END_EPOCH, ACK} kind_e;
  kind_e kind;
  int unsigned token;
  int unsigned epoch;
  logic [31:0] list_base;
  logic [31:0] data_base;
  int unsigned checked_transfers;
  int unsigned host_transfers;
  int unsigned responses;
  int unsigned in_transfers;
  int unsigned out_transfers;

  // Construct one immutable command/response publication.
  function new(string name = "usb_address_epoch_item");
    super.new(name);
  endfunction
endclass
