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

// Immutable snapshots of actual USB DATA/SOF activity, or a checker's completed observation result.
class usb_periodic_traffic_item extends uvm_sequence_item;
  `uvm_object_utils(usb_periodic_traffic_item)

  typedef enum {OBSERVED_SOF, ACCEPTED_DATA, OBSERVED_RESET, SERVICE_CHECKED, EPOCH_CHECKED} kind_e;
  kind_e kind;
  string source;
  longint unsigned epoch;
  longint unsigned operation_id;
  logic [6:0] device_address;
  logic [3:0] endpoint_number;
  usb_direction_e direction;
  usb_transfer_type_e transfer_type;
  longint unsigned sof_index;
  logic [10:0] frame_number;
  int unsigned byte_count;
  logic [7:0] bytes[$];
  longint unsigned data_packets;
  longint unsigned service_intervals;
  longint unsigned wire_bytes;
  bit checks_complete;

  // Snapshots are factory-created and never alias native payload storage.
  function new(string name = "usb_periodic_traffic_item");
    super.new(name);
  endfunction
endclass
