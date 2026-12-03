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

// Typed DUT service expectations; publication and final drain are separate from passive checking.
class usb_periodic_service_cmd extends uvm_sequence_item;
  `uvm_object_utils(usb_periodic_service_cmd)

  typedef enum {OPEN_EPOCH, EXPECT_SERVICE, FINISH_SERVICE, CLOSE_EPOCH} kind_e;
  kind_e kind;
  string source;
  longint unsigned epoch = 0;
  longint unsigned operation_id = 0;
  logic [6:0] device_address;
  logic [3:0] endpoint_number;
  usb_direction_e direction;
  usb_transfer_type_e transfer_type;
  int unsigned mps;
  int unsigned transactions;
  int unsigned wire_bytes;
  int unsigned data_packets;
  int unsigned service_intervals;
  logic [7:0] payload_base;
  logic [7:0] payload_packet_stride;

  // The executor creates a new command for each boundary; consumers do not modify it.
  function new(string name = "usb_periodic_service_cmd");
    super.new(name);
  endfunction

  // Preserve the complete typed DUT oracle when a subscriber retains its own immutable copy.
  virtual function void do_copy(uvm_object rhs);
    usb_periodic_service_cmd other;

    super.do_copy(rhs);
    if (!$cast(other, rhs)) begin
      `uvm_fatal("USB_PERIODIC_COMMAND", "Copy requires a typed periodic service command")
      return;
    end
    kind = other.kind;
    source = other.source;
    epoch = other.epoch;
    operation_id = other.operation_id;
    device_address = other.device_address;
    endpoint_number = other.endpoint_number;
    direction = other.direction;
    transfer_type = other.transfer_type;
    mps = other.mps;
    transactions = other.transactions;
    wire_bytes = other.wire_bytes;
    data_packets = other.data_packets;
    service_intervals = other.service_intervals;
    payload_base = other.payload_base;
    payload_packet_stride = other.payload_packet_stride;
  endfunction
endclass
