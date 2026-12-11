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

// Sends a well-formed SETUP token and DATA0 (GET_DESCRIPTOR Device) to one EP0
// address on usb_20_pkt_sequencer. Packet-level stimulus does not need a VIP
// device record, so it can target an address no device owns.
class usb_old_address_packet_seq extends svt_usb_packet_base_sequence;
  `uvm_object_utils(usb_old_address_packet_seq)
  bit [6:0] device_address;
  svt_usb_types::speed_enum speed = svt_usb_types::HS;

  function new(string name = "usb_old_address_packet_seq");
    super.new(name);
  endfunction

  protected task send_packet(svt_usb_packet::pid_type_enum pid_type, svt_usb_packet::pid_name_enum pid_name, bit [7:0] bytes[]);
    svt_usb_packet packet;
    svt_usb_payload exact_payload;
    packet = new_item({"old_address_", pid_name.name()});
    packet.speed = speed;
    packet.payload = new("packet_payload");
    packet.payload_offset = 0;
    start_item(packet);
    if (!packet.randomize() with {
          pid_type == local::pid_type;
          pid_name == local::pid_name;
          device_address == local::device_address;
          ept_num == 0;
          payload.byte_count == local::bytes.size();
        }) begin
      `uvm_fatal("USB_OLD_ADDR_PKT", $sformatf("Failed to randomize %s packet", pid_name.name()))
    end
    if (bytes.size() != 0) begin
      exact_payload = new("exact_payload");
      if (!exact_payload.append_bytes(bytes)) begin
        `uvm_fatal("USB_OLD_ADDR_PKT", "Could not populate SETUP data bytes")
      end
      packet.payload = exact_payload;
    end
    // The VIP uses ET for unsplit response tracking too (USB 2.0 Table 8-3); EP0 is control.
    packet.et = 2'(svt_usb_types::CONTROL);
    finish_item(packet);
    if (!packet.end_is_on()) begin
      packet.wait_end();
    end
  endtask

  virtual task body();
    bit [7:0] none[];
    bit [7:0] setup_bytes[] = '{8'h80, 8'h06, 8'h00, 8'h01, 8'h00, 8'h00, 8'h12, 8'h00};
    send_packet(svt_usb_packet::TOKEN, svt_usb_packet::SETUP, none);
    send_packet(svt_usb_packet::DATA, svt_usb_packet::DATA0, setup_bytes);
    `uvm_info("USB_OLD_ADDR_PKT", $sformatf("Sent SETUP + DATA0 GET_DESCRIPTOR to address %02h EP0", device_address), UVM_LOW)
  endtask
endclass
