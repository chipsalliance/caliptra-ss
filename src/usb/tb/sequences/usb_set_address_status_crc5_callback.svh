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

// Corrupt the CRC5 of every Status-stage IN token of one SetAddress transfer
// (native svt_usb_packet_exception). USB 2.0 8.3.5.1/8.7.1: a device ignores a
// token with a bad CRC5, so the Status stage never completes. The SETUP and
// every other packet are unchanged.
class usb_set_address_status_crc5_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_set_address_status_crc5_callback)
  bit [6:0] device_address;
  bit [6:0] new_address;
  int unsigned corrupted_tokens;

  function new(string name = "usb_set_address_status_crc5_callback");
    super.new(name);
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    svt_usb_packet_exception exception;
    if (drop || packet == null || transaction == null || transfer == null) return;
    if (transfer.xfer_type != svt_usb_transfer::CONTROL_TRANSFER ||
        transfer.setup_data_brequest != svt_usb_types::SET_ADDRESS ||
        transfer.device_address !== device_address ||
        transfer.setup_data_w_value !== 16'(new_address)) return;
    if (transaction.get_xact_type_val() != svt_usb_types::STATUS_TRANSACTION ||
        packet.pid_type != svt_usb_packet::TOKEN ||
        packet.get_pid_name_val() != svt_usb_packet::IN) return;
    exception = new();
    exception.xact = new();
    exception.error_kind = svt_usb_packet_exception::CRC_ERROR;
    exception.crc_error = svt_usb_packet_exception::CRC5_ERROR;
    if (packet.exception_list == null) packet.exception_list = new();
    packet.exception_list.add_exception(exception);
    corrupted_tokens++;
    `uvm_info("USB_SET_ADDR_CRC5", $sformatf("Corrupted CRC5 of Status IN token %0d of SET_ADDRESS(%02h) to %02h",
      corrupted_tokens, new_address, device_address), UVM_LOW)
  endfunction
endclass
