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

// Host protocol callback for one EP0 control read at a time:
// - records the payload size of every DATA packet the device returns to an IN
//   token, so the Data stage ending (short packet or zero-length packet) is observed;
// - records each device handshake as "<token>-><handshake>" (for example OUT->STALL)
//   so the stage of a STALL is known;
// - optionally invalidates the PID check of the host ACK for the first Data-stage
//   IN (native svt_usb_packet_exception), so the device does not see that ACK
//   (USB 2.0 8.6.4).
class usb_control_read_recorder_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_control_read_recorder_callback)
  bit armed;
  bit [6:0] device_address;
  bit lose_data_ack;
  bit ack_invalidated;
  int unsigned data_sizes[$];
  svt_usb_packet::pid_name_enum data_pids[$];
  typedef byte unsigned packet_bytes_t[$];
  packet_bytes_t data_bytes[$];
  int unsigned in_tokens;
  int unsigned out_tokens;
  string handshakes[$];
  protected bit last_token_in;
  protected string last_token;

  function new(string name = "usb_control_read_recorder_callback");
    super.new(name);
  endfunction

  function void arm(bit [6:0] address, bit lose_ack = 1'b0);
    device_address = address;
    lose_data_ack = lose_ack;
    ack_invalidated = 0;
    data_sizes.delete();
    data_pids.delete();
    data_bytes.delete();
    in_tokens = 0;
    out_tokens = 0;
    handshakes.delete();
    last_token_in = 0;
    last_token = "";
    armed = 1;
  endfunction

  function void disarm();
    armed = 0;
    lose_data_ack = 0;
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    svt_usb_packet_exception exception;
    svt_usb_packet::pid_name_enum pid;
    if (!armed || drop || packet == null) return;
    pid = packet.get_pid_name_val();
    if (pid inside {svt_usb_packet::SETUP, svt_usb_packet::IN, svt_usb_packet::OUT,
                                          svt_usb_packet::PING}) begin
      last_token = (packet.device_address === device_address && packet.ept_num === 0) ?
                   pid.name() : "";
    end
    if (packet.pid_type == svt_usb_packet::TOKEN && packet.get_pid_name_val() != svt_usb_packet::SOF) begin
      last_token_in = packet.get_pid_name_val() == svt_usb_packet::IN &&
                      packet.device_address === device_address && packet.ept_num === 0;
      if (last_token_in) in_tokens++;
      if (packet.get_pid_name_val() == svt_usb_packet::OUT && packet.device_address === device_address &&
          packet.ept_num === 0) out_tokens++;
      return;
    end
    if (!lose_data_ack || ack_invalidated || transfer == null || transaction == null) return;
    if (packet.pid_type != svt_usb_packet::HANDSHAKE || packet.get_pid_name_val() != svt_usb_packet::ACK ||
        transaction.get_xact_type_val() != svt_usb_types::IN_TRANSACTION ||
        transfer.xfer_type != svt_usb_transfer::CONTROL_TRANSFER || transfer.device_address !== device_address) return;
    exception = new("lost_data_ack");
    exception.cfg = packet.cfg;
    exception.xact = packet;
    exception.error_group = svt_usb_packet_exception::RANDOM_ERROR_GROUP;
    exception.error_kind = svt_usb_packet_exception::PID_CHECK_ERROR;
    exception.mask_or_value = 32'h1;
    exception.no_exception = 1'b0;
    exception.recognized = 1'b0;
    if (packet.exception_list == null) packet.exception_list = new("packet_exceptions");
    packet.exception_list.add_exception(exception);
    ack_invalidated = 1;
    `uvm_info("USB_CTRL_READ_REC", $sformatf("Invalidated the PID check of the host ACK for Data-stage IN to %02h", device_address), UVM_LOW)
  endfunction

  virtual function void post_usb_20_packet_in_port_get(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet, ref bit drop);
    svt_usb_packet::pid_name_enum pid;
    if (!armed || packet == null) return;
    pid = packet.get_pid_name_val();
    if (packet.pid_type == svt_usb_packet::HANDSHAKE && last_token != "") begin
      handshakes.push_back({last_token, "->", pid.name()});
    end
    if (!last_token_in) return;
    if (packet.pid_type == svt_usb_packet::DATA) begin
      packet_bytes_t bytes;
      data_sizes.push_back(packet.get_payload_byte_count());
      data_pids.push_back(pid);
      for (int unsigned i = 0; i < packet.get_payload_byte_count(); i++) begin
        bytes.push_back(packet.payload.get_byte_val(packet.payload_offset + i));
      end
      data_bytes.push_back(bytes);
    end
  endfunction
endclass
