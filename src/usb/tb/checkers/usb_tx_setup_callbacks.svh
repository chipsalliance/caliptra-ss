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

class usb_tx_setup_protocol_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_tx_setup_protocol_callback)
  svt_usb_transfer original;
  svt_usb_packet::pid_name_enum token_pid;
  bit target_token;
  bit skip_no_ack;
  bit timeout_response_armed;
  bit replacement_seen;
  bit status_before_replacement;
  int unsigned setup_tokens;
  int unsigned data_tokens;
  int unsigned data_packets;
  int unsigned data_bytes;
  int unsigned host_acks;

  function new(string name = "usb_tx_setup_protocol_callback");
    super.new(name);
  endfunction

  function void tx_setup_capture_packet(svt_usb_packet packet, bit host_tx);
    svt_usb_packet::pid_name_enum pid;
    if (original == null || replacement_seen) return;
    if (packet == null)
      `uvm_fatal("TX_SETUP_NO_ACK", "Missing native wire packet")
    pid = packet.get_pid_name_val();
    if (host_tx && packet.pid_type == svt_usb_packet::TOKEN) begin
      if (pid == svt_usb_packet::SOF) return;
      target_token = packet.device_address == original.device_address &&
                     packet.ept_num == original.endpoint_number;
      token_pid = pid;
      if (!target_token) return;
      if (pid == svt_usb_packet::SETUP) begin
        setup_tokens++;
        if (setup_tokens == 2) replacement_seen = 1;
      end else if (pid == svt_usb_packet::IN) data_tokens++;
      else if (pid == svt_usb_packet::OUT && data_packets != 0)
        status_before_replacement = 1;
      return;
    end
    if (!target_token || token_pid != svt_usb_packet::IN) return;
    if (packet.pid_type == svt_usb_packet::DATA) begin
      // USB 2.0 8.5.3: the first CONTROL DATA packet after SETUP is DATA1.
      if (host_tx || pid != svt_usb_packet::DATA1 || packet.crc_error_detected() ||
          packet.get_payload_byte_count() == 0 ||
          packet.get_payload_byte_count() > original.setup_data_w_length)
        `uvm_fatal("TX_SETUP_NO_ACK", "Original IN lacks valid nonempty DATA1")
      data_packets++;
      data_bytes = packet.get_payload_byte_count();
      `uvm_info("TX_SETUP_OLD_DATA", $sformatf(
        "Original DATA1 received: packets=%0d bytes=%0d",data_packets,data_bytes), UVM_NONE)
    end else if (host_tx && packet.pid_type == svt_usb_packet::HANDSHAKE &&
                 pid == svt_usb_packet::ACK) host_acks++;
  endfunction

  virtual function void randomized_transaction(svt_usb_protocol component,
      svt_usb_transfer transfer, int transaction_ix,
      svt_usb_types::protocol_randomization_point_enum rand_point);
    svt_usb_transaction transaction;
    if (original == null || transfer != original ||
        rand_point != svt_usb_types::PROTOCOL_GEN_20_TRANSACTION_HOST_RESPONSE)
      return;
    if (transaction_ix < 0 || transaction_ix >= transfer.implementation.size() ||
        !$cast(transaction,transfer.implementation[transaction_ix]) || transaction == null)
      `uvm_fatal("TX_SETUP_NO_ACK", "Invalid selected native response transaction")
    if (transaction.get_xact_type_val() != svt_usb_types::IN_TRANSACTION) return;
    // USB 2.0 8.7.2: no ACK leaves this DATA transaction unacknowledged.
    transaction.host_response = skip_no_ack ?
      svt_usb_transaction::HOST_NORMAL_RESPONSE : svt_usb_transaction::HOST_TIMEOUT_RESPONSE;
    timeout_response_armed = !skip_no_ack;
  endfunction

  function void tx_setup_check_retirement();
    if (original == null || data_tokens == 0 || data_packets != 1 ||
        !timeout_response_armed || host_acks != 0 || !replacement_seen ||
        status_before_replacement)
      `uvm_error("TX_SETUP_NO_ACK",
        "Required original DATA, omitted ACK and replacement SETUP without old STATUS not observed")
    `uvm_info("TX_SETUP_ACK_RESULT", $sformatf(
      "DATA_packets=%0d bytes=%0d host_ACKs=%0d no_ACK_armed=%b replacement_SETUP=%b old_STATUS=%b",
      data_packets,data_bytes,host_acks,timeout_response_armed,
      replacement_seen,status_before_replacement), UVM_NONE)
    original = null;
  endfunction
endclass

class usb_tx_setup_packet_callback extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_tx_setup_packet_callback)
  usb_tx_setup_protocol_callback control;

  function new(string name = "usb_tx_setup_packet_callback");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    if (control == null) `uvm_fatal("TX_SETUP_NO_ACK", "Missing wire observer control")
    control.tx_setup_capture_packet(pkt,1);
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    if (control == null) `uvm_fatal("TX_SETUP_NO_ACK", "Missing wire observer control")
    control.tx_setup_capture_packet(pkt,0);
  endfunction
endclass
