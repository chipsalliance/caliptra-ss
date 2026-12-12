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
//
// Wire-level transaction recorder on the host link monitor. Each IN, OUT,
// SETUP or PING token opens one record; the DATA packet and handshake that
// follow are attached to it. Scenarios use the records to check data-toggle
// PIDs (USB 2.0 8.6) and to prove that transactions to two devices were
// interleaved on the bus. Native VIP data_toggle_check stays active; this
// recorder only adds the scenario-specific expectations.
class usb_toggle_record extends uvm_object;
  `uvm_object_utils(usb_toggle_record)

  realtime token_time;
  svt_usb_packet::pid_name_enum token_pid;
  bit [6:0] device_address;
  bit [3:0] endpoint_number;
  bit has_data;
  svt_usb_packet::pid_name_enum data_pid;
  int unsigned data_bytes;
  bit data_crc_error;
  bit has_handshake;
  svt_usb_packet::pid_name_enum handshake_pid;

  function new(string name = "usb_toggle_record");
    super.new(name);
  endfunction

  function string convert2string();
    return $sformatf("t=%0t %s addr=%0d ep=%0d data=%s bytes=%0d hs=%s",
                     token_time, token_pid.name(), device_address, endpoint_number,
                     has_data ? data_pid.name() : "-", data_bytes,
                     has_handshake ? handshake_pid.name() : "-");
  endfunction
endclass

class usb_toggle_recorder extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_toggle_recorder)

  usb_toggle_record records[$];
  protected usb_toggle_record open_record;

  function new(string name = "usb_toggle_recorder");
    super.new(name);
  endfunction

  // Index of the next record; pass it as "since" to the query functions.
  function int unsigned mark();
    return records.size();
  endfunction

  protected function void capture(svt_usb_packet packet, bit host_tx);
    svt_usb_packet::pid_name_enum pid;

    if (packet == null) begin
      `uvm_fatal("USB_TOGGLE_REC", "Missing native wire packet")
    end
    pid = packet.get_pid_name_val();
    // PING is a Special PID (USB 2.0 Table 8-1); SVT reports it as SPECIAL.
    if (packet.pid_type == svt_usb_packet::TOKEN ||
        (packet.pid_type == svt_usb_packet::SPECIAL && pid == svt_usb_packet::PING)) begin
      if (!host_tx || !(pid inside {svt_usb_packet::IN, svt_usb_packet::OUT, svt_usb_packet::SETUP, svt_usb_packet::PING})) begin
        return;
      end
      open_record = usb_toggle_record::type_id::create("record");
      open_record.token_time = $realtime;
      open_record.token_pid = pid;
      open_record.device_address = packet.device_address;
      open_record.endpoint_number = packet.ept_num;
      records.push_back(open_record);
      return;
    end
    if (open_record == null) begin
      return;
    end
    if (packet.pid_type == svt_usb_packet::DATA && !open_record.has_data && !open_record.has_handshake) begin
      open_record.has_data = 1'b1;
      open_record.data_pid = pid;
      open_record.data_bytes = packet.get_payload_byte_count();
      open_record.data_crc_error = packet.crc_error_detected();
    end else if (packet.pid_type == svt_usb_packet::HANDSHAKE && !open_record.has_handshake) begin
      open_record.has_handshake = 1'b1;
      open_record.handshake_pid = pid;
      open_record = null;
    end
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    capture(pkt, 1'b1);
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    capture(pkt, 1'b0);
  endfunction

  // Records since a mark that carried data for one device endpoint and token.
  function void data_records(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                             svt_usb_packet::pid_name_enum token, ref usb_toggle_record found[$]);
    found.delete();
    for (int unsigned index = since; index < records.size(); index++) begin
      if (records[index].device_address == address && records[index].endpoint_number == endpoint &&
          records[index].token_pid == token && records[index].has_data) begin
        found.push_back(records[index]);
      end
    end
  endfunction

  // Records since a mark for one device endpoint and token, with or without data.
  function void token_records(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                              svt_usb_packet::pid_name_enum token, ref usb_toggle_record found[$]);
    found.delete();
    for (int unsigned index = since; index < records.size(); index++) begin
      if (records[index].device_address == address && records[index].endpoint_number == endpoint &&
          records[index].token_pid == token) begin
        found.push_back(records[index]);
      end
    end
  endfunction

  // Count bus switches between two device addresses on successful data
  // transactions (DATA packet plus ACK or NYET) since a mark. NAKed polls and
  // retries are ignored, so two or more switches mean at least one A-B-A
  // interleave of useful endpoint traffic.
  function int unsigned address_switches(int unsigned since, bit [6:0] address_a, bit [6:0] address_b);
    int unsigned switches;
    int last_address;

    switches = 0;
    last_address = -1;
    for (int unsigned index = since; index < records.size(); index++) begin
      if (!(records[index].token_pid inside {svt_usb_packet::IN, svt_usb_packet::OUT})) begin
        continue;
      end
      if (!(records[index].device_address inside {address_a, address_b})) begin
        continue;
      end
      if (!records[index].has_data || !records[index].has_handshake ||
          !(records[index].handshake_pid inside {svt_usb_packet::ACK, svt_usb_packet::NYET})) begin
        continue;
      end
      if (last_address >= 0 && last_address != records[index].device_address) begin
        switches++;
      end
      last_address = records[index].device_address;
    end
    return switches;
  endfunction

  // Time window of the successful data transactions (DATA packet plus ACK or
  // NYET) for one device endpoint and token since a mark. count is zero when
  // there were none.
  function void data_window(int unsigned since, bit [6:0] address, bit [3:0] endpoint,
                            svt_usb_packet::pid_name_enum token, output realtime first,
                            output realtime last, output int unsigned count);
    first = 0;
    last = 0;
    count = 0;
    for (int unsigned index = since; index < records.size(); index++) begin
      if (records[index].device_address != address || records[index].endpoint_number != endpoint ||
          records[index].token_pid != token || !records[index].has_data || !records[index].has_handshake ||
          !(records[index].handshake_pid inside {svt_usb_packet::ACK, svt_usb_packet::NYET})) begin
        continue;
      end
      if (count == 0) begin
        first = records[index].token_time;
      end
      last = records[index].token_time;
      count++;
    end
  endfunction

  // True when a NAK handshake was recorded for the endpoint since a mark.
  function bit nak_recorded(int unsigned since, bit [6:0] address, bit [3:0] endpoint, svt_usb_packet::pid_name_enum token);
    for (int unsigned index = since; index < records.size(); index++) begin
      if (records[index].device_address == address && records[index].endpoint_number == endpoint &&
          records[index].token_pid == token && records[index].has_handshake &&
          records[index].handshake_pid == svt_usb_packet::NAK) begin
        return 1'b1;
      end
    end
    return 1'b0;
  endfunction
endclass
