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

// USB 2.0 8.3.5.2: the same data field must have the same CRC under either PID.
class usb_in_crc16_seq extends usb_zlp_seq;
  `uvm_object_utils(usb_in_crc16_seq)

  localparam bit [7:0] BASE = 8'hff;
  svt_usb_agent host_agent;

  covergroup in_crc_cg with function sample(bit hs, int bytes, bit data1);
    cp_speed: coverpoint hs;
    cp_length: coverpoint bytes {
      bins short_lengths[] = {[0:4]};
      bins last_short = {63, 511};
      bins full = {64, 512};
    }
    cp_pid: coverpoint data1;
    packet_crc: cross cp_speed, cp_length, cp_pid;
  endgroup

  function new(string name = "usb_in_crc16_seq");
    super.new(name);
    in_crc_cg = new();
  endfunction

  // Reflect 0x8005 for LSb-first bytes and the SVT packet's CRC representation.
  function bit [15:0] expected_crc(int bytes);
    bit [15:0] crc = 16'hffff;
    for (int i = 0; i < bytes; i++) begin
      crc ^= 8'(BASE + i);
      repeat (8) crc = (crc >> 1) ^ (crc[0] ? 16'ha001 : 16'h0000);
    end
    return ~crc;
  endfunction

  task check_data(int bytes, bit data1);
    uvm_object item;
    svt_usb_packet pkt;
    bit [15:0] expected;
    do begin
      host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(item);
      if (!$cast(pkt, item) || pkt == null) `uvm_fatal("USB_IN_CRC", "Missing SVT RX packet")
    end while (pkt.pid_type != svt_usb_packet::DATA);
    if (pkt.get_pid_name_val() !== (data1 ? svt_usb_packet::DATA1 : svt_usb_packet::DATA0) ||
        pkt.get_payload_byte_count() != bytes)
      `uvm_fatal("USB_IN_CRC", $sformatf("Expected DATA%0b with %0d bytes, got %s with %0d", data1, bytes, pkt.get_pid_name_val().name(), pkt.get_payload_byte_count()))
    expected = expected_crc(bytes);
    if (pkt.get_crc16_val(1) !== expected || pkt.crc16_error_detected(0) !== 1'b0)
      `uvm_fatal("USB_IN_CRC", $sformatf("DATA%0b bytes=%0d CRC16=%04h expected=%04h", data1, bytes, pkt.get_crc16_val(1), expected))
  endtask

  virtual task body();
    usb_bulk_in_host_seq host;
    usb_ep_entry_t armed;
    int lengths[7];

    completed = 0;
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.prot == null)
      `uvm_fatal("USB_IN_CRC", "Missing SVT host protocol monitor")
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    lengths = '{1, 2, 3, 4, ep1_in.max_packet_size - 1, ep1_in.max_packet_size, 0};
    check_buffer_clear_of_endpoint_list("CRC IN", IN_BUFFER, ep1_in.max_packet_size);
    clear_endpoint_interrupt(ep1_in);
    foreach (lengths[i]) begin
      int bytes = lengths[i];
      fill_pattern(IN_BUFFER, bytes, BASE);
      for (int pid = 0; pid < 2; pid++) begin
        host = usb_bulk_in_host_seq::type_id::create("bulk_in");
        host.target_endpoint = ep1_in;
        host.device_address = p_sequencer.cfg.init_device_address(0);
        host.payload_base = BASE;
        host.payload_byte_count = bytes;
        host.allow_zero_length = bytes == 0;
        host.expect_zero_length_termination = bytes == 0;
        host.exact_count_no_zlp = bytes == ep1_in.max_packet_size;
        host.transfer_label = $sformatf("CRC_DATA%0d_%0d", pid, bytes);
        arm_endpoint(ep1_in, bytes, IN_BUFFER, armed);
        fork
          host.start(p_sequencer.host_sequencer);
          check_data(bytes, pid);
        join
        check_retired(ep1_in, armed, 0, bytes, host.transfer_label);
        in_crc_cg.sample(p_sequencer.cfg.speed == USB_SPEED_HIGH, bytes, pid);
      end
    end
    `uvm_info("USB_IN_CRC", "Verified DATA0 and DATA1 CRC16 for all seven lengths", UVM_LOW)
    completed = 1;
  endtask
endclass
