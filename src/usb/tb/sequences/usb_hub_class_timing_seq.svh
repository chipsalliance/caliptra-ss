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

// USB 2.0 9.2.6.4-5. Each measured transfer has either one IN data packet or no Data stage.
class usb_hub_class_timer extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_hub_class_timer)

  bit [6:0] address;
  bit high_speed;
  bit read_request;
  bit setup_seen;
  bit status_out;
  bit status_in;
  realtime setup_end, data_end, status_end;

  function new(string name = "usb_hub_class_timer");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    case (pkt.get_pid_name_val())
      svt_usb_packet::SETUP: begin
        if (setup_seen || pkt.device_address != address || pkt.ept_num != 0)
          `uvm_fatal("USB_CLASS_TIME", "Unexpected SETUP during timed hub request")
        setup_seen = 1;
      end
      svt_usb_packet::DATA0: begin
        if (setup_seen && pkt.get_payload_byte_count() == 8) setup_end = $realtime;
      end
      svt_usb_packet::OUT: status_out = read_request && data_end > 0 && pkt.device_address == address && pkt.ept_num == 0;
      svt_usb_packet::ACK: if (status_in) status_end = $realtime;
      default: ;
    endcase
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (pkt.get_pid_name_val() == svt_usb_packet::DATA1) begin
      if (setup_end == 0 || pkt.get_payload_byte_count() != (read_request ? 4 : 0))
        `uvm_fatal("USB_CLASS_TIME", "Unexpected hub response payload or missing SETUP")
      if (read_request) data_end = $realtime;
      else status_in = 1;
    end else if (status_out && (pkt.get_pid_name_val() == svt_usb_packet::ACK ||
                                (high_speed && pkt.get_pid_name_val() == svt_usb_packet::NYET))) begin
      status_end = $realtime;
    end
  endfunction

  function void check(string label);
    realtime status_start = read_request ? data_end : setup_end;
    if (setup_end == 0 || (read_request && (data_end <= setup_end || data_end - setup_end > 500ms)) ||
        status_end <= status_start || status_end - status_start > 50ms)
      `uvm_fatal("USB_CLASS_TIME", $sformatf("%s missing or late response: setup=%0t data=%0t status=%0t", label, setup_end, data_end, status_end))
    `uvm_info("USB_CLASS_TIME", $sformatf("%s first_data=%0t status=%0t", label, read_request ? data_end - setup_end : 0, status_end - status_start), UVM_LOW)
  endfunction
endclass

class usb_hub_class_timing_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_class_timing_seq)

  // USB 2.0 9.2.6.4: first data within 500 ms of SETUP, status within 50 ms. The transfer
  // watchdog must allow both, so that usb_hub_class_timer, not the watchdog, judges a late hub.
  localparam time TIMED_TRANSFER_LIMIT = 500ms + 50ms;

  covergroup timing_cg with function sample(bit hs, int port, bit read_request);
    cp_speed: coverpoint hs;
    cp_target: coverpoint port { bins hub = {0}; bins ports[] = {1, 2}; }
    cp_read: coverpoint read_request;
    timed_requests: cross cp_speed, cp_target, cp_read;
  endgroup

  function new(string name = "usb_hub_class_timing_seq");
    super.new(name);
    timing_cg = new();
  endfunction

  task timed_request(int port, bit read_request);
    usb_hub_class_timer timer = usb_hub_class_timer::type_id::create("timer");
    byte unsigned expected[$];
    bit hs = topology.speed == USB_SPEED_HIGH;
    string label = $sformatf("%s_target%0d", read_request ? "GET_STATUS" : "CLEAR_FEATURE", port);
    timer.address = topology.device_address;
    timer.high_speed = hs;
    timer.read_request = read_request;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, timer);
    if (read_request) begin
      expected = '{0, 0, 0, 0};
      if (port != 0) begin
        expected[0] = 8'h03;
        expected[1] = hs ? 8'h05 : 8'h01;
      end
      hub_control(port == 0 ? 8'ha0 : 8'ha3, 0, 0, port, 4, topology.device_address, label, expected);
    end else begin
      // Clear C_HUB_LOCAL_POWER on the hub, C_PORT_RESET on each port.
      hub_control(port == 0 ? 8'h20 : 8'h23, 1, port == 0 ? 0 : 20, port, 0, topology.device_address, label, expected);
    end
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, timer);
    timer.check(label);
    timing_cg.sample(hs, port, read_request);
  endtask

  virtual task body();
    completed = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = TIMED_TRANSFER_LIMIT + topology.control_transfer_timeout;
    resolve_host_context(1);
    for (int port = 0; port <= 2; port++) begin
      timed_request(port, 0);
      timed_request(port, 1);
    end
    completed = validated_transfer_count == 6;
  endtask
endclass
