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

class usb_hub_pid_checker extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_hub_pid_checker)

  bit [6:0] hub_address;
  bit high_speed;
  bit hub_token;
  bit [3:0] endpoint;
  bit [15:0] seen[2];
  int unsigned checked;

  // USB 2.0 Table 8-1, indexed by speed, endpoint and PID nibble.
  covergroup hub_pid_cg with function sample(bit hs, bit ep1, bit [3:0] pid);
    response: coverpoint {hs, ep1, pid} {
      bins fs_ep0[] = {6'h02, 6'h0b};
      bins fs_ep1[] = {6'h13, 6'h1b, 6'h1e};
      bins hs_ep0[] = {6'h22, 6'h26, 6'h2a, 6'h2b};
      bins hs_ep1[] = {6'h33, 6'h3b, 6'h3e};
    }
  endgroup

  function new(string name = "usb_hub_pid_checker");
    super.new(name);
    hub_pid_cg = new();
  endfunction

  // Responses have no address. Keep the preceding token through the host data phase.
  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (pkt.pid_type == svt_usb_packet::TOKEN || pkt.get_pid_name_val() == svt_usb_packet::PING) begin
      hub_token = pkt.get_pid_name_val() != svt_usb_packet::SOF && pkt.device_address == hub_address;
      endpoint = pkt.ept_num;
    end
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    svt_usb_packet::pid_name_enum pid;
    if (!hub_token) return;
    hub_token = 0;
    pid = pkt.get_pid_name_val();
    if (endpoint > 1 || pkt.get_pid_check_val() !== ~pid)
      `uvm_fatal("USB_HUB_PID", $sformatf("Hub EP%0d %s: PID=%h check=%h expected=%h", endpoint, pid.name(), pid, pkt.get_pid_check_val(), ~pid))
    seen[endpoint][pid] = 1;
    checked++;
    hub_pid_cg.sample(high_speed, endpoint[0], pid);
  endfunction

  function void check_responses();
    if (!seen[0][svt_usb_packet::ACK] || !seen[0][svt_usb_packet::DATA1] ||
        !seen[1][svt_usb_packet::DATA0] || !seen[1][svt_usb_packet::DATA1] || !seen[1][svt_usb_packet::STALL])
      `uvm_fatal("USB_HUB_PID", $sformatf("Missing hub response types: EP0=%04h EP1=%04h", seen[0], seen[1]))
    `uvm_info("USB_HUB_PID", $sformatf("Checked %0d hub PID complements: EP0=%04h EP1=%04h", checked, seen[0], seen[1]), UVM_LOW)
  endfunction
endclass

class usb_hub_pid_seq extends usb_hub_data_toggle_seq;
  `uvm_object_utils(usb_hub_pid_seq)

  function new(string name = "usb_hub_pid_seq");
    super.new(name);
  endfunction

  virtual task body();
    svt_usb_agent agent;
    usb_hub_pid_checker monitor;

    if (!$cast(agent, p_sequencer.host_sequencer.get_parent()) || agent.link_mon == null)
      `uvm_fatal("USB_HUB_PID", "Missing SVT host link monitor")
    monitor = usb_hub_pid_checker::type_id::create("monitor");
    monitor.hub_address = p_sequencer.cfg.device_address;
    monitor.high_speed = p_sequencer.cfg.speed == USB_SPEED_HIGH;
    uvm_callbacks#(svt_usb_link_monitor)::add(agent.link_mon, monitor);
    super.body();
    uvm_callbacks#(svt_usb_link_monitor)::delete(agent.link_mon, monitor);
    monitor.check_responses();
  endtask
endclass
