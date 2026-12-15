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

// Check the actual host traffic, including retries, until resume recovery ends.
class usb_hub_suspend_token_checker extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_hub_suspend_token_checker)

  bit [6:0] quiet_address;
  bit [6:0] peer_address;
  bit peer_setup;
  int unsigned sof_count;

  function new(string name = "usb_hub_suspend_token_checker");
    super.new(name);
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    case (pkt.get_pid_name_val())
      svt_usb_packet::SOF: sof_count++;
      svt_usb_packet::SETUP, svt_usb_packet::IN, svt_usb_packet::OUT, svt_usb_packet::PING: begin
        if (pkt.device_address == quiet_address)
          `uvm_fatal("USB_SUSPEND_HOST", $sformatf("Premature %s to address %0d", pkt.get_pid_name_val().name(), quiet_address))
        if (pkt.device_address == peer_address && pkt.get_pid_name_val() == svt_usb_packet::SETUP) peer_setup = 1;
      end
      default: ;
    endcase
  endfunction
endclass

// chipsalliance/usb2#182: keep port 1 quiescent until the host resumes it.
class usb_hub_port_suspend_host_limitation_seq extends usb_hub_port_power_host_limitation_seq;
  `uvm_object_utils(usb_hub_port_suspend_host_limitation_seq)

  localparam bit [15:0] C_PORT_SUSPEND = 16'd18;
  typedef enum {SUSPENDED, PEER_CONFIGURED, RESUMED, RECOVERED, BOTH_ACTIVE} phase_e;
  covergroup suspend_host_cg with function sample(bit hs, phase_e phase);
    cp_speed: coverpoint hs;
    cp_phase: coverpoint phase;
    host_resume: cross cp_speed, cp_phase;
  endgroup

  function new(string name = "usb_hub_port_suspend_host_limitation_seq");
    super.new(name);
    suspend_host_cg = new();
  endfunction

  virtual task body();
    usb_hub_suspend_token_checker monitor;
    bit hs;
    bit [15:0] status, change;
    int unsigned sof_before;
    realtime deadline;

    completed = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    hs = topology.speed == USB_SPEED_HIGH;
    check_port(1, "BEFORE_SUSPEND", 1, 1, 0, 0);
    check_child(0, "DEV0_BEFORE_SUSPEND");
    check_child(1, "DEV1_BEFORE_SUSPEND");
    monitor = usb_hub_suspend_token_checker::type_id::create("monitor");
    monitor.quiet_address = topology.init_device_address(0);
    monitor.peer_address = topology.init_device_address(1);
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, monitor);

    set_port_feature(1, PORT_SUSPEND, "SUSPEND_PORT1");
    check_port(1, "PORT1_SUSPENDED", 1, 1, 1, 0);
    suspend_host_cg.sample(hs, SUSPENDED);
    check_child(1, "DEV1_WHILE_PORT1_SUSPENDED");
    check_port(2, "PEER_WHILE_SUSPENDED", 1, 1, 0, 0);
    check_port(1, "STILL_SUSPENDED", 1, 1, 1, 0);
    if (!monitor.peer_setup) `uvm_fatal("USB_SUSPEND_HOST", "Missing peer SETUP while port 1 was suspended")
    suspend_host_cg.sample(hs, PEER_CONFIGURED);

    clear_port_feature(1, PORT_SUSPEND, "RESUME_PORT1");
    deadline = $realtime + 30ms;
    do begin
      read_port(1, "RESUME_STATUS", status, change);
      if (status[2] == 0 && change[2] == 1) break;
      if ($realtime >= deadline) `uvm_fatal("USB_SUSPEND_HOST", "Port 1 did not complete resume")
      #100us;
    end while (1);
    if (status[1:0] != 2'b11 || status[4] || change[1] || change[4])
      `uvm_fatal("USB_SUSPEND_HOST", "Port lost connection or enable, or reset during resume")
    suspend_host_cg.sample(hs, RESUMED);
    clear_port_feature(1, C_PORT_SUSPEND, "CLEAR_RESUME_CHANGE");
    check_port(1, "RESUME_CHANGE_CLEARED", 1, 1, 0, 0);

    // USB 2.0 7.1.7.7: allow the full recovery interval on the affected segment.
    sof_before = monitor.sof_count;
    #10ms;
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, monitor);
    if (monitor.sof_count == sof_before) `uvm_fatal("USB_SUSPEND_HOST", "No SOF during resume recovery")
    suspend_host_cg.sample(hs, RECOVERED);
    check_child(0, "DEV0_AFTER_RESUME");
    check_child(1, "DEV1_AFTER_RESUME");
    suspend_host_cg.sample(hs, BOTH_ACTIVE);
    completed = 1;
    `uvm_info("USB_SUSPEND_HOST", "DEV0 quiet through recovery; DEV1 served during suspend; both remained configured", UVM_LOW)
  endtask
endclass
