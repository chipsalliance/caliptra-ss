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

class usb_ocp_ep0_retry_packet_callback extends svt_usb_link_monitor_callback;
  `uvm_object_utils(usb_ocp_ep0_retry_packet_callback)
  usb_ocp_ep0_retry_control control;
  // USB 2.0 8.4.3: HS SOF interval is 125 us +/- 62.5 ns.
  localparam realtime SOF_PERIOD = 125us;
  localparam realtime SOF_TOLERANCE = 62.5ns;
  localparam time SOF_OBSERVATION_TIMEOUT = 1us;
  bit checking_sof;
  bit stopped;
  int unsigned sof_count;
  realtime last_sof_at;
  realtime max_sof_gap;
  realtime tx_started_at;
  svt_usb_packet tx_packet;

  function new(string name = "usb_ocp_ep0_retry_packet_callback");
    super.new(name);
  endfunction

  function void ocp_check_sof_deadline();
    if (checking_sof && $realtime-last_sof_at > SOF_PERIOD+SOF_TOLERANCE)
      `uvm_fatal("OCP_EP0_RETRY_SOF", $sformatf(
        "Missing transmitted HS SOF: last/enable=%0t now=%0t count=%0d",
        last_sof_at,$realtime,sof_count))
  endfunction

  function void ocp_check_sof_window(bit on);
    if (on) begin
      if (checking_sof || stopped)
        `uvm_fatal("OCP_EP0_RETRY_SOF", "Invalid SOF checker start")
      sof_count = 0;
      max_sof_gap = 0;
      last_sof_at = $realtime;
      checking_sof = 1;
    end else begin
      ocp_check_sof_deadline();
      if (!checking_sof || sof_count < 2)
        `uvm_fatal("OCP_EP0_RETRY_SOF", "Missing mandatory transmitted SOF cadence evidence")
      checking_sof = 0;
      `uvm_info("OCP_EP0_RETRY_SOF", $sformatf(
        "Transmitted HS SOF cadence passed: count=%0d max_gap=%0t",
        sof_count,max_sof_gap), UVM_NONE)
    end
  endfunction

  task ocp_wait_check_sof_deadline();
    // PID is classified at EOP. A packet already starting in the legal SOP
    // window gets a bounded observation wait, not extra SOF interval tolerance.
    if (checking_sof && tx_packet != null &&
        $realtime-last_sof_at > SOF_PERIOD+SOF_TOLERANCE &&
        tx_started_at >= last_sof_at+SOF_PERIOD-SOF_TOLERANCE &&
        tx_started_at <= last_sof_at+SOF_PERIOD+SOF_TOLERANCE) begin
      fork
        begin
          fork
            begin wait (tx_packet == null || !checking_sof || stopped); end
            begin #(SOF_OBSERVATION_TIMEOUT); end
          join_any
          disable fork;
        end
      join
    end
    ocp_check_sof_deadline();
  endtask

  task ocp_poll_check_sof();
    realtime delay_to_deadline;
    while (!stopped) begin
      wait (checking_sof || stopped);
      if (stopped) break;
      ocp_check_sof_deadline();
      delay_to_deadline = last_sof_at+SOF_PERIOD+SOF_TOLERANCE-$realtime+1ps;
      fork
        begin #(delay_to_deadline); end
        begin wait (!checking_sof || stopped); end
      join_any
      disable fork;
      ocp_wait_check_sof_deadline();
    end
  endtask

  virtual function void usb_20_tx_packet_started(svt_usb_link_monitor link_mon,
                                                 svt_usb_packet pkt);
    if (pkt == null || tx_packet != null)
      `uvm_fatal("OCP_EP0_RETRY_SOF", "Invalid transmitted-packet start observation")
    tx_packet = pkt;
    tx_started_at = $realtime;
  endfunction

  virtual function void usb_20_tx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    realtime gap;
    if (control == null) `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Missing retry wire observer")
    if (pkt == null || pkt != tx_packet)
      `uvm_fatal("OCP_EP0_RETRY_SOF", "Missing matching transmitted-packet start")
    // Classify at EOP, but measure SOP; bit stuffing changes packet duration.
    if (checking_sof && pkt.get_pid_name_val() == svt_usb_packet::SOF) begin
      if (sof_count != 0) begin
        gap = tx_started_at-last_sof_at;
        if (gap < SOF_PERIOD-SOF_TOLERANCE || gap > SOF_PERIOD+SOF_TOLERANCE)
          `uvm_fatal("OCP_EP0_RETRY_SOF", $sformatf(
            "Invalid transmitted HS SOF interval=%0t count=%0d",gap,sof_count))
        if (gap > max_sof_gap) max_sof_gap = gap;
      end
      last_sof_at = tx_started_at;
      sof_count++;
    end
    tx_packet = null;
    control.ocp_capture_packet(pkt,1);
  endfunction

  virtual function void usb_20_rx_packet_ended(svt_usb_link_monitor link_mon,
                                               svt_usb_packet pkt);
    if (control == null) `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Missing retry wire observer")
    control.ocp_capture_packet(pkt,0);
  endfunction
endclass
