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

`ifndef CALIPTRA_SS_USB_SOF_OBSERVER_CALLBACK_SV
`define CALIPTRA_SS_USB_SOF_OBSERVER_CALLBACK_SV

// =============================================================================
// Link-monitor callback that records the SOF packets the host VIP transmits,
// so a sequence can start a stimulus at the beginning of a (micro)frame.
//
// Why a sequence needs this. The VIP frame scheduler only issues a
// protocol-service transaction if it fits in what is left of the current
// (micro)frame; otherwise it holds it for the next one. A sequence that turns
// SOF generation off and then queues a transaction late in a (micro)frame
// therefore never sees that transaction on the wire, because the next
// (micro)frame never starts. Queuing it right after an SOF gives it a whole
// (micro)frame.
//
// Used by caliptra_ss_usb_{hs,fs}_dev_lpm_l1_sequence and
// caliptra_ss_usb_err_inject_base_sequence through wait_for_next_host_sof(),
// which installs an observer only for the duration of the wait. The
// error-injection base sequence's no-SOF mode also installs one directly, to
// count the SOFs sent until its recovery transfer ends (get_sof_count()).
//
// The VIP is the host in this testbench, so a TX packet is host sourced. The
// SOF match is the same one caliptra_ss_usb_ocp_arbiter_packet_callback uses.
// =============================================================================

class caliptra_ss_usb_sof_observer_callback
    extends svt_usb_link_monitor_callback;

    `uvm_object_utils(caliptra_ss_usb_sof_observer_callback)

    protected int unsigned sof_count;
    protected realtime     last_sof_time;

    function new(string name = "caliptra_ss_usb_sof_observer_callback");
        super.new(name);
        sof_count     = 0;
        last_sof_time = 0;
    endfunction

    // End time of the most recent SOF seen by this observer; 0 if none.
    function realtime get_last_sof_time();
        return last_sof_time;
    endfunction

    // Number of SOFs seen since this observer was added to a link monitor.
    function int unsigned get_sof_count();
        return sof_count;
    endfunction

    // Blocks until the next SOF has been transmitted or timeout has elapsed.
    task wait_for_next_sof(input realtime timeout, output bit observed);
        int unsigned start_count;
        start_count = sof_count;
        fork begin
            fork
                wait (sof_count != start_count);
                #(timeout);
            join_any
            disable fork;
        end join
        observed = (sof_count != start_count);
    endtask

    // Installs a temporary observer on link_mon, waits for the next SOF the
    // host transmits (bounded by timeout), then removes the observer. On
    // return, observed says whether an SOF was seen and sof_time is its end
    // time.
    static task wait_for_next_host_sof(
        input  svt_usb_link_monitor link_mon,
        input  realtime             timeout,
        output bit                  observed,
        output realtime             sof_time);
        caliptra_ss_usb_sof_observer_callback cb;
        cb = caliptra_ss_usb_sof_observer_callback::type_id::create(
            "sof_observer_cb");
        uvm_callbacks#(svt_usb_link_monitor, svt_usb_link_monitor_callback)::add(
            link_mon, cb);
        cb.wait_for_next_sof(timeout, observed);
        uvm_callbacks#(svt_usb_link_monitor, svt_usb_link_monitor_callback)::delete(
            link_mon, cb);
        sof_time = cb.get_last_sof_time();
    endtask

    virtual function void usb_20_tx_packet_ended(
        svt_usb_link_monitor link_mon,
        svt_usb_packet       pkt);
        if ((pkt != null) && (pkt.pid_name === svt_usb_packet::SOF)) begin
            last_sof_time = $realtime;
            sof_count++;
        end
    endfunction

endclass

`endif // CALIPTRA_SS_USB_SOF_OBSERVER_CALLBACK_SV
