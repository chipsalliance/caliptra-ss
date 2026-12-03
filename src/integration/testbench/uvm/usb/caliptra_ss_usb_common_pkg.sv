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

package caliptra_ss_usb_common_pkg;

import svt_uvm_pkg::*;
import svt_usb_uvm_pkg::*;

// Consumers outside caliptra_ss_usb_test_pkg must import this package
// directly; SystemVerilog wildcard imports are not re-exported.

// Confirm that a host-to-device transfer delivered the complete requested DATA
// stage. This does not by itself declare the complete control transfer
// successful; protocol-specific code may use it when DATA-stage side effects
// precede status-stage completion.
function automatic bit caliptra_ss_usb_out_payload_complete(
    input svt_usb_transfer transfer);

    int start_index;
    int end_index;

    if ((transfer == null) ||
        (transfer.setup_data_bmrequesttype_dir !=
            svt_usb_types::HOST_TO_DEVICE) ||
        (transfer.status != svt_sequence_item::ACCEPT) ||
        (transfer.payload == null)) begin
        return 1'b0;
    end

    start_index = transfer.payload_start_ix;
    end_index = transfer.payload_end_ix;
    if ((start_index < 0) || (end_index < start_index) ||
        (end_index > transfer.payload.data.size())) begin
        return 1'b0;
    end
    return (end_index - start_index) >= transfer.setup_data_w_length;
endfunction

// Synopsys USB VIP svt_usb_transfer::results_status bit 5 records that a
// host-side transfer finished due to a zero-length data packet. That is a
// successful USB transfer termination, not an error. All other result bits
// remain error conditions for these USB 2.0 control-transfer tests.
function automatic bit caliptra_ss_usb_xfer_successful(
    input svt_usb_transfer transfer);

    if ((transfer == null) ||
        (transfer.status != svt_sequence_item::ACCEPT)) begin
        return 1'b0;
    end

    return (transfer.results_status == '0) ||
           (transfer.results_status == (1 << 5));
endfunction

// -----------------------------------------------------------------------------
// Core clock frequency scaling
//
// caliptra_ss_top_tb runs USB tests at a randomly selected cptra_ss_clk_i
// frequency (see the "[CLK_FREQ]" banner in sim.log). The firmware and the
// testbench timeouts that wait on firmware progress were sized at
// CALIPTRA_SS_USB_CLK_REF_MHZ. caliptra_ss_usb_base_test records the running
// frequency in build_phase; wrap such timeouts in caliptra_ss_usb_scale_time()
// so they stretch at slower clocks. They are never shortened. The argument
// and result use the caller's time unit, e.g. #(caliptra_ss_usb_scale_time(100us)).
// For poll loops bounded by a poll count, scale the count with
// caliptra_ss_usb_scale_count() so the whole window (polls plus transfers)
// stretches, not just the delay between polls.
// The frequency is a build_phase snapshot of the boot clock: a run-time LCC
// clock switch does not rescale (no USB test switches the clock).
// -----------------------------------------------------------------------------
localparam int unsigned CALIPTRA_SS_USB_CLK_REF_MHZ = 400;

// 0 until caliptra_ss_usb_base_test::build_phase sets it.
int unsigned caliptra_ss_usb_core_clk_freq_mhz = 0;

function automatic real caliptra_ss_usb_clk_time_scale();
    if ((caliptra_ss_usb_core_clk_freq_mhz == 0) ||
        (caliptra_ss_usb_core_clk_freq_mhz >= CALIPTRA_SS_USB_CLK_REF_MHZ)) begin
        return 1.0;
    end
    return real'(CALIPTRA_SS_USB_CLK_REF_MHZ) / real'(caliptra_ss_usb_core_clk_freq_mhz);
endfunction

function automatic time caliptra_ss_usb_scale_time(input time t);
    return time'(real'(t) * caliptra_ss_usb_clk_time_scale());
endfunction

function automatic int unsigned caliptra_ss_usb_scale_count(input int unsigned n);
    return int'($ceil(real'(n) * caliptra_ss_usb_clk_time_scale()));
endfunction

endpackage
