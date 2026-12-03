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

`ifndef CALIPTRA_SS_USB_ERR_RECOVERY_ACK_CATCHER_SVH
`define CALIPTRA_SS_USB_ERR_RECOVERY_ACK_CATCHER_SVH

// =============================================================================
// Accepts the host VIP's unexpected_response_check on the device's response to
// a recovery transfer that starts in the same microframe as a corrupted token
// (no SOF in between). Used only by the +usb_err_no_sof_before_recovery mode
// of caliptra_ss_usb_err_inject_base_sequence.
//
// USB 2.0 8.4.6, which the VIP check cites, keeps the device silent after a
// corrupted token only until the next token it decodes correctly. The recovery
// transfer's OUT token is that token, so the device's ACK to it is legal, and
// the VIP's own protocol layer accepts the transfer. The VIP still reports the
// ACK when no SOF was sent between the two tokens (seen at 60, 333 and
// 400 MHz); with an SOF in between it does not.
//
// Narrow on purpose: only this check ID, only while armed (the recovery
// transfer), and at most one report. Anything else is still an error.
// =============================================================================
class caliptra_ss_usb_err_recovery_ack_catcher extends uvm_report_catcher;
    bit          armed;
    int unsigned caught;
    string       label = "recovery transfer";

    function new(string name = "err_recovery_ack_catcher");
        super.new(name);
    endfunction

    virtual function action_e catch();
        if (armed && (caught == 0) &&
            (get_severity() == UVM_ERROR) &&
            (get_id() == {"register_fail:LINK 20 TIMING CHECKS:COMMON:",
                          "unexpected_response_check"})) begin
            caught++;
            `uvm_info("USB_ERR_RECOVERY_ACK",
                {"Accepted one VIP unexpected_response_check on the device's response to ",
                 label, ", which follows a corrupted token with no SOF in between ",
                 "(USB 2.0 8.4.6 allows the response). VIP message: ", get_message()},
                UVM_NONE)
            return CAUGHT;
        end
        return THROW;
    endfunction
endclass

`endif // CALIPTRA_SS_USB_ERR_RECOVERY_ACK_CATCHER_SVH

// File contains AI-generated response based on internal company sources
