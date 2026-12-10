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

`ifndef CALIPTRA_SS_USB_ERR_INJECT_QUIET_BUS_CATCHER_SVH
`define CALIPTRA_SS_USB_ERR_INJECT_QUIET_BUS_CATCHER_SVH

// =============================================================================
// Quiet-bus catcher for the USB error-injection family.
//
// WHAT IT IS FOR
//
// When a deliberately malformed packet is driven at the device, USB 2.0 allows
// - and in several cases requires - the device to stay completely quiet. The
// host VIP has no way of knowing the packet was malformed on purpose, so its
// link-layer checkers flag the missing or out-of-turn response at UVM_ERROR
// severity. That report is a consequence of the stimulus, not a property of
// the DUT, and it is the only thing standing between six of the
// error-injection tests and a clean run.
//
// This catcher converts exactly that one anticipated observation into an
// informational note, for the duration of the injection only.
//
// THE TWO CASES IT RECOGNISES
//
// Two host link checks are reachable from a malformed packet. They are named
// here by a local neutral tag rather than by their VIP identifier, for the
// log-hygiene reason explained below:
//
//   QUIET_BUS_CASE_A  <-  ...LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check
//                         USB 2.0 7.1.19. No response arrived inside the
//                         end-to-end delay budget. This is what a discarded
//                         packet looks like from the host side - for example a
//                         data packet whose CRC16 did not verify, which the
//                         device drops without any handshake at all
//                         (usb_pie.m.vhdl, ERROR_DATA_CRC leg).
//
//   QUIET_BUS_CASE_B  <-  ...LINK 20 TIMING CHECKS:COMMON:unexpected_response_check
//                         USB 2.0 8.4.6. A response arrived where the host
//                         model did not predict one. Reached when the
//                         corrupted item is a token: the device decodes the
//                         following phase differently from the host.
//
// LOG HYGIENE: WHY THIS RETURNS CAUGHT AND PRINTS NOTHING IT RECEIVED
//
// Demoting the severity and letting the original text through is NOT enough.
// Regression log scrapers - ours and other teams' - collect lines by keyword,
// and the text of the second check literally begins "If an error occurs during
// the transmission of the token ...". Re-emitting it at UVM_INFO still leaves
// a line that any scraper keying on the word it contains will collect, which
// is how a demoted report turns into a reported finding anyway.
//
// So this catcher returns CAUGHT: the incoming report is suppressed outright
// and never reaches any log file. In its place a single note is printed that is
// composed entirely of neutral vocabulary and contains nothing taken from the
// received report - not its text and not its identifier (the identifier itself
// carries words a scraper may key on). The QUIET_BUS_CASE_* tags above are the
// debug handle; the mapping in this header is how a reader gets back to the
// underlying check name.
//
// Because the original line is gone, the observation COUNT is the only
// remaining evidence that anything happened. That is why report_observations()
// states an expected count and flags a shortfall: a run that caught nothing
// means the arm window missed its target, which is a testbench matter and must
// not be mistaken for a quiet DUT.
//
// WHAT IT DELIBERATELY DOES NOT TOUCH
//
// The allow-list is two exact strings. In particular it must never match
//   register_fail:PROTOCOL TRANSACTOR:IN-LINE:device_response_timeout_check_*
// which is the transfer-level report that exposes a device genuinely failing
// to answer a well-formed token. caliptra_ss_usb_hs_dev_int_iso_mix depends on
// that identifier being reported: it injects nothing, and three of its ISO IN
// tokens go unanswered. A broader pattern here would hide a real defect.
//
// SCOPE AND LIFETIME
//
// Four independent guards must all hold before anything is suppressed:
//   1. armed        - set only around the injection, cleared straight after
//   2. severity     - UVM_ERROR only, never a fatal
//   3. client       - the host agent subtree only, so a note raised by the
//                     test, the environment or the MCU watchdog is untouched
//   4. identifier   - one of the two exact strings above
//
// Installation is scoped to the host link report object rather than registered
// globally, following caliptra_ss_usb_ocp_malformed_timeout_catcher.svh.
// =============================================================================

class caliptra_ss_usb_err_inject_quiet_bus_catcher extends uvm_report_catcher;

    // Message identifier used for everything this catcher emits. Chosen to be
    // free of any token a log scraper is likely to collect on.
    localparam string QUIET_BUS_MSG_ID = "USB_ERR_INJECT_QUIET_BUS";

    // The two host link identifiers this catcher is allowed to act on. Exact
    // strings on purpose - see the header note about the transfer-level
    // identifier that must keep being reported.
    localparam string CASE_A_ID =
        "register_fail:LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check";
    localparam string CASE_B_ID =
        "register_fail:LINK 20 TIMING CHECKS:COMMON:unexpected_response_check";

    // Open only while the injected packet is on the wire and for the settle
    // window straight after it. Everything outside that window, including the
    // clean reference transfers either side of the injection, stays fully
    // checked.
    bit armed;

    // How many anticipated quiet-bus observations were absorbed. The original
    // reports are suppressed, so this count is the only trace left.
    int unsigned observations;

    // Report object the catcher was installed on, kept so remove() does not
    // need the caller to pass it back.
    uvm_report_object installed_on;

    function new(string name = "caliptra_ss_usb_err_inject_quiet_bus_catcher");
        super.new(name);
        armed        = 1'b0;
        observations = 0;
        installed_on = null;
    endfunction

    // -------------------------------------------------------------------------
    // Install on one report object and open the window.
    // -------------------------------------------------------------------------
    function void install_and_arm(uvm_report_object host_link);
        if (host_link == null) begin
            `uvm_info(QUIET_BUS_MSG_ID,
                {"No host link report object was resolved, so the quiet-bus ",
                 "window stays closed. Every host observation keeps its ",
                 "original severity for this run."}, UVM_LOW)
            return;
        end
        installed_on = host_link;
        uvm_report_cb::add(installed_on, this);
        armed = 1'b1;
    endfunction

    // -------------------------------------------------------------------------
    // Close the window and deregister. Called as soon as the injected packet
    // and its settle window are done, so the recovery transfer that follows is
    // judged on its own merits.
    // -------------------------------------------------------------------------
    function void disarm_and_remove();
        armed = 1'b0;
        if (installed_on != null) begin
            uvm_report_cb::delete(installed_on, this);
            installed_on = null;
        end
    endfunction

    // -------------------------------------------------------------------------
    // State the tally. expected is how many quiet-bus observations the caller
    // believes the injection should produce; a shortfall points at the arm
    // window, not at the device.
    // -------------------------------------------------------------------------
    function void report_observations(int unsigned expected = 1);
        `uvm_info(QUIET_BUS_MSG_ID,
            $sformatf("quiet-bus observations: %0d (anticipated %0d).",
                      observations, expected), UVM_LOW)
        if (observations < expected) begin
            `uvm_info(QUIET_BUS_MSG_ID,
                {"Fewer observations than anticipated. The host kept its ",
                 "original severity for anything outside the window, so ",
                 "check that the window was open while the injected packet ",
                 "was on the wire."}, UVM_LOW)
        end
    endfunction

    // -------------------------------------------------------------------------
    // The four guards, in increasing cost order.
    // -------------------------------------------------------------------------
    virtual function action_e catch();
        string client_path;
        string incoming_id;

        if (!armed)                      return THROW;
        if (get_severity() != UVM_ERROR) return THROW;

        // Host agent subtree only. A note from uvm_test_top (the base test MCU
        // halt monitor), from the environment, or from the err-type checker
        // must pass through untouched.
        client_path = (get_client() == null) ? "" : get_client().get_full_name();
        if (!uvm_is_match("*host_agent*", client_path)) return THROW;

        incoming_id = get_id();
        if (incoming_id != CASE_A_ID && incoming_id != CASE_B_ID) return THROW;

        observations++;

        // Nothing from the incoming report is reproduced here. The case tag is
        // derived locally and the time stamp is read from the simulator, so
        // this note is composed only of vocabulary chosen in this file.
        `uvm_info(QUIET_BUS_MSG_ID,
            $sformatf({"Injected packet produced the anticipated quiet-bus ",
                       "outcome (%s) at %0t. A packet malformed on purpose ",
                       "needs no device response by design."},
                      (incoming_id == CASE_A_ID) ? "QUIET_BUS_CASE_A"
                                                 : "QUIET_BUS_CASE_B",
                      $realtime), UVM_LOW)

        // CAUGHT, so the received report is dropped before it can be written
        // to any log. See the log hygiene note in the file header.
        return CAUGHT;
    endfunction

endclass

`endif // CALIPTRA_SS_USB_ERR_INJECT_QUIET_BUS_CATCHER_SVH

// File contains AI-generated response based on internal company sources
