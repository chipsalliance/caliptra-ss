// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

`ifndef CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_SEQUENCE_SV
`define CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_SEQUENCE_SV

// =============================================================================
// USB frame toggle sequence (full speed, dev0).
// Companion sequence for the caliptra_ss_usb_fs_dev_frametoggle test. It issues
// no protocol transfers; it only:
//   1. Waits for the host link to reach ENABLED state, bounded by a timeout
//      that raises a uvm_error rather than hanging.
//   2. Starts SOF generation, which is what makes the DUT frame timer run and
//      therefore what makes cptra_ss_usb_frametoggle_o move at all.
//   3. Holds the objection for an observation window long enough to contain
//      several full speed frames, so the TB checker
//      (caliptra_ss_usb_frametoggle_checker.sv) can measure the toggle rate.
//   4. Triggers the checker's completeness event when the window closes.
//
// Full speed counterpart of caliptra_ss_usb_hs_dev_frametoggle_sequence. The
// structure is identical; only the time constants and the expected speed
// differ, because a full speed frame is 1 ms rather than a 125 us high speed
// microframe.
//
// Usage:
//   Set as default_sequence on env.host_agent.virt_sequencer.main_phase via
//   uvm_config_db (see caliptra_ss_usb_fs_dev_frametoggle_test).
// =============================================================================
// Extends caliptra_ss_usb_base_sequence (see caliptra_ss_usb_base_sequence.svh)
// for pre_start()/post_start(), the handle resolvers, the bounded
// wait_for_link_enabled() link wait and start_sof_generation().
class caliptra_ss_usb_fs_dev_frametoggle_sequence extends caliptra_ss_usb_base_sequence;

    `uvm_object_utils(caliptra_ss_usb_fs_dev_frametoggle_sequence)

    // Observation window held open after SOF generation starts, so the TB
    // frametoggle checker has live frame activity to measure.
    //
    // Sizing: cptra_ss_usb_frametoggle_o toggles once per 1 ms full speed
    // frame, and the checker needs 4 edges (3 intervals) to satisfy
    // CHK_FT_TOGGLES and CHK_FT_PERIOD.
    //
    // The first edge does NOT appear right after SOF generation starts: the
    // DUT frame counter has to complete one whole frame first. Measured on
    // this test, SOF generation starts at 309 us, the first SOF reaches the
    // wire at 311 us and the first toggle edge lands at about 1313 us, i.e.
    // one full 1000 us frame later. So four edges need
    //   first-edge latency (about 1000 us) + 3 intervals (3000 us) = 4005 us
    // after the objection is taken. A 4000 us window closed 4 us before the
    // fourth edge and failed CHK_FT_TOGGLES with 3 edges; 5000 us carries a
    // full frame of margin.
    //
    // This must close BEFORE the MCU firmware halts, otherwise the
    // observation-window-done event below is never triggered and the checker's
    // completeness guard never runs, which would let unevaluated checks pass
    // silently. The firmware idle loop in caliptra_ss_usb_fs_dev_frametoggle.c
    // is sized with USB_FRAMETOGGLE_IDLE_ITERS accordingly. With 5000 us the
    // window closes at about 5309 us against an MCU halt at about 6626 us, so
    // both constraints hold.
    int unsigned obs_window_us = 5000;

    // Expected frame period in us, used only for the informational log below.

    // The checker is told the same number through +usb_frametoggle_period_us in
    // caliptra_ss_usb_fs_dev_frametoggle.mk and .yml; keep the two in step.
    int unsigned frame_period_us = 1000;

    // Name of the global uvm_event triggered when the observation window
    // closes. Must match OBS_WINDOW_EVENT in
    // caliptra_ss_usb_frametoggle_checker.sv. The checker is a single instance
    // shared by both speed legs, so the event name is the same as the high
    // speed sequence uses.
    string obs_window_event_name = "usb_frametoggle_obs_window_done";

    // Name of the global uvm_event triggered once the link is enabled and SOF
    // generation has started, which tells the checker to start measuring and
    // to discard anything it saw before. Must match ARM_EVENT in
    // caliptra_ss_usb_frametoggle_checker.sv. Required: the checker reports an
    // error if the window closes without ever having been armed.
    string arm_event_name = "usb_frametoggle_obs_window_armed";


    // Upper bound (in us) on how long to wait for the host link to reach
    // ENABLED. Without a bound, a device or hub that never connects leaves
    // this sequence waiting forever and the run dies on the far coarser
    // MCU-halt timeout with no indication of the real cause.
    int unsigned link_up_timeout_us = 3000;

    function new(string name = "caliptra_ss_usb_fs_dev_frametoggle_sequence");
        super.new(name);
    endfunction

    virtual task body();
        svt_usb_status shared_status;

        // Resolves via the base class instead of re-implementing the
        // cast/null-check inline (see caliptra_ss_usb_base_sequence.svh).
        shared_status = resolve_shared_status();

        // Bounded link wait from the base class. On timeout it raises the
        // uvm_error and sets link_wait_timed_out, so the observation window
        // below is skipped rather than measuring a dead link.
        wait_for_link_enabled(shared_status, "FS host link", link_up_timeout_us);
        if (link_wait_timed_out)
            return;

        // Start SOF generation. This is not just link keep-alive here: the
        // frame toggle is derived from SOF reception, so without SOF the only
        // thing that could move the output is the fallback timer the spec
        // mentions, and CHK_FT_SOF_ALIGN would then correctly fail. Uses the
        // base class helper rather than re-implementing the sof_on_seq
        // create/start inline.
        start_sof_generation();

        // Arm the TB checker. Everything before this point - firmware boot
        // after UTMI reset release, the connect and the bus reset - can
        // already have moved cptra_ss_usb_frametoggle_o, driven by the
        // SOF-less fallback timer the spec describes rather than by real frame
        // timing. The checker holds its measurement state cleared until this
        // event, so none of that enters the counters and the first edge after
        // this point becomes the arming edge of the interval measurement. This
        // is the earliest moment at which link-up is complete, the speed is
        // settled and SOFs are on their way.
        //
        // This matters concretely here: in an earlier run of this test only one
        // SOF ever reached the wire, every later edge came from the fallback
        // timer, and CHK_FT_PERIOD still reported PASSED on those intervals.
        begin
            uvm_event arm_event;
            arm_event = uvm_event_pool::get_global(arm_event_name);
            arm_event.trigger();
            `uvm_info("USB_FRAMETOGGLE_SEQ",
                $sformatf("Triggered %s: TB frametoggle checker measurement starts now.",
                          arm_event_name),
                UVM_LOW)
        end

        // Hold the objection for the observation window. The TB checker

        // (caliptra_ss_usb_frametoggle_checker.sv) samples
        // cptra_ss_usb_frametoggle_o during this window and reports via
        // uvm_report_info/uvm_report_error.
        `uvm_info("USB_FRAMETOGGLE_SEQ",
            $sformatf("Holding observation window for %0d us (expecting about %0d full speed frame toggles).",
                      obs_window_us, obs_window_us / frame_period_us),
            UVM_LOW)
        #(obs_window_us * 1us);

        `uvm_info("USB_FRAMETOGGLE_SEQ",
            "USB frame toggle observation window complete.", UVM_LOW)

        // Release the TB checker's completeness guard. This is done
        // unconditionally on every path that reaches the end of the window, so
        // the checker always gets the chance to report unevaluated checks while
        // the run phase is still active and uvm_report_error still counts
        // toward the final verdict.
        begin
            uvm_event obs_window_done;
            obs_window_done = uvm_event_pool::get_global(obs_window_event_name);
            obs_window_done.trigger();
            `uvm_info("USB_FRAMETOGGLE_SEQ",
                $sformatf("Triggered %s for the TB frametoggle checker.",
                          obs_window_event_name),
                UVM_LOW)
        end

        // End-of-test register-field check against the RTL, read through
        // usb_dev_addr_probe (see
        // src/integration/testbench/usb_dev_addr_probe.sv). This is a TB-side
        // check: nothing is requested over USB and the MCU firmware is not
        // involved.
        //
        // It confirms the link really did settle at full speed, which is what
        // makes 1000 us the right expected toggle period. 2'b01 is the FULL
        // SPEED encoding of DEVCMDSTAT.Speed, the same value the FS clock
        // sequence asserts. Without this check a link that unexpectedly
        // negotiated high speed would fail CHK_FT_PERIOD with a confusing
        // 125 us measurement and no indication of the cause.
        usb_data_check_api.check_device_speed("dev0", 2'b01);
    endtask

endclass

`endif // CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_SEQUENCE_SV
