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

`ifndef CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_TEST_SV
`define CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_TEST_SV

// =============================================================================
// USB frame toggle test (full speed, dev0).
//
// Full speed counterpart of caliptra_ss_usb_hs_dev_frametoggle_test. Checks the
// functionality of the cptra_ss_usb_frametoggle_o primary output of
// caliptra_ss_top at full speed: per
// docs/CaliptraSSIntegrationSpecification.md that pin "toggles every 1 ms at
// full speed or 125 us at high speed", and it is driven from the
// u_hub_compound USB_FrameToggle output.
//
// Why a separate suite rather than a plusarg on the HS one: the negotiated
// speed is set by the VIP host cfg at build time (high_speed_capable below) and
// by the firmware bring-up call, neither of which can be switched at run time,
// so the two legs need their own test, sequence and firmware image.
//
// The verdict is owned by two TB-side mechanisms, not by firmware:
//   - caliptra_ss_usb_frametoggle_checker.sv proves the pin toggles, that the
//     toggle interval is a 1 ms full speed frame, and that each edge follows an
//     SOF token so the toggle really is frame derived. The checker is already
//     speed-parameterized, so the FS leg reuses it unchanged and only passes a
//     different expected period.
//   - caliptra_ss_usb_sva CHK_USB_FRAMETOGGLE_COMPOUND / _UNKNOWN prove the
//     structural path from the pin down to u_hub_compound USB_FrameToggle.
// The checker is enabled from the per-test makefile fragment
// caliptra_ss_usb_fs_dev_frametoggle.mk and from the mirrored plusargs list in
// caliptra_ss_usb_fs_dev_frametoggle.yml, which carry
// +usb_frametoggle_period_us=1000 instead of the HS 125.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_fs_dev_frametoggle_test
// =============================================================================
class caliptra_ss_usb_fs_dev_frametoggle_test extends caliptra_ss_usb_base_test;

    `uvm_component_utils(caliptra_ss_usb_fs_dev_frametoggle_test)

    function new(string name = "caliptra_ss_usb_fs_dev_frametoggle_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // ---------------------------------------------------------------
        // Full speed configuration, same override as caliptra_ss_usb_fs_clock.
        // high_speed_capable=0 prevents the VIP from driving the HS chirp
        // during bus reset, so both sides settle at full speed (12 Mbit/s) and
        // the frame period is 1 ms. That is what makes
        // +usb_frametoggle_period_us=1000 the right expectation for the
        // checker. The firmware side must agree: it uses boot_usb_core_fs()
        // rather than boot_usb_core_hub().
        //
        // The device_timeout threshold is widened for the same reason as in the
        // HS test: the device side is software polled firmware, which cannot
        // meet the default VIP protocol timing.
        //
        // NOTE: cfg is already created and set in caliptra_ss_usb_base_test
        // build_phase (called via super.build_phase above), so these are
        // overrides on the existing object.
        // ---------------------------------------------------------------
        cfg.host_cfg.local_host_cfg.high_speed_capable = 0;
        cfg.dev_cfg.local_device_cfg[0].device_timeout = 5000us;

        // ---------------------------------------------------------------
        // FS link stability. In full speed the host sends one SOF per 1 ms
        // and the bus sits in J between tokens. With the VIP scaledown
        // defaults the host link state machine treats that idle gap as
        // inactivity and moves ENABLED -> SUSPENDED (observed at 614 us in
        // the first run of this test, about 300 us after link up). The
        // sof_processor then resets its SOF attributes and never sends SOF
        // again, so every later cptra_ss_usb_frametoggle_o edge comes from
        // the DUT fallback frame timer instead of from USB frame timing and
        // CHK_FT_SOF_ALIGN fails - even though CHK_FT_PERIOD still measures
        // a correct 1000 us interval.
        //
        // Same override set as caliptra_ss_usb_fs_conn_test and the FS dev1
        // bulk tests. tddis is a signed 32 bit value in ps units, so 2 ms is
        // the largest safe value that still exceeds the 1 ms SOF period;
        // 3 ms would overflow negative and the VIP would reject it.
        // ---------------------------------------------------------------
        cfg.host_cfg.tddis = 2_000_000_000; // 2 ms in ps (int32-safe, > 1ms FS SOF)
        cfg.dev_cfg.tddis  = 2_000_000_000;
        cfg.host_cfg.tend_to_end_delay_fs = 2_000_000_000.0; // 2 ms in ps
        cfg.dev_cfg.tend_to_end_delay_fs  = 2_000_000_000.0;
        cfg.host_cfg.tinactivity = 5_000_000_000.0; // 5 ms in ps
        cfg.dev_cfg.tinactivity  = 5_000_000_000.0;
        cfg.host_cfg.drive_reset_time = 150_000_000; // 150 us in ps

        `uvm_info("build_phase",
            "FS frame toggle test: high_speed_capable overridden to 0 (full-speed).",
            UVM_LOW)

        // Set the FS frametoggle sequence as the default on the host virtual
        // sequencer so it runs automatically during main_phase.
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase",
            "default_sequence",
            caliptra_ss_usb_fs_dev_frametoggle_sequence::type_id::get());

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_FS_DEV_FRAMETOGGLE_TEST_SV
