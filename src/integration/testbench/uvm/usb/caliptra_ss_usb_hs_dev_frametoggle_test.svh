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

`ifndef CALIPTRA_SS_USB_HS_DEV_FRAMETOGGLE_TEST_SV
`define CALIPTRA_SS_USB_HS_DEV_FRAMETOGGLE_TEST_SV

// =============================================================================
// USB frame/microframe toggle test (high speed, dev0).
//
// Checks the functionality of the cptra_ss_usb_frametoggle_o primary output of
// caliptra_ss_top. That pin is the USB frame timing toggle: per
// docs/CaliptraSSIntegrationSpecification.md it "toggles every 1 ms at full
// speed or 125 us at high speed", and it is driven from the u_hub_compound
// USB_FrameToggle output. It is left unconnected at the DUT instantiation in
// the testbench, so nothing in the regression had ever observed it.
//
// The verdict is owned by two TB-side mechanisms, not by firmware:
//   - caliptra_ss_usb_frametoggle_checker.sv proves the pin toggles, that the
//     toggle interval is a 125 us high speed microframe, and that each edge
//     follows an SOF token so the toggle really is frame derived.
//   - caliptra_ss_usb_sva CHK_USB_FRAMETOGGLE_COMPOUND / _UNKNOWN prove the
//     structural path from the pin down to u_hub_compound USB_FrameToggle.
// The checker is enabled from the per-test makefile fragment
// caliptra_ss_usb_hs_dev_frametoggle.mk and from the mirrored plusargs list in
// caliptra_ss_usb_hs_dev_frametoggle.yml, per the convention in
// docs/handover/claude_md/02_tests.md section 7.
//
// Differences from caliptra_ss_usb_hs_clock_test: only the active sequence
// differs. Both run link-up + SOF + an observation window with no protocol
// transfers; this one holds the window long enough for several microframes.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_hs_dev_frametoggle_test
// =============================================================================
class caliptra_ss_usb_hs_dev_frametoggle_test extends caliptra_ss_usb_base_test;

    `uvm_component_utils(caliptra_ss_usb_hs_dev_frametoggle_test)

    function new(string name = "caliptra_ss_usb_hs_dev_frametoggle_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // ---------------------------------------------------------------
        // High speed configuration, same block as caliptra_ss_usb_hs_clock.
        // high_speed_capable is left at its default 1 so the VIP drives the
        // HS chirp and the link negotiates high speed; the toggle period is
        // then 125 us, which is what the checker is told to expect via
        // +usb_frametoggle_period_us=125 in the .mk fragment.
        //
        // The thresholds are widened because the device side is software
        // polled firmware, which cannot meet the default VIP protocol timing.
        //
        // NOTE: cfg is already created and set in caliptra_ss_usb_base_test
        // build_phase (called via super.build_phase above), so these are
        // overrides on the existing object.
        // ---------------------------------------------------------------
        cfg.dev_cfg.local_device_cfg[0].device_timeout = 5000us;
        cfg.host_cfg.tend_to_end_delay_hs = 100000000.0; // 100 ms in ns

        // Set the frametoggle sequence as the default on the host virtual
        // sequencer so it runs automatically during main_phase.
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase",
            "default_sequence",
            caliptra_ss_usb_hs_dev_frametoggle_sequence::type_id::get());

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_FRAMETOGGLE_TEST_SV
