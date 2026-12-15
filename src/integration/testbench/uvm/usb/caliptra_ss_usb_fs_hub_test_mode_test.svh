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

`ifndef CALIPTRA_SS_USB_FS_HUB_TEST_MODE_TEST_SV
`define CALIPTRA_SS_USB_FS_HUB_TEST_MODE_TEST_SV

// =============================================================================
// Full-Speed hub SET_FEATURE(DEVICE, TEST_MODE) test.
//
// Full-speed variant of caliptra_ss_usb_hs_hub_test_mode_test. It runs
// caliptra_ss_usb_fs_hub_test_mode_sequence (hub-only enumeration, one rejected
// SET_FEATURE(TEST_MODE) with a random invalid selector 6..255 and one accepted
// SET_FEATURE(TEST_MODE) with a random valid selector 1..5) but forces the VIP
// into FS-only mode and re-stamps the default endpoints to FS so
// cfg.is_valid() passes.
//
// The request under test is decoded entirely in the hub EP0 hardware and that
// decode does not consult the link speed, so the accept/reject behaviour must
// be identical at full speed. Accept/reject is observed on the RTL
// usb_phy_test_mode register through check_phy_test_mode(), i.e. on a probe and
// not over USB - which is what lets the accepted request stand as the last bus
// activity even though it drops the FS link (see the sequence header).
//
// Registered as a Random test in the master test list: the selectors are drawn
// from $urandom_range(), so repeated seeds sweep the selector space.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_fs_hub_test_mode_test
// =============================================================================

class caliptra_ss_usb_fs_hub_test_mode_test extends caliptra_ss_usb_base_test;

    `uvm_component_utils(caliptra_ss_usb_fs_hub_test_mode_test)

    function new(string name = "caliptra_ss_usb_fs_hub_test_mode_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // ---------------------------------------------------------------
        // ACC-generated FS conversion block. Puts the VIP into FS-only mode
        // and re-stamps the default endpoints to FS so cfg.is_valid() passes
        // (see claude_md/02_tests.md section 6). Both default endpoints must
        // be re-stamped even though this test drives no EP1 traffic: the
        // shared cfg stamps EP1 as a 512-byte HS bulk endpoint, which is
        // illegal for an FS device and fails is_valid() on its own. Widened
        // FS-link timing knobs keep the link alive through enumeration in
        // scaledown simulation.
        // ---------------------------------------------------------------
        cfg.host_cfg.local_host_cfg.high_speed_capable        = 0;
        cfg.host_cfg.speed                                    = svt_usb_types::FS;
        cfg.dev_cfg.speed                                     = svt_usb_types::FS;
        cfg.dev_cfg.local_device_cfg[0].connected_bus_speed   = svt_usb_types::FS;
        cfg.dev_cfg.local_device_cfg[0].functionality_support = svt_usb_types::FS;
        cfg.dev_cfg.local_device_cfg[0].device_timeout        = 5000us;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[0].speed           = svt_usb_types::FS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[0].max_packet_size = `SVT_USB_FS_CONTROL_MAX_PACKET_SIZE;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].speed           = svt_usb_types::FS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].max_packet_size = `SVT_USB_FS_BULK_MAX_PACKET_SIZE;
        cfg.host_cfg.tddis = 2_000_000_000; // 2 ms in ps (int32-safe, > 1ms FS SOF)
        cfg.dev_cfg.tddis  = 2_000_000_000;
        cfg.host_cfg.tend_to_end_delay_fs = 2_000_000_000.0; // 2 ms in ps
        cfg.dev_cfg.tend_to_end_delay_fs  = 2_000_000_000.0;
        cfg.host_cfg.tinactivity = 5_000_000_000.0; // 5 ms in ps
        cfg.dev_cfg.tinactivity  = 5_000_000_000.0;
        cfg.host_cfg.drive_reset_time = 150_000_000; // 150 us in ps

        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_fs_hub_test_mode_sequence::type_id::get());

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

    // -------------------------------------------------------------------------
    // end_of_elaboration_phase: demote the UTMI TxValid-after-idle PHY check.
    //
    // Step 7 of the sequence is an ACCEPTED SET_FEATURE(DEVICE, TEST_MODE) with
    // a valid selector. Once usb_phy_test_mode is non-zero the PIE enters
    // BUS_EVENT_TEST_MODE, whose drive table forces xcvrselect = 0 and
    // termselect = 0 (the HS electrical gate). FS idle needs 1/1, so at FS the
    // full-speed link is torn down by the accepted request - the hazard already
    // documented in the sequence header and in claude_md/21.
    //
    // With the link down the VIP SIE can no longer see a valid FS bus-idle
    // LineState, so it fires:
    //   register_fail:USB 2.0 PHYSICAL CHECKS:USB_20_UTMI_PHY_CHECK:
    //     chk_utmi_txvalid_assertion_after_idle_cond
    // and even hints "there may be a possibility that your device is
    // disconnected". That is the consequence this test deliberately provokes,
    // not a DUT defect.
    //
    // Why it only started failing: before usb2 PR #191 (commit 42a59e4) the old
    // concurrent assignment selected on usb_hubenable_ss fought the
    // proc_hub_enable_q driver, so with the hub enabled usb_phy_test_mode
    // resolved to 0xx and the selector never cleanly reached the PHY.
    // BUS_EVENT_TEST_MODE was therefore never properly entered, the FS link
    // stayed up and no PHY check fired. #191 removed the stale driver and
    // applies ep0_phy_test_mode after the status stage, so the selector now
    // really reaches the PHY. The DUT behaves MORE correctly than before; the
    // test simply was not shielded against the FS consequence.
    //
    // The HS sibling needs no demotion: at HS, BUS_EVENT_TEST_MODE does not
    // contradict the HS electrical gate, so the link survives.
    //
    // SVT checks are NOT suppressible via
    // uvm_root.set_report_severity_id_override() because SVT fires them through
    // its own svt_err_check_stats infrastructure, bypassing the UVM report
    // handler. The supported SVT API is chk_cov_mgr.find() plus
    // set_default_fail_effect(), and it must run in end_of_elaboration_phase
    // once the agent hierarchy is built and chk_cov_mgr is populated. Same
    // pattern as caliptra_ss_usb_dev_reg_rw_test (tdcnn_check) and
    // caliptra_ss_usb_fs_dev_lpm_l1_test (tdrsmdn_check); only the component
    // handle differs - this check lives on the remote physical lane, not on the
    // link. EXPECTED is used rather than disabling the check so that it still
    // runs and still appears in the check-coverage report.
    //
    // Scope: local to this test class only, and run-wide rather than
    // time-scoped. The only FS traffic before step 7 is plain hub enumeration,
    // which many other FS tests cover. If this sequence is ever changed so the
    // accepted SET_FEATURE is no longer the last USB activity, remove this
    // demotion first, otherwise a real PHY violation would be masked.
    // -------------------------------------------------------------------------
    svt_err_check_stats test_mode_phy_chk;

    virtual function void end_of_elaboration_phase(uvm_phase phase);
        super.end_of_elaboration_phase(phase);

        test_mode_phy_chk = env.host_agent.remote_phys_lane[0].chk_cov_mgr.find(
                                "chk_utmi_txvalid_assertion_after_idle_cond");
        if (test_mode_phy_chk == null)
            `uvm_fatal("end_of_elaboration_phase",
                "chk_cov_mgr.find(\"chk_utmi_txvalid_assertion_after_idle_cond\") returned null")
        test_mode_phy_chk.set_default_fail_effect(svt_err_check_stats::EXPECTED);

        `uvm_info("end_of_elaboration_phase",
            "chk_utmi_txvalid_assertion_after_idle_cond set to EXPECTED: the accepted SET_FEATURE(TEST_MODE) parks the PIE in BUS_EVENT_TEST_MODE, which forces the HS electrical gate and drops the FS link by design. Accept/reject is verdicted on the usb_phy_test_mode probe and on the transfer status, not on the bus.",
            UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_FS_HUB_TEST_MODE_TEST_SV
