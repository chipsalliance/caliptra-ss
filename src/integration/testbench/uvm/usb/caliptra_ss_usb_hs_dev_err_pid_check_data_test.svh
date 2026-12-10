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

`ifndef CALIPTRA_SS_USB_HS_DEV_ERR_PID_CHECK_DATA_TEST_SV
`define CALIPTRA_SS_USB_HS_DEV_ERR_PID_CHECK_DATA_TEST_SV

// =============================================================================
// caliptra_ss_usb_hs_dev_err_pid_check_data: USB error-injection test, High
// Speed, USBDC0.
//
// Stimulus for usb_transfer_outcome_cg.cp_errortype bin pid_encoding (0x1),
// RTL site usb_pie.m.vhdl line 2777 (bad PID check in the DATA PID of an
// OUT/SETUP data phase). caliptra_ss_usb_hs_dev_err_pid_check already closes
// line 2130 (TOKEN PID); this test closes the DATA PID site of the same code.
//
// The EP1 configuration is the same as caliptra_ss_usb_hs_dev_err_pid_check_test
// - see that file for the per-field notes.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_hs_dev_err_pid_check_data_test
// =============================================================================
class caliptra_ss_usb_hs_dev_err_pid_check_data_test extends caliptra_ss_usb_base_test;
    `uvm_component_utils(caliptra_ss_usb_hs_dev_err_pid_check_data_test)

    function new(string name = "caliptra_ss_usb_hs_dev_err_pid_check_data_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        caliptra_ss_usb_hs_dev_err_pid_check_data_sequence seq;

        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // HS mode: leave high_speed_capable at its default so the VIP chirps.
        cfg.host_cfg.speed = svt_usb_types::HS;
        cfg.dev_cfg.speed  = svt_usb_types::HS;

        // EP1 BULK OUT at HS, 512-byte max packet.
        cfg.dev_cfg.local_device_cfg[0].device_timeout            = 5000us;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].direction = svt_usb_types::OUT;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].speed     = svt_usb_types::HS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].max_packet_size =
            `SVT_USB_HS_BULK_MAX_PACKET_SIZE;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].allow_aligned_transfer_without_zero_length = 1;

        // The sequence needs one member set, so it is built here and
        // installed as an instance rather than by type.
        //
        // A data packet whose PID check field does not verify is dropped by
        // the device without a handshake, so the host reports the absent
        // response against its end-to-end delay budget. Open the quiet-bus
        // window around the injection so that anticipated observation does not
        // decide the verdict; see
        // caliptra_ss_usb_err_inject_quiet_bus_catcher.svh.
        seq = caliptra_ss_usb_hs_dev_err_pid_check_data_sequence::type_id::create("seq");
        seq.expect_quiet_bus = 1'b1;
        uvm_config_db#(uvm_sequence_base)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence", seq);

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_ERR_PID_CHECK_DATA_TEST_SV

// File contains AI-generated response based on internal company sources
