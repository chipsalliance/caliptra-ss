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

`ifndef CALIPTRA_SS_USB_HS_DEV1_GET_INTERFACE_TEST_SV
`define CALIPTRA_SS_USB_HS_DEV1_GET_INTERFACE_TEST_SV

// =============================================================================
// High-Speed USB GET_INTERFACE test (USBDC1 / device1 variant).
//
// Uses the default SVT VIP configuration (high_speed_capable=1) so the VIP
// host performs HS chirp and the link attaches at HS (480 Mbit/s). Runs
// caliptra_ss_usb_hs_dev1_get_interface_sequence: enumerate hub + USBDC1 (hub
// downstream port 2), then standard GET_INTERFACE on the hub (answered by the
// hub EP0 ROM) and on dev1 (answered by the MCU firmware EP0 dispatcher). The
// matching firmware is built with -DUSB_DEV_SEL=1. See
// claude_md/15_usb_dev1_replication.md and
// claude_md/18_usb_get_interface_test.md.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_hs_dev1_get_interface_test
// =============================================================================
class caliptra_ss_usb_hs_dev1_get_interface_test extends caliptra_ss_usb_base_test;

    `uvm_component_utils(caliptra_ss_usb_hs_dev1_get_interface_test)

    function new(string name = "caliptra_ss_usb_hs_dev1_get_interface_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // The firmware keeps polling after the host traffic ends; send it
        // the MCU STOP command when the sequence is done (see base test).
        stop_mcu_after_sequence = 1'b1;

        // HS mode: leave high_speed_capable=1 (default) so the VIP performs
        // chirp. No additional cfg overrides needed for the HS variant.
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_hs_dev1_get_interface_sequence::type_id::get());

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_DEV1_GET_INTERFACE_TEST_SV
