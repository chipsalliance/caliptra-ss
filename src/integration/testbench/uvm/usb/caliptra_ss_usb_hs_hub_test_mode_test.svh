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

`ifndef CALIPTRA_SS_USB_HS_HUB_TEST_MODE_TEST_SV
`define CALIPTRA_SS_USB_HS_HUB_TEST_MODE_TEST_SV

// =============================================================================
// High-Speed hub SET_FEATURE(DEVICE, TEST_MODE) test.
//
// Runs caliptra_ss_usb_hs_hub_test_mode_sequence: hub-only enumeration, one
// rejected SET_FEATURE(TEST_MODE) with a random invalid selector (6..255) and
// one accepted SET_FEATURE(TEST_MODE) with a random valid selector (1..5).
// Accept/reject is observed on the RTL usb_phy_test_mode register through
// check_phy_test_mode().
//
// Registered as a Random test in the master test list: the selectors are drawn
// from $urandom_range(), so repeated seeds sweep the selector space.
// =============================================================================

class caliptra_ss_usb_hs_hub_test_mode_test extends caliptra_ss_usb_base_test;

    `uvm_component_utils(caliptra_ss_usb_hs_hub_test_mode_test)

    function new(string name = "caliptra_ss_usb_hs_hub_test_mode_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // The firmware keeps polling after the host traffic ends; send it
        // the MCU STOP command when the sequence is done (see base test).
        stop_mcu_after_sequence = 1'b1;

        // HS mode: leave high_speed_capable=1 (default) so the VIP performs chirp.
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_hs_hub_test_mode_sequence::type_id::get());
        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_HUB_TEST_MODE_TEST_SV
