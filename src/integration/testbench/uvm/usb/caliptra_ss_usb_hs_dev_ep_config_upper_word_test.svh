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

`ifndef CALIPTRA_SS_USB_HS_DEV_EP_CONFIG_UPPER_WORD_TEST_SV
`define CALIPTRA_SS_USB_HS_DEV_EP_CONFIG_UPPER_WORD_TEST_SV

// =============================================================================
// HS EP config upper-word test: double-buffered EP1 bulk OUT/IN loopback.
//
// Inherits the HS bulk loopback endpoint configuration (EP1 IN/OUT bulk) and
// swaps in a host sequence that sends two 64-byte OUT packets and reads two
// 64-byte IN packets. Firmware enables EPBUFCFG double buffering for EP1 so
// the DMA descriptor write-back reaches the upper RAM word of
// usb_ep_config_handler (buf1 slots at list offsets 0x14 / 0x1C).
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_hs_dev_ep_config_upper_word_test
// =============================================================================
class caliptra_ss_usb_hs_dev_ep_config_upper_word_test extends caliptra_ss_usb_hs_dev_bulk_loopback_test;

    `uvm_component_utils(caliptra_ss_usb_hs_dev_ep_config_upper_word_test)

    function new(string name = "caliptra_ss_usb_hs_dev_ep_config_upper_word_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // Endpoint config is inherited from the HS bulk loopback test; only
        // the host sequence differs (two OUT + two IN packets).
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_hs_dev_ep_config_upper_word_sequence::type_id::get());

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_EP_CONFIG_UPPER_WORD_TEST_SV
