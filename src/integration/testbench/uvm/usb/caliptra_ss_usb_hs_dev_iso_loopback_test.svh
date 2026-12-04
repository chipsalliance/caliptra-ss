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

`ifndef CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_TEST_SV
`define CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_TEST_SV

// =============================================================================
// USB High-Speed device isochronous loopback with a selectable size.
//
// Derived from caliptra_ss_usb_hs_dev_iso_out_test. A single iteration:
//   ISO OUT of N bytes on EP2, firmware check, ISO IN of N bytes on EP2.
//
// N is given by the plusarg +usb_iso_size=<0..3072> (default 1024). It is the
// only place the size is set: the sequence sends it to the firmware over the
// MCI generic-wire command channel (opcode 0xA, size in generation[15:0]), so
// the firmware needs no compile-time size.
//
// N is split by the host sequence into ceil(N/1024) transactions pinned to a
// single microframe. The endpoint isoc_mult is set to ceil(N/1024)-1 so the
// VIP uses the high-bandwidth MDATA/DATA2 PID sequencing where required.
//
// Usage:
//   +UVM_TESTNAME=caliptra_ss_usb_hs_dev_iso_loopback_test +usb_iso_size=2049
// =============================================================================
class caliptra_ss_usb_hs_dev_iso_loopback_test extends caliptra_ss_usb_base_test;
    `uvm_component_utils(caliptra_ss_usb_hs_dev_iso_loopback_test)

    localparam int unsigned ISO_MAX_BYTES        = 3072;
    localparam int unsigned ISO_PKT_BYTES        = 1024;
    localparam int unsigned ISO_SIZE_DEFAULT     = 1024;

    int unsigned iso_size;

    function new(string name = "caliptra_ss_usb_hs_dev_iso_loopback_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        int unsigned n_pkts;
        int unsigned mult;
        int          plus_val;
        int unsigned in_pkts;
        svt_usb_endpoint_configuration::isoc_mult_enum mult_enum;
        svt_usb_endpoint_configuration::isoc_mult_enum in_mult_enum;

        `uvm_info("build_phase", "Entered...", UVM_LOW)
        super.build_phase(phase);

        // Transfer size from the plusarg, range checked.
        iso_size = ISO_SIZE_DEFAULT;
        if ($value$plusargs("usb_iso_size=%d", plus_val)) begin
            if (plus_val < 0 || plus_val > int'(ISO_MAX_BYTES))
                `uvm_fatal("build_phase",
                    $sformatf("+usb_iso_size=%0d out of range 0..%0d",
                              plus_val, ISO_MAX_BYTES))
            iso_size = plus_val;
        end

        n_pkts = (iso_size == 0) ? 1 : ((iso_size + ISO_PKT_BYTES - 1) / ISO_PKT_BYTES);
        mult   = n_pkts - 1;
        case (mult)
            0:       mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_ZERO;
            1:       mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_ONE;
            default: mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_TWO;
        endcase

        // IN: the device derives the packet count from NBYTES[11:10]
        // (floor(N/1024)+1, max 3), see usb_pie.m.vhdl.
        in_pkts = (iso_size >= 3 * ISO_PKT_BYTES) ? 3 : (iso_size / ISO_PKT_BYTES + 1);
        case (in_pkts - 1)
            0:       in_mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_ZERO;
            1:       in_mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_ONE;
            default: in_mult_enum = svt_usb_endpoint_configuration::ISOC_MULT_TWO;
        endcase

        `uvm_info("build_phase",
            $sformatf("ISO loopback size=%0d bytes, %0d transaction(s) per microframe, isoc_mult=%0d",
                      iso_size, n_pkts, mult), UVM_LOW)

        // Publish the size to the sequence.
        uvm_config_db#(int)::set(null, "*", "usb_iso_size", int'(iso_size));

        // Extend to 3 endpoint_cfg slots (same layout as the iso_out test):
        //   [0] EP0 CONTROL  [1] EP2 ISO IN  [2] EP2 ISO OUT
        cfg.dev_cfg.local_device_cfg[0].num_endpoints    = 3;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2] = new();

        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].ep_number       = 2;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].direction       = svt_usb_types::IN;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].ep_type         = svt_usb_types::ISOCHRONOUS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].interval        = 1;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].max_burst_size  = 0;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].max_packet_size = ISO_PKT_BYTES;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].speed           = svt_usb_types::HS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].isoc_mult       = in_mult_enum;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[1].usb_20_isoc_without_first_last_transaction = 0;

        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].ep_number       = 2;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].direction       = svt_usb_types::OUT;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].ep_type         = svt_usb_types::ISOCHRONOUS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].interval        = 1;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].max_burst_size  = 0;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].max_packet_size = ISO_PKT_BYTES;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].speed           = svt_usb_types::HS;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].isoc_mult       = mult_enum;
        cfg.dev_cfg.local_device_cfg[0].endpoint_cfg[2].usb_20_isoc_without_first_last_transaction = 0;

        // One iteration only; budget covers enumeration, the transfers, the
        // firmware serve window and margin.
        cfg.dev_cfg.local_device_cfg[0].device_timeout = 20000us;

        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_hs_dev_iso_loopback_sequence::type_id::get());

        // Re-apply the shared NAK retry budget to the endpoints allocated above.
        cfg.apply_nak_retry_budget();

        `uvm_info("build_phase", "Exiting...", UVM_LOW)
    endfunction

    // The sequence stops the MCU explicitly; this is only the safety net so a
    // hung run ends quickly instead of waiting the 100 ms default.
    virtual function time get_mcu_halt_timeout();
        return 3_000_000ns;  // 3 ms after the sequence completes
    endfunction

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_TEST_SV
