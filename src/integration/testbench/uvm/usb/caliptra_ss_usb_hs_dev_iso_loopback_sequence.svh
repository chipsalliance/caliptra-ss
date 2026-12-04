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

`ifndef CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_SEQUENCE_SV
`define CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_SEQUENCE_SV

// =============================================================================
// USB High-Speed device isochronous loopback sequence, selectable size.
//
// Flow (single iteration):
//   1. Wait for HS link, start SOF, enumerate hub + USBDC0 (address 2).
//   2. ISO OUT of N bytes on EP2, pattern byte[i] = i % 256, split into
//      ceil(N/1024) transactions inside ONE microframe.
//   3. Wait for the firmware to check the data and arm EP2 IN.
//   4. ISO IN of N bytes on EP2, split the same way. The firmware inverts the
//      buffer in place, so expected byte[i] = 255 - (i % 256).
//
// The VIP does not split a transfer larger than 1024 bytes by itself. Each
// transaction is a separate svt_usb_transfer carrying first_isoc_transaction /
// last_isoc_transaction, all pinned to the same microframe with
// start_uframe_bus_interval / end_uframe_bus_interval (same technique as
// src/usb/tb/sequences/usb_high_bandwidth_iso_host_seq.svh).
//
// N = 0 sends / requests one zero-length isochronous packet.
// =============================================================================

class caliptra_ss_usb_hs_dev_iso_loopback_sequence extends caliptra_ss_usb_base_sequence;

    `uvm_object_utils(caliptra_ss_usb_hs_dev_iso_loopback_sequence)

    localparam int unsigned ISO_PKT_BYTES  = 1024;
    localparam int          ISO_DEV_ADDR   = 2;
    localparam int          ISO_EP         = 2;
    // endpoint_cfg[] slot indices (see the test class).
    localparam int          ISO_IN_ANCHOR  = 1;
    localparam int          ISO_OUT_ANCHOR = 2;

    // "Set ISO size" command sent to the firmware over the legacy EP0 MCU
    // command channel (MCI GENERIC_INPUT_WIRES_1), the same channel as the MCU
    // STOP handshake. generation[15:0] carries the size in bytes. Must match
    // USB_ISO_CMD_SET_SIZE in caliptra_ss_usb_hs_dev_iso_loopback.c. Opcodes
    // 0x1..0x9 are used by caliptra_ss_usb_legacy_ep0_observer_if.
    localparam bit [3:0]    ISO_SET_SIZE_OPCODE = 4'hA;
    // Firmware must boot to its event loop before it can acknowledge.
    localparam realtime     ISO_SET_SIZE_ACK_MAX = 5000us;
    // MCU STOP handshake, same opcode and channel as the other USB tests.
    // The firmware has a bounded serve window as a fallback, so a missing ack
    // is reported but not failed.
    localparam bit [3:0]    MCU_STOP_OPCODE      = 4'h7;
    localparam realtime     MCU_STOP_ACK_MAX     = 200us;

    function new(string name = "caliptra_ss_usb_hs_dev_iso_loopback_sequence");
        super.new(name);
    endfunction

    // Number of transactions needed for total_bytes (a zero-length transfer
    // still takes one packet).
    // OUT: ceil(N/1024) packets (the device accepts a single 1024 byte packet).
    // IN: the device derives the packet count from NBYTES[11:10] (usb_pie
    // load_iso_transact_cnt_down), i.e. floor(N/1024)+1 packets, with the last
    // one carrying N%1024 bytes (zero-length when N is a multiple of 1024),
    // except N=3072 which is 3 full packets. The host must expect the same.
    function int unsigned num_packets(int unsigned total_bytes, bit is_out);
        if (is_out)
            return (total_bytes == 0) ? 1 : ((total_bytes + ISO_PKT_BYTES - 1) / ISO_PKT_BYTES);
        return (total_bytes >= 3 * ISO_PKT_BYTES) ? 3 : (total_bytes / ISO_PKT_BYTES + 1);
    endfunction

    // One isochronous transfer of total_bytes, split into transactions inside a
    // single microframe. For OUT, tx_data supplies the payload; for IN, the
    // received bytes are returned in rx_data.
    task iso_xfer(
        input  svt_usb_agent         agent_h,
        input  svt_usb_configuration usb_cfg,
        input  svt_usb_status        status_h,
        input  bit                   is_out,
        input  int unsigned          total_bytes,
        input  int                   anchor_idx,
        input  string                label,
        input  bit [7:0]             tx_data[],
        output bit [7:0]             rx_data[]
    );
        int unsigned n_pkts;
        int unsigned target_uframe;
        int          xfer_kind;

        n_pkts        = num_packets(total_bytes, is_out);
        target_uframe = status_h.local_host_status.micro_frame_count + 2;
        xfer_kind     = is_out ? svt_usb_transfer::ISOCHRONOUS_OUT_TRANSFER
                               : svt_usb_transfer::ISOCHRONOUS_IN_TRANSFER;
        rx_data       = new[total_bytes];

        `uvm_info("USB_HS_ISO_LB_SEQ",
            $sformatf("%s: %0d bytes in %0d transaction(s), microframe %0d",
                      label, total_bytes, n_pkts, target_uframe), UVM_LOW)

        for (int unsigned idx = 0; idx < n_pkts; idx++) begin
            svt_usb_transfer req;
            int unsigned     base_off;
            int unsigned     pkt_bytes;
            bit              is_first;
            bit              is_last;

            base_off  = idx * ISO_PKT_BYTES;
            pkt_bytes = (total_bytes - base_off > ISO_PKT_BYTES) ?
                        ISO_PKT_BYTES : (total_bytes - base_off);
            is_first  = (idx == 0);
            is_last   = (idx == n_pkts - 1);

            req = svt_usb_transfer::type_id::create($sformatf("%s_pkt%0d", label, idx));
            start_item(req, -1, p_sequencer.xfer_sequencer);
            req.cfg = usb_cfg;
            if (is_out) begin
                req.payload.USER_DEFINED_ALGORITHM_wt   = 1;
                req.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
            end
            req.reasonable_start_uframe_bus_interval.constraint_mode(0);
            req.reasonable_end_uframe_bus_interval.constraint_mode(0);
            req.fix_anchors(0, anchor_idx, 0);
            if (!req.randomize() with {
                    xfer_type                   == local::xfer_kind;
                    device_address              == local::ISO_DEV_ADDR;
                    endpoint_number             == local::ISO_EP;
                    payload_intended_byte_count == local::pkt_bytes;
                    first_isoc_transaction      == local::is_first;
                    last_isoc_transaction       == local::is_last;
                    start_uframe_bus_interval   == int'(local::target_uframe);
                    end_uframe_bus_interval     == int'(local::target_uframe);
                    inter_transfer_delay_longint == 0;
                }) begin
                `uvm_fatal("USB_HS_ISO_LB_SEQ",
                    $sformatf("randomize failed for %s packet %0d", label, idx))
            end

            if (is_out) begin
                for (int unsigned o = 0; o < pkt_bytes; o++)
                    req.payload.data[o] = tx_data[base_off + o];
            end

            fork
                begin
                    finish_item(req, -1);
                    `uvm_info("USB_HS_ISO_LB_SEQ",
                        $sformatf("%s packet %0d issued (%0d bytes, first=%0b last=%0b).",
                                  label, idx, pkt_bytes, is_first, is_last), UVM_LOW)
                end
                begin
                    wait_xfer_done(.agent_h(agent_h),
                                   .label($sformatf("%s_pkt%0d", label, idx)));
                end
            join

            if (!is_out) begin
                for (int unsigned o = 0; o < pkt_bytes; o++) begin
                    if (o < req.payload.data.size())
                        rx_data[base_off + o] = req.payload.data[o];
                end
            end
        end
    endtask

    // Send the transfer size to the firmware and wait for its acknowledgement.
    protected task send_iso_size_to_firmware(int unsigned size);
        virtual caliptra_ss_usb_legacy_ep0_observer_if observer_vif;
        bit acknowledged;

        if (!uvm_config_db#(
                virtual caliptra_ss_usb_legacy_ep0_observer_if)::get(
                    null, "uvm_test_top.env",
                    "usb_legacy_ep0_observer_if", observer_vif))
            `uvm_fatal("USB_HS_ISO_LB_SEQ",
                "No legacy EP0 observer interface: cannot send the ISO size to the firmware")

        `uvm_info("USB_HS_ISO_LB_SEQ",
            $sformatf("Sending ISO size %0d to the firmware.", size), UVM_LOW)
        observer_vif.issue_mcu_command_bounded(
            .opcode(ISO_SET_SIZE_OPCODE),
            .generation(16'(size)),
            .expected_legacy_dispatch_delta(4'h0),
            .timeout(ISO_SET_SIZE_ACK_MAX),
            .acknowledged(acknowledged));
        if (!acknowledged)
            `uvm_fatal("USB_HS_ISO_LB_SEQ",
                $sformatf("Firmware did not acknowledge the ISO size within %0t. Check the firmware was rebuilt with the SET_SIZE command.",
                          ISO_SET_SIZE_ACK_MAX))
        `uvm_info("USB_HS_ISO_LB_SEQ", "Firmware acknowledged the ISO size.", UVM_LOW)
    endtask

    // Tell the firmware the loopback is finished so it can halt, and wait for
    // its ack. The ISO IN has no completion event on the device side, so this
    // is the only way the firmware learns the host is done.
    protected task request_mcu_stop();
        virtual caliptra_ss_usb_legacy_ep0_observer_if observer_vif;
        bit acknowledged;

        if (!uvm_config_db#(
                virtual caliptra_ss_usb_legacy_ep0_observer_if)::get(
                    null, "uvm_test_top.env",
                    "usb_legacy_ep0_observer_if", observer_vif)) begin
            `uvm_info("USB_HS_ISO_LB_SEQ",
                "No legacy EP0 observer interface: MCU STOP skipped, the firmware falls back to its serve window.",
                UVM_LOW)
            return;
        end

        observer_vif.issue_mcu_command_bounded(
            .opcode(MCU_STOP_OPCODE),
            .generation(16'h0001),
            .expected_legacy_dispatch_delta(4'h0),
            .timeout(MCU_STOP_ACK_MAX),
            .acknowledged(acknowledged));

        if (acknowledged)
            `uvm_info("USB_HS_ISO_LB_SEQ", "MCU STOP acknowledged.", UVM_LOW)
        else
            `uvm_info("USB_HS_ISO_LB_SEQ",
                $sformatf("MCU STOP not acknowledged within %0t. Not failed: the firmware halts on its own serve window.",
                          MCU_STOP_ACK_MAX), UVM_LOW)
    endtask

    virtual task body();
        svt_usb_agent         host_agent_h;
        svt_usb_configuration usb_cfg;
        svt_usb_status        shared_status;
        int                   iso_size_i;
        int unsigned          iso_size;
        bit [7:0]             tx_data[];
        bit [7:0]             rx_dummy[];
        bit [7:0]             rx_data[];
        int unsigned          err_cnt;
        int unsigned          n_pkts;

        host_agent_h  = resolve_host_agent();
        shared_status = resolve_shared_status();
        usb_cfg       = resolve_usb_cfg();

        if (!uvm_config_db#(int)::get(null, "*", "usb_iso_size", iso_size_i))
            `uvm_fatal("USB_HS_ISO_LB_SEQ", "usb_iso_size not set by the test")
        iso_size = iso_size_i;
        n_pkts   = num_packets(iso_size, 1'b1);

        wait_for_link_enabled(shared_status, "HS host link");
        start_sof_generation();
        #20us;
        // Tell the firmware the size before enumeration; it arms EP2 OUT only
        // once it knows it.
        send_iso_size_to_firmware(iso_size);
        enumerate_hub_and_usbdc0(host_agent_h, usb_cfg);
        `uvm_info("USB_HS_ISO_LB_SEQ", "HS enumeration complete.", UVM_LOW)
        #10us;

        // ISO OUT: byte[i] = i % 256.
        tx_data = new[iso_size];
        for (int unsigned i = 0; i < iso_size; i++)
            tx_data[i] = 8'(i % 256);

        iso_xfer(host_agent_h, usb_cfg, shared_status, 1'b1, iso_size,
                 ISO_OUT_ANCHOR, "HS_ISO_LB_OUT", tx_data, rx_dummy);

        // Firmware verifies the buffer, inverts it in place and arms EP2 IN.
        // The firmware cost scales with the size (word read + write per 4 bytes
        // plus the byte compare), so the wait is a fixed margin plus a per
        // transaction allowance. An ISO IN token that reaches the device before
        // EP2 IN is armed is answered with an empty packet, which shows up as
        // a data error here, so keep the margin generous.
        #(300us + 100us * n_pkts);

        // ISO IN: expected byte[i] = 255 - (i % 256).
        iso_xfer(host_agent_h, usb_cfg, shared_status, 1'b0, iso_size,
                 ISO_IN_ANCHOR, "HS_ISO_LB_IN", tx_data, rx_data);

        err_cnt = 0;
        for (int unsigned i = 0; i < iso_size; i++) begin
            bit [7:0] expected_val;
            expected_val = 8'(255 - (i % 256));
            if (rx_data[i] !== expected_val) begin
                if (err_cnt < 8)
                    `uvm_error("USB_HS_ISO_LB_SEQ",
                        $sformatf("ISO IN mismatch byte[%0d]: got 0x%02X exp 0x%02X",
                                  i, rx_data[i], expected_val))
                err_cnt++;
            end
        end

        if (err_cnt == 0)
            `uvm_info("USB_HS_ISO_LB_SEQ",
                $sformatf("ISO loopback PASSED (%0d bytes, %0d transaction(s)).",
                          iso_size, n_pkts), UVM_LOW)
        else
            `uvm_error("USB_HS_ISO_LB_SEQ",
                $sformatf("ISO loopback FAILED: %0d/%0d bytes mismatched.",
                          err_cnt, iso_size))

        // Tell the firmware to halt now that the loopback is complete, then
        // keep the objection briefly so the MCU halt is observed.
        request_mcu_stop();
        #50us;
        `uvm_info("USB_HS_ISO_LB_SEQ", "ISO loopback sequence complete.", UVM_LOW)
    endtask

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_ISO_LOOPBACK_SEQUENCE_SV
