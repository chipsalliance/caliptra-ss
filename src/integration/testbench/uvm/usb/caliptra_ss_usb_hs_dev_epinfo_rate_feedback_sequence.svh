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

`ifndef CALIPTRA_SS_USB_HS_DEV_EPINFO_RATE_FEEDBACK_SEQUENCE_SV
`define CALIPTRA_SS_USB_HS_DEV_EPINFO_RATE_FEEDBACK_SEQUENCE_SV

// =============================================================================
// USB HS EP-info rate-feedback / descriptor-toggle sequence (hub + USBDC0).
// Suffix / message id: USB_DMA_EPINFO_RATE_FEEDBACK.
//
// Code-coverage stimulus for the READ_EPINFO decode of usb_dma.m.vhdl
// (third_party/usb2 copy). The firmware does the interesting part: before each
// leg it writes one EP5 OUT descriptor word (buffer 0 = lower word, buffer 1 =
// upper word of the 64-bit EP-list read, selected through EPINUSE) with the
// TR / TV-RF / T combination for that leg. This sequence only has to deliver
// one 8-byte BULK OUT per leg and check that each one completes.
//
//   leg  buffer  descriptor bits     host PID
//   even legs 0-8: ordinary bulk DATA0 priming, using the following probe's buffer
//   1    0       TR=0 T=0 RF=1       DATA0
//   3    0       TR=1 bit27=1        DATA0
//   5    1       TR=0 T=0 RF=1       DATA0
//   7    1       TR=1 bit27=1        DATA0
//   9    1       TR=1 bit27=0        DATA0
//   10   0       TR=1 bit27=0        DATA0
//
// Ordinary bulk DATA0 legs prime probes 1, 3, 5, 7 and 9 to DATA1. Firmware
// checks EPTOGGLE before arming each reset descriptor. Leg 9's checked DATA1
// completion primes leg 10. The final two probes isolate TR from rate-feedback
// in both descriptor words: DATA0 must be consumed, not just ACKed.
//
// VERDICT. Each leg must complete (ACCEPT). The firmware independently checks
// the received payload and Active, and fails the run with TB_CMD_TEST_FAIL
// otherwise. A set/clear path that did not act would make the device ACK and
// DISCARD the packet as a retransmission: the host still sees ACCEPT, but the
// firmware sees no completion, its leg counter stalls, and the NEXT leg here
// is never consumed - so a broken leg shows up as a firmware FAIL and as a
// timeout on the following leg, not as a silent pass.
//
// No report catcher is needed: every packet gets a real ACK and nothing is
// expected to time out, so UVM_ERROR must be 0.
// =============================================================================

class caliptra_ss_usb_hs_dev_epinfo_rate_feedback_sequence extends caliptra_ss_usb_base_sequence;

    `uvm_object_utils(caliptra_ss_usb_hs_dev_epinfo_rate_feedback_sequence)

    string MSG_ID = "USB_DMA_EPINFO_RATE_FEEDBACK";

    // Must match the firmware (USB_RF_EP, USB_RF_LEG_BYTES, USB_RF_NUM_LEGS).
    localparam int          RF_EP        = 5;
    localparam int          RF_DEV_ADDR  = 2;
    localparam int unsigned RF_LEG_BYTES = 8;
    localparam int          RF_NUM_LEGS  = 11;
    localparam bit [31:0]   RF_READY_MAGIC = 32'h52460000;
    localparam time         RF_READY_TIMEOUT = 1ms;
    protected virtual caliptra_ss_usb_legacy_ep0_observer_if observer_vif;

    // VIP endpoint_cfg[] index set up by the test class for EP5 BULK OUT.
    localparam int          RF_EP_ANCHOR = 1;

    function new(string name = "caliptra_ss_usb_hs_dev_epinfo_rate_feedback_sequence");
        super.new(name);
    endfunction

    // byte i = 0x10*(leg+1) + i. Must match rf_expected_word() in the firmware.
    protected function void build_leg_payload(int leg, ref bit [7:0] data[]);
        data = new[RF_LEG_BYTES];
        foreach (data[i])
            data[i] = 8'(16 * (leg + 1) + i);
    endfunction

    // Both the ordinary-bulk prime and its following reset probe send DATA0.
    protected task reset_host_out_toggle(int leg);
        svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;

        reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create(
            $sformatf("rf_leg%0d_reset_ep5_out_seqnum", leg));
        if (!reset_seqnum.randomize() with {
                dev_add   == local::RF_DEV_ADDR;
                ep_number == local::RF_EP;
                dir_seq   == svt_usb_types::OUT;
            }) begin
            `uvm_fatal(MSG_ID, "Unable to randomize the EP5 OUT sequence-number reset")
        end
        reset_seqnum.start(p_sequencer.prot_service_sequencer);
    endtask

    protected task wait_for_firmware_ready(int leg);
        bit ready;
        bit [31:0] expected;

        ready = 0;
        expected = RF_READY_MAGIC | 32'(leg + 1);
        fork : firmware_ready_wait
            begin
                wait (observer_vif.fw_snapshot_header === expected);
                ready = 1;
            end
            begin
                #(RF_READY_TIMEOUT);
            end
        join_any
        disable firmware_ready_wait;
        if (!ready) begin
            `uvm_fatal(MSG_ID, $sformatf("Leg %0d: firmware ready timeout, header=0x%08h expected=0x%08h",
                                       leg, observer_vif.fw_snapshot_header, expected))
        end
    endtask

    virtual task body();
        svt_usb_agent         host_agent_h;
        svt_usb_configuration usb_cfg;
        svt_usb_status        shared_status;
        svt_usb_transfer      leg_req;
        bit [7:0]             leg_data[];
        string                leg_names[RF_NUM_LEGS] = '{
            "prime_buf0_rf", "buf0_rate_feedback", "prime_buf0_tr", "buf0_toggle_reset_bit27_1",
            "prime_buf1_rf", "buf1_rate_feedback", "prime_buf1_tr1", "buf1_toggle_reset_bit27_1",
            "prime_buf1_tr0", "buf1_toggle_reset_bit27_0", "buf0_toggle_reset_bit27_0"};

        host_agent_h  = resolve_host_agent();
        shared_status = resolve_shared_status();
        usb_cfg       = resolve_usb_cfg();
        if (!uvm_config_db#(virtual caliptra_ss_usb_legacy_ep0_observer_if)::get(
                null, "uvm_test_top.env", "usb_legacy_ep0_observer_if", observer_vif)) begin
            `uvm_fatal(MSG_ID, "The firmware-ready handshake requires the USB legacy EP0 observer interface")
        end

        wait_for_link_enabled(shared_status, "HS host link");
        if (link_wait_timed_out) begin
            `uvm_error(MSG_ID, "Link never reached ENABLED; aborting.")
            return;
        end
        start_sof_generation();
        #20us;

        // Hub at address 1, downstream port 1, USBDC0 at address 2. The
        // firmware arms leg 0 once SET_CONFIGURATION has been accepted.
        enumerate_hub_and_usbdc0(host_agent_h, usb_cfg);
        `uvm_info(MSG_ID, "HS enumeration complete.", UVM_LOW)

        for (int leg = 0; leg < RF_NUM_LEGS; leg++) begin
            wait_for_firmware_ready(leg);
            build_leg_payload(leg, leg_data);
            `uvm_info(MSG_ID,
                $sformatf("=== LEG %0d: %s - BULK OUT %0d bytes to Dev:%0d EP:%0d ===",
                          leg, leg_names[leg], RF_LEG_BYTES, RF_DEV_ADDR, RF_EP),
                UVM_LOW)

            reset_host_out_toggle(leg);

            // fork_wait defaults to 1, so this returns only once the VIP has
            // reported the transfer ended. Do NOT call wait_xfer_done() after
            // it (claude_md note 22 section 7).
            do_data_xfer(
                .agent_h      (host_agent_h),
                .usb_cfg      (usb_cfg),
                .xfer_kind    (svt_usb_transfer::BULK_OUT_TRANSFER),
                .device_addr  (RF_DEV_ADDR),
                .ep_num       (RF_EP),
                .byte_count   (RF_LEG_BYTES),
                .ep_anchor_idx(RF_EP_ANCHOR),
                .label        ($sformatf("RF_LEG%0d_%s", leg, leg_names[leg])),
                .req          (leg_req),
                .obj_name     ($sformatf("rf_leg%0d_req", leg)),
                // HS bulk max packet is 512, so 8 bytes is a short packet and
                // already terminates the transfer: do not set
                // no_zero_length_end (unsatisfiable, see the disabled_ep seq).
                .payload_data (leg_data));

            if (leg_req == null) begin
                `uvm_fatal(MSG_ID, $sformatf("Leg %0d: no transfer item returned.", leg))
            end
            else if (leg_req.status != svt_usb_transfer::ACCEPT ||
                     (leg_req.results_status & ~USB_RESULTS_STATUS_BENIGN_MASK) != 0) begin
                `uvm_error(MSG_ID,
                    $sformatf({"Leg %0d (%s) did not complete: status=%p results_status=0x%0h. ",
                               "Check the firmware 'RF leg %0d armed' line: a missing arm or a ",
                               "toggle that does not match the host PID leaves the endpoint ",
                               "NAKing or silently discarding."},
                              leg, leg_names[leg], leg_req.status, leg_req.results_status, leg))
            end
            else begin
                `uvm_info(MSG_ID,
                    $sformatf("Leg %0d (%s) completed at %0t.", leg, leg_names[leg], $time),
                    UVM_LOW)
            end
        end

        `uvm_info(MSG_ID, "EP-info rate-feedback sequence complete.", UVM_LOW)
    endtask

endclass

`endif // CALIPTRA_SS_USB_HS_DEV_EPINFO_RATE_FEEDBACK_SEQUENCE_SV

// File contains AI-generated response based on internal company sources
