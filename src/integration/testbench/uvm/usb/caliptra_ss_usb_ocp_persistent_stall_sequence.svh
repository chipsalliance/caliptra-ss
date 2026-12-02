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

`ifndef CALIPTRA_SS_USB_OCP_PERSISTENT_STALL_SEQUENCE_SV
`define CALIPTRA_SS_USB_OCP_PERSISTENT_STALL_SEQUENCE_SV

class caliptra_ss_usb_ocp_persistent_stall_sequence
    extends caliptra_ss_usb_ocp_stall_base_sequence;

    `uvm_object_utils(caliptra_ss_usb_ocp_persistent_stall_sequence)

    localparam time PACKET_RESPONSE_BOUND = 5us;
    localparam int unsigned PROBE_REPETITIONS = 2;
    // A raw token starts only with at least 1/8 (micro)frame left: 15.6 us
    // at HS, 125 us at FS, enough for token, max-size DATA and handshake.
    localparam int unsigned SOF_GUARD_DIVISOR = 8;
    // USB 2.0 Section 9.4.1, Table 9-6.
    localparam bit [7:0] CLEAR_FEATURE_REQUEST = 8'h01;
    localparam bit [15:0] ENDPOINT_HALT_FEATURE = 16'h0000;
    protected caliptra_ss_usb_ocp_raw_response_callback raw_response_callback;
    // Opt-in per sequence: defer raw tokens that would overlap the next SOF.
    protected bit raw_token_frame_guard;

    function new(string name = "caliptra_ss_usb_ocp_persistent_stall_sequence");
        super.new(name);
        raw_token_frame_guard = 1'b0;
    endfunction

    protected task ocp_stall_do_setup_and_check_ack(
        input bit dir_in, input ocp_cmd_t command,
        input bit [15:0] length, input string label,
        input string report_id = "OCP_ABORT_EVIDENCE");
        bit [7:0] setup_bytes[$], empty_payload[$];
        bit [15:0] interface_index;
        bit accepted;
        int unsigned before_count;
        svt_usb_transfer expected_setup;
        interface_index = 16'(ocp_get_iface_num());
        setup_bytes = '{{dir_in, BMRT_TYPE_CLASS, BMRT_RECIPIENT_IFACE},
            OCP_BREQUEST_XFER, command, 8'h00,
            interface_index[7:0], interface_index[15:8],
            length[7:0], length[15:8]};
        expected_setup = svt_usb_transfer::type_id::create({label, "_expected_setup"});
        expected_setup.xfer_type = svt_usb_transfer::CONTROL_TRANSFER;
        expected_setup.setup_data_bmrequesttype_dir = dir_in ?
            svt_usb_types::DEVICE_TO_HOST : svt_usb_types::HOST_TO_DEVICE;
        expected_setup.setup_data_bmrequesttype_type = svt_usb_types::CLASS;
        expected_setup.setup_data_bmrequesttype_recipient = svt_usb_types::BMREQ_INTERFACE;
        expected_setup.setup_data_brequest = OCP_BREQUEST_XFER;
        expected_setup.setup_data_w_value = {8'h00, command};
        expected_setup.setup_data_w_index = interface_index;
        expected_setup.setup_data_w_length = length;
        checker.expect_raw_claimed_setup(expected_setup);
        before_count = checker.packet_callback.accepted_setup_count();
        checker.packet_callback.arm_setup_ack_trigger();
        ocp_stall_do_transmit_packet_and_check_completion(
            svt_usb_packet::SETUP, empty_payload);
        ocp_stall_do_transmit_packet_and_check_completion(
            svt_usb_packet::DATA0, setup_bytes);
        checker.packet_callback.wait_for_setup_ack_trigger(
            PACKET_RESPONSE_BOUND, accepted);
        if (!accepted ||
            (checker.packet_callback.accepted_setup_count() != before_count + 1))
            `uvm_fatal(report_id, {label, ": SETUP was not accepted and ACKed."})
        stall_model.note_accepted_setup();
    endtask

    protected task ocp_stall_wait_reply(
        input int unsigned first_record,
        output caliptra_ss_usb_ocp_arbiter_packet_callback::packet_record_t reply,
        input string label, input string report_id = "OCP_ABORT_EVIDENCE");
        int unsigned index;
        bit arrived;
        time deadline;
        index = first_record;
        deadline = $time + PACKET_RESPONSE_BOUND;
        while ($time < deadline) begin
            checker.packet_callback.wait_for_packet_count(
                index + 1, deadline - $time, arrived);
            if (!arrived) break;
            reply = checker.packet_callback.get_packet(index);
            index++;
            if (reply.pid_name == svt_usb_packet::SOF) continue;
            if (reply.direction !=
                caliptra_ss_usb_ocp_arbiter_packet_callback::PACKET_RX) continue;
            if (!reply.target_valid || (reply.device_address != 7'(dev_addr_v)) ||
                (reply.endpoint_number != 0) || reply.crc_error_detected ||
                reply.data_error_detected || checker.packet_callback.overflowed())
                `uvm_fatal(report_id, {label, ": invalid reply attribution/integrity."})
            return;
        end
        `uvm_fatal(report_id, {label, ": no packet reply within its bound."})
    endtask

    // Raw packets bypass the VIP frame scheduler, so a raw transaction that
    // straddles a (micro)frame boundary forces the VIP to send its SOF late.
    // Where the core clock shifts MCU handshake timing, that boundary can
    // land anywhere; wait for the next SOF instead of starting too late.
    protected task ocp_stall_wait_for_frame_room();
        time interval, since;
        bit observed;
        if (!raw_token_frame_guard) return;
        interval = checker.packet_callback.sof_interval();
        if (interval == 0) return;
        since = checker.packet_callback.time_since_sof();
        // Two silent intervals: SOF generation is off (suspend/reset).
        if (since >= 2 * interval) return;
        if ((since + (interval / SOF_GUARD_DIVISOR)) < interval) return;
        `uvm_info("OCP_SOF_GUARD", $sformatf(
            "Raw token deferred to next SOF: %0t since SOF, interval %0t.",
            since, interval), UVM_HIGH)
        checker.packet_callback.wait_for_next_sof(2 * interval, observed);
    endtask

    protected task ocp_stall_do_transmit_packet_and_check_completion(
        input svt_usb_packet::pid_name_enum pid,
        ref bit [7:0] payload[$], input bit corrupt_crc = 1'b0,
        input bit truncate_data = 1'b0,
        input int unsigned truncation_byte_offset = 0,
        input int truncation_bit_offset = 0);
        caliptra_ss_usb_ocp_directed_packet_sequence packet_sequence;
        bit transmitted;
        // Guard only transaction starts, outside the per-packet bound.
        if (pid inside {svt_usb_packet::SETUP, svt_usb_packet::OUT,
                        svt_usb_packet::IN, svt_usb_packet::PING})
            ocp_stall_wait_for_frame_room();
        packet_sequence =
            caliptra_ss_usb_ocp_directed_packet_sequence::type_id::create(
                "packet_sequence");
        packet_sequence.pid = pid;
        packet_sequence.device_address = 7'(dev_addr_v);
        packet_sequence.endpoint_number = 0;
        packet_sequence.payload_bytes = payload;
        packet_sequence.corrupt_crc = corrupt_crc;
        packet_sequence.truncate_data = truncate_data;
        packet_sequence.truncation_byte_offset = truncation_byte_offset;
        packet_sequence.truncation_bit_offset = truncation_bit_offset;
        packet_sequence.packet_configuration = usb_cfg;
        transmitted = 1'b0;
        fork : bounded_packet_transmission
            begin
                packet_sequence.start(p_sequencer.usb_20_pkt_sequencer);
                transmitted = 1'b1;
            end
            begin
                #(PACKET_RESPONSE_BOUND);
            end
        join_any
        disable bounded_packet_transmission;
        if (!transmitted) begin
            packet_sequence.kill();
            `uvm_fatal("OCP_STALL", "Directed packet did not complete within its bound.")
        end
    endtask

    protected task ocp_stall_do_probe_and_check_stall(
        input svt_usb_packet::pid_name_enum pid, input string label);
        bit [7:0] payload[$];
        logic [15:0] generation;
        bit observed;
        int unsigned expected_packets;
        int unsigned first_record;

        void'(stall_model.require_stalled(label));
        ocp_arb_open_observation_window(generation);
        checker.expect_packet_only_window();
        raw_response_callback.enabled = 1'b1;
        // Guard before the baseline so a guard-awaited SOF is not counted.
        ocp_stall_wait_for_frame_room();
        first_record = checker.packet_callback.packet_count();
        ocp_stall_do_transmit_packet_and_check_completion(pid, payload);
        expected_packets = 2;
        if (pid == svt_usb_packet::OUT) begin
            // A stalled OUT still consists of token + DATA + device handshake.
            ocp_stall_do_transmit_packet_and_check_completion(svt_usb_packet::DATA1, payload);
            expected_packets++;
        end
        checker.packet_callback.wait_for_packet_count(
            first_record + expected_packets, PACKET_RESPONSE_BOUND, observed);
        if (!observed)
            `uvm_error("OCP_STALL", {label, ": response observation timed out."})
        // Snapshot collection keeps observation active after the first
        // response, so duplicate or delayed responses cannot escape checking.
        ocp_arb_check_and_close_observation_window(generation, 4'h0);
        raw_response_callback.enabled = 1'b0;
        if (!checker.packet_callback.check_stall_probe(
                pid, 7'(dev_addr_v), 4'h0, label))
            `uvm_error("OCP_STALL", {label, ": ordered token/STALL evidence mismatch."})
        ocp_stall_note_check_completed(label);
    endtask

    protected task ocp_stall_do_probe_and_check_all_tokens(input string label);
        for (int unsigned i = 0; i < PROBE_REPETITIONS; i++) begin
            ocp_stall_do_probe_and_check_stall(svt_usb_packet::IN, $sformatf("%s_IN_%0d", label, i));
            ocp_stall_do_probe_and_check_stall(svt_usb_packet::OUT, $sformatf("%s_OUT_%0d", label, i));
            ocp_stall_do_probe_and_check_stall(svt_usb_packet::PING, $sformatf("%s_PING_%0d", label, i));
        end
    endtask

    protected task ocp_stall_do_corrupt_setup_and_check_effects(
        input bit require_existing_stall = 1'b1);
        logic [15:0] generation;
        bit [7:0] setup_bytes[$];
        bit [7:0] empty_payload[$];
        bit [15:0] interface_index;
        caliptra_ss_usb_ocp_malformed_timeout_catcher timeout_catcher;

        interface_index = 16'(ocp_get_iface_num());
        // OCP Section 8.5.1 read PROT_CAP SETUP; only the token CRC is bad.
        setup_bytes = '{{1'b1, BMRT_TYPE_CLASS, BMRT_RECIPIENT_IFACE},
            OCP_BREQUEST_XFER, OCP_CMD_PROT_CAP, 8'h00,
            interface_index[7:0], interface_index[15:8],
            8'(wMaxRdTransferSize), 8'(wMaxRdTransferSize >> 8)};
        ocp_arb_open_observation_window(generation);
        checker.expect_packet_only_window();
        raw_response_callback.enabled = 1'b1;
        // USB 2.0 8.7.1/8.7.2: the device ignores the corrupt token, so DATA0
        // gets no handshake and the host turn-around timer may expire. The
        // VIP does not report that expiry consistently; accept at most one.
        timeout_catcher = new();
        timeout_catcher.stimulus = "corrupt-CRC5 SETUP";
        uvm_report_cb::add(host_agent_h.link, timeout_catcher);
        timeout_catcher.armed = 1'b1;
        ocp_stall_do_transmit_packet_and_check_completion(svt_usb_packet::SETUP, empty_payload, 1'b1);
        ocp_stall_do_transmit_packet_and_check_completion(svt_usb_packet::DATA0, setup_bytes);
        #(PACKET_RESPONSE_BOUND);
        timeout_catcher.armed = 1'b0;
        uvm_report_cb::delete(host_agent_h.link, timeout_catcher);
        ocp_arb_check_and_close_observation_window(generation, 4'h0);
        raw_response_callback.enabled = 1'b0;
        if (!checker.packet_callback.ocp_check_no_device_response())
            `uvm_error("OCP_STALL", "Corrupt SETUP requires device silence and complete packet history.")
        if ((checker.packet_callback.accepted_setup_count() != 0) ||
            (checker.packet_callback.count_pid(svt_usb_packet::ACK,
                caliptra_ss_usb_ocp_arbiter_packet_callback::PACKET_RX) != 0))
            `uvm_error("OCP_STALL", "Corrupt SETUP unexpectedly received ACK.")
        if (checker.packet_callback.count_pid(svt_usb_packet::SETUP,
                caliptra_ss_usb_ocp_arbiter_packet_callback::PACKET_TX) != 1)
            `uvm_error("OCP_STALL", "Corrupt SETUP was not observed on the bus.")
        if (checker.packet_callback.corruption_count() != 1)
            `uvm_error("OCP_STALL", "Expected one on-wire CRC corruption marker.")
        if (require_existing_stall) begin
            ocp_stall_do_probe_and_check_all_tokens("AFTER_CORRUPT_SETUP");
            ocp_stall_note_check_completed("corrupt SETUP unaccepted; existing STALL retained");
        end else begin
            // A clean sticky-code baseline makes a spurious OCP checksum
            // code visible instead of hiding it behind first-code retention.
            ocp_stall_do_read_and_check_device_status("CORRUPT_SETUP_NO_OCP_CODE");
            ocp_stall_do_read_and_check_device_status("CORRUPT_SETUP_CODE_CLEAR");
            ocp_stall_note_check_completed("USB CRC corruption creates no OCP checksum code");
        end
    endtask

    protected task ocp_stall_do_clear_feature_and_check_recovery();
        logic [15:0] generation;
        caliptra_ss_usb_ocp_xfer_result_e result;
        bit [7:0] response[$];
        ocp_arb_open_observation_window(generation);
        fork
            wait_xfer_done(host_agent_h, "CLEAR_FEATURE_EP0");
            do_control_xfer(
                .bm_request_type_dir(svt_usb_types::HOST_TO_DEVICE),
                .bm_request_type_type(svt_usb_types::STANDARD),
                .bm_request_type_recip(svt_usb_types::BMREQ_ENDPOINT),
                .brequest_val(CLEAR_FEATURE_REQUEST),
                .wvalue(ENDPOINT_HALT_FEATURE), .windex(0), .wlength(0),
                .device_addr(dev_addr_v), .label("CLEAR_FEATURE_EP0"),
                .usb_cfg(usb_cfg));
        join
        ocp_arb_check_and_close_observation_window(generation, 4'h1);
        ocp_stall_check_single_accepted_setup("CLEAR_FEATURE_EP0");
        // USB 2.0 Sections 9.4.1/9.4.5 allow Request Error when EP0 has
        // no Halt feature. Its accepted SETUP, not its status, is the
        // protocol-STALL boundary required by Section 8.5.3.4.
        result = ocp_get_xfer_result(last_ctrl_seq_item);
        if (xfer_wait_timed_out ||
            ((result != OCP_XFER_SUCCESS) &&
             !checker.packet_callback.validate_control_stall(7'(dev_addr_v), 4'h0)))
            `uvm_error("OCP_STALL", "CLEAR_FEATURE did not complete or return a legal Request Error.")
        ocp_stall_do_read_and_check_no_stall(OCP_CMD_PROT_CAP, response, "AFTER_CLEAR_FEATURE");
        ocp_stall_do_read_and_check_device_status("CLEAR_FEATURE_RETAINED_CODE");
        ocp_stall_do_read_and_check_device_status("CLEAR_FEATURE_CODE_CLEAR");
        ocp_stall_note_check_completed("CLEAR_FEATURE ACKed SETUP recovery; legal OCP continuation");
    endtask

    virtual task body();
        bit [7:0] payload[$];
        bit [7:0] response[$];
        bit [7:0] rc_before[$], fc_before[$], fs_before[$];
        bit [7:0] rc_after[$], fc_after[$], fs_after[$];
        ocp_stall_do_initialize_and_check_transport();
        p_sequencer.usb_20_pkt_sequencer.reconfigure(usb_cfg);
        raw_token_frame_guard = 1'b1;
        raw_response_callback =
            caliptra_ss_usb_ocp_raw_response_callback::type_id::create(
                "raw_response_callback");
        uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(
            host_agent_h.prot, raw_response_callback);
        // Reject an unsupported command; corrupt SETUP must not clear its STALL.
        ocp_stall_do_read_and_check_command_state(rc_before, fc_before, fs_before, "PERSIST_BASELINE");
        payload = '{8'h00};
        ocp_stall_do_request_and_check_stall(0, RESERVED_COMMAND, payload.size(), payload,
                                             OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND, "SETUP_DECODE_STALL");
        ocp_stall_do_probe_and_check_all_tokens("SETUP_DECODE");
        ocp_stall_do_corrupt_setup_and_check_effects();
        ocp_stall_do_read_and_check_no_stall(OCP_CMD_PROT_CAP, response, "ACCEPTED_LEGAL_SETUP");
        ocp_stall_do_read_and_check_device_status("DECODE_RETAINED_CODE");
        ocp_stall_do_read_and_check_device_status("DECODE_CODE_CLEAR");
        ocp_stall_do_read_and_check_command_state(rc_after, fc_after, fs_after, "PERSIST_AFTER");
        if ((rc_before != rc_after) || (fc_before != fc_after) ||
            (fs_before != fs_after))
            `uvm_error("OCP_STALL", "Stalled/corrupt traffic changed command/FIFO state.")

        // Clear the previous OCP error before injecting bad-CRC to prove that the CRC
        // failure does not spuriously set a new protocol error.
        ocp_stall_do_corrupt_setup_and_check_effects(1'b0);
        ocp_stall_do_read_and_check_command_state(rc_after, fc_after, fs_after, "CLEAN_CRC_AFTER");
        if ((rc_before != rc_after) || (fc_before != fc_after) || (fs_before != fs_after))
            `uvm_error("OCP_STALL", "Corrupt SETUP changed command/FIFO state.")
        // Repeat persistence and unchanged-state checks for invalid DATA contents.
        ocp_stall_do_read_and_check_command_state(rc_before, fc_before, fs_before, "DATA_BASELINE");
        payload = '{8'h00, RESERVED_IMAGE_SELECTION, 8'h00};
        ocp_stall_do_request_and_check_stall(0, OCP_CMD_RECOVERY_CTRL, payload.size(), payload,
            OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER, "DATA_DECODE_STALL", 1);
        ocp_stall_do_probe_and_check_all_tokens("DATA_DECODE");
        ocp_stall_do_read_and_check_device_status("DATA_DECODE_RETAINED_CODE");
        ocp_stall_do_read_and_check_device_status("DATA_DECODE_CODE_CLEAR");
        ocp_stall_do_read_and_check_command_state(rc_after, fc_after, fs_after, "DATA_AFTER");
        if ((rc_before != rc_after) || (fc_before != fc_after) ||
            (fs_before != fs_after))
            `uvm_error("OCP_STALL", "Rejected DATA-stage command changed command/FIFO state.")

        // Accepted CLEAR_FEATURE SETUP clears the prior STALL; its status stage may still STALL.
        payload = '{8'h00};
        ocp_stall_do_request_and_check_stall(0, RESERVED_COMMAND, payload.size(), payload,
            OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND, "CLEAR_FEATURE_PRECONDITION");
        ocp_stall_do_clear_feature_and_check_recovery();

        // Preserve the local first-error-wins contract across a second invalid request.
        ocp_stall_do_request_and_check_stall(0, RESERVED_COMMAND, payload.size(), payload,
            OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND, "NEW_INVALID_FIRST");
        ocp_stall_do_request_and_check_stall(0, OCP_CMD_RECOVERY_CTRL, payload.size(), payload,
            OCP_PROTOCOL_ERROR_LENGTH, "NEW_INVALID_SECOND");
        ocp_stall_do_probe_and_check_all_tokens("NEW_INVALID_REENTRY");
        ocp_stall_do_read_and_check_device_status("NEW_INVALID_FIRST_CODE");
        ocp_stall_do_read_and_check_device_status("NEW_INVALID_CLEAR_NO_DEFERRED_CODE");
        ocp_stall_do_final_read_and_check_completion("PERSISTENT_STALL");
        uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(
            host_agent_h.prot, raw_response_callback);
    endtask
endclass

`endif
