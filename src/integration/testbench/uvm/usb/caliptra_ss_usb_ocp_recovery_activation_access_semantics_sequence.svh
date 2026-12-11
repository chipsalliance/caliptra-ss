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

`ifndef CALIPTRA_SS_USB_OCP_RECOVERY_ACTIVATION_ACCESS_SEMANTICS_SEQUENCE_SV
`define CALIPTRA_SS_USB_OCP_RECOVERY_ACTIVATION_ACCESS_SEMANTICS_SEQUENCE_SV

// =============================================================================
// caliptra_ss_usb_ocp_recovery_activation_access_semantics_sequence
//
// Verifies the stored-level semantics of the OCP Recovery v1.1 Sec 9.2
// RECOVERY_CTRL.ACTIVATE field. The architectural activation indication is
// high whenever the stored field is 0x0F and low for every other value,
// regardless of whether USB or firmware wrote the field.
//
// Choreography:
//  1. Initialize transport. Wait firmware READY.
//  2. Firmware writes ACTIVATE=0x0F; require stored readback, high level, and
//     a positive edge. Firmware then clears it; require stored zero and low.
//  3. Initiate recovery: RECOVERY_CTRL Activate=0, program FIFO image size 1,
//     write deterministic DWORD 0xC0DE0000.
//  4. USB writes ACTIVATE=0x0F; require stored readback, high level, and a
//     fresh edge from the prior low baseline.
//  5. Firmware rewrites ACTIVATE=0x0F; require the level remains high.
//  6. Use a protocol-error set/clear handshake to release the final firmware
//     clear at a deterministic protocol-visible boundary.
//  7. Firmware writes ACTIVATE=0; require stored zero and low level.
//  8. USB writes 0x00, 0x0F and 0x00, then reserved activation values;
//     require deactivation, unsupported-parameter errors and no activation.
// =============================================================================

class caliptra_ss_usb_ocp_recovery_activation_access_semantics_sequence
    extends caliptra_ss_usb_ocp_recovery_base_sequence;

    `uvm_object_utils(
        caliptra_ss_usb_ocp_recovery_activation_access_semantics_sequence)
    `uvm_declare_p_sequencer(svt_usb_virtual_sequencer)

    localparam int unsigned SEM_MAX_POLLS    = 2000;
    localparam time         SEM_POLL_PERIOD  = 1us;

    localparam int unsigned ACT_MAX_POLLS   = 500;
    localparam time         ACT_POLL_PERIOD = 1us;

    // How many times to confirm ACTIVATE=0x0F remains pending.
    localparam int unsigned ACTIVATE_CONFIRM_READS = 3;
    localparam logic [15:0] RA_ACTIVATION_ACK_GENERATION = 16'd1;
    // OCP Recovery v1.1 Sec 9.2: only 0x00 and 0x0F are defined.
    localparam bit [7:0] RESERVED_ACTIVATION_VALUES[4] =
        '{8'h01, 8'h0E, 8'h10, 8'hFF};

    // Deterministic FIFO DWORD; keep synchronized with the firmware check in
    // cptra_usb_ocp_recovery_activation_access_semantics.c.
    localparam bit [31:0] ACT_FIFO_DWORD = 32'hC0DE0000;

    localparam int unsigned SVT_USB_RESULTS_STALL_BIT = 4;
    protected bit ra_last_xfer_stalled;

    function new(string name =
        "caliptra_ss_usb_ocp_recovery_activation_access_semantics_sequence");
        super.new(name);
    endfunction

    protected virtual function void ocp_note_xfer_completed(
        input svt_usb_transfer request,
        input caliptra_ss_usb_ocp_xfer_result_e result);

        bit [`SVT_USB_RESULTS_STATUS_SIZE - 1:0] expected_stall_results;

        super.ocp_note_xfer_completed(request, result);
        expected_stall_results = '0;
        expected_stall_results[SVT_USB_RESULTS_STALL_BIT] = 1'b1;
        ra_last_xfer_stalled = 1'b0;
        if (request != null) begin
            // SVT reports a USB 2.0 STALL as ABORTED with only result bit 4.
            ra_last_xfer_stalled =
                (result == OCP_XFER_ABORTED) &&
                (request.status === svt_sequence_item::ABORTED) &&
                (request.results_status === expected_stall_results);
        end
    endfunction

    protected virtual task ocp_ra_poll_fw_state(
        input logic [7:0] target_state,
        input string      label);

        bit found;
        sem_vif.wait_for_fw_state_bounded(
            target_state, SEM_MAX_POLLS, SEM_POLL_PERIOD, found);
        if (!found) begin
            `uvm_fatal("RA_SEM_SEQ",
                $sformatf("%s: firmware state 0x%02h not observed within timeout.",
                          label, target_state))
        end
    endtask

    protected virtual task ocp_ra_poll_fw_post_ra_nonzero();
        bit found;

        found = 1'b0;
        for (int unsigned i = 0; i < SEM_MAX_POLLS; i++) begin
            if ((sem_vif.get_fw_state() ===
                    RA_SEM_STATE_FW_NONZERO_AFTER_RA) ||
                (sem_vif.get_fw_state() ===
                    RA_SEM_STATE_FW_ZERO_ARMED)) begin
                found = 1'b1;
                break;
            end
            #(SEM_POLL_PERIOD);
        end
        if (!found) begin
            `uvm_fatal("RA_SEM_SEQ",
                "Firmware did not complete the post-RA ACTIVATE=0x0F write.")
        end
    endtask

    // -------------------------------------------------------------------------
    // ocp_ra_do_read_activate_and_check_length: read RECOVERY_CTRL and return ACTIVATE byte.
    // -------------------------------------------------------------------------
    protected virtual task ocp_ra_do_read_activate_and_check_length(
        output logic [7:0] activate_out,
        input  string      label);
        caliptra_ss_usb_ocp_xfer_result_e ignored_result;

        bit [7:0] resp[$];
        activate_out = 8'hFF;
        ocp_do_read(OCP_CMD_RECOVERY_CTRL, resp, ignored_result, label);
        if (resp.size() < (OCP_OFF_RC_ACTIVATE + 1)) begin
            `uvm_error("RA_SEM_SEQ",
                $sformatf("%s: RECOVERY_CTRL response too short (%0d bytes).",
                          label, resp.size()))
            return;
        end
        activate_out = resp[OCP_OFF_RC_ACTIVATE];
    endtask

    // -------------------------------------------------------------------------
    // Wait for the exact stored-value level rather than sampling in the same
    // delta cycle as a firmware state publication.
    // -------------------------------------------------------------------------
    protected virtual task ocp_ra_poll_recovery_image_activated_level(
        input  bit expected_level,
        output bit reached_out);

        reached_out = 1'b0;
        for (int unsigned i = 0; i < ACT_MAX_POLLS; i++) begin
            if (sem_vif.recovery_image_activated === expected_level) begin
                reached_out = 1'b1;
                return;
            end
            #(ACT_POLL_PERIOD);
        end
    endtask

    protected virtual task ocp_ra_do_write_and_check_activation(
        input bit activate,
        input string label);

        logic [7:0] stored_activate;
        bit reached;
        bit [7:0] expected_activate;

        expected_activate = activate ? OCP_RC_ACTIVATE_CODE : 8'h00;
        sem_vif.clear_recovery_image_activated_seen();
        ocp_do_recovery_ctrl_write(
            8'h00, OCP_RC_IMAGE_SEL_NONE, activate, label);
        ocp_ra_do_read_activate_and_check_length(
            stored_activate, {label, "_READBACK"});
        if (stored_activate !== expected_activate) begin
            `uvm_error("RA_SEM_SEQ",
                $sformatf("%s ACTIVATE=0x%02h, expected 0x%02h.",
                          label, stored_activate, expected_activate))
        end
        ocp_ra_poll_recovery_image_activated_level(activate, reached);
        if (!reached ||
            (activate && !sem_vif.recovery_image_activated_seen)) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                $sformatf("%s activation level or fresh assertion is incorrect.",
                          label))
        end
    endtask

    protected virtual task ocp_ra_do_check_deactivation_and_reserved_values();
        bit [7:0] payload[$];
        caliptra_ss_usb_ocp_xfer_result_e result;
        logic [7:0] stored_activate;
        bit reached;
        string label;

        // Firmware has finished its writes. These transitions are USB-owned.
        ocp_ra_do_write_and_check_activation(0, "CMD006B_RA_ZERO");
        ocp_ra_do_write_and_check_activation(1, "CMD006B_RA_ACTIVATE");
        ocp_ra_do_write_and_check_activation(0, "CMD006B_RA_DEACTIVATE");
        sem_vif.clear_recovery_image_activated_seen();

        foreach (RESERVED_ACTIVATION_VALUES[i]) begin
            label = $sformatf("CMD006B_RESERVED_%02h",
                              RESERVED_ACTIVATION_VALUES[i]);
            ocp_prepare_recovery_ctrl_payload(
                8'h00, OCP_RC_IMAGE_SEL_NONE, 0, payload);
            payload[OCP_OFF_RC_ACTIVATE] = RESERVED_ACTIVATION_VALUES[i];
            ocp_do_write(OCP_CMD_RECOVERY_CTRL, payload, result, label, 0);
            if (xfer_wait_timed_out || !ra_last_xfer_stalled) begin
                `uvm_error("RA_SEM_SEQ",
                    $sformatf("%s requires STALL; native result=%s.",
                              label, result.name()))
            end
            ocp_do_read_and_check_protocol_error(
                OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER, label);
            ocp_ra_do_read_activate_and_check_length(
                stored_activate, {label, "_READBACK"});
            // Rejection does not require rollback of accepted scalar DATA.
            if (stored_activate === OCP_RC_ACTIVATE_CODE) begin
                `uvm_error("RA_SEM_SEQ",
                    $sformatf("%s stored the activation code.", label))
            end
            ocp_ra_poll_recovery_image_activated_level(0, reached);
            if (!reached || sem_vif.recovery_image_activated_seen) begin
                `uvm_error("OCP_ACTIVATION_LEVEL",
                    $sformatf("%s asserted activation.", label))
            end
        end
        ocp_ra_do_write_and_check_activation(0, "CMD006B_LEGAL_CONTINUATION");
        `uvm_info("RA_SEM_SEQ",
            "OCP_CMD_006B complete: USB activation, deactivation and four reserved values checked.",
            UVM_NONE)
    endtask

    virtual task body();
        caliptra_ss_usb_ocp_xfer_result_e ignored_result;
        bit [15:0]  agent_caps;
        bit [7:0]   cms_count;
        bit [7:0]   heartbeat_period;
        bit [7:0]   activate_val;
        bit         reached;
        bit [7:0]   payload[$];
        bit [7:0]   device_status[$];
        caliptra_ss_usb_ocp_xfer_result_e result;

        if (!ocp_configure_sem_vif()) return;

        ocp_do_initialize_and_check_transport();
        ocp_do_read_and_check_prot_cap(agent_caps, cms_count, heartbeat_period);
        sem_vif.clear_i3c_recovery_seen();
        if (sem_vif.i3c_recovery_image_activated !== 1'b0) begin
            `uvm_fatal("OCP_ACTIVATION_LEVEL",
                "I3C image-activated source is not quiescent for USB route validation.")
        end

        // Wait firmware READY.
        ocp_ra_poll_fw_state(RA_SEM_STATE_READY, "RA_SEM_READY");
        `uvm_info("RA_SEM_SEQ", "Firmware READY observed.", UVM_NONE)
        ocp_ra_poll_recovery_image_activated_level(1'b0, reached);
        if (!reached) begin
            `uvm_fatal("OCP_ACTIVATION_LEVEL",
                "Activation level was not low before the first firmware 0x0F write.")
        end
        sem_vif.clear_recovery_image_activated_seen();

        // Program IMAGE_SIZE as a protocol-visible start trigger for firmware.
        // Data is not pushed until the pre-RA level checks end.
        ocp_do_fifo_ctrl_write(8'h00, 1'b0, 32'd1,
                                 "RA_SEM_FIFO_START_TRIGGER");

        ocp_ra_poll_fw_state(RA_SEM_STATE_FW_NONZERO_STORED_PRE,
                      "RA_SEM_FW_NONZERO_PRE");
        ocp_ra_do_read_activate_and_check_length(
            activate_val, "RA_SEM_RC_FW_NONZERO_PRE");
        if (activate_val !== OCP_RC_ACTIVATE_CODE) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                $sformatf("Firmware pre-RA ACTIVATE readback=0x%02h expected 0x%02h.",
                          activate_val, OCP_RC_ACTIVATE_CODE))
        end
        ocp_ra_poll_recovery_image_activated_level(1'b1, reached);
        if (!reached || !sem_vif.recovery_image_activated_seen) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Firmware pre-RA ACTIVATE=0x0F did not assert the activation level and edge.")
        end else begin
            `uvm_info("OCP_ACTIVATION_LEVEL",
                "Firmware pre-RA ACTIVATE=0x0F asserted the activation level.",
                UVM_NONE)
        end

        ocp_ra_poll_fw_state(RA_SEM_STATE_FW_PRE_RA_CLEARED, "RA_SEM_FW_PRE_CLEARED");
        ocp_ra_do_read_activate_and_check_length(
            activate_val, "RA_SEM_RC_FW_PRE_CLEARED");
        if (activate_val !== 8'h00) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                $sformatf("Firmware pre-RA clear readback=0x%02h expected 0x00.",
                          activate_val))
        end
        ocp_ra_poll_recovery_image_activated_level(1'b0, reached);
        if (!reached) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Firmware pre-RA ACTIVATE=0 did not deassert the activation level.")
        end
        sem_vif.clear_recovery_image_activated_seen();

        // -----------------------------------------------------------------
        // Initiate recovery: write RECOVERY_CTRL with Activate=0x00.
        // -----------------------------------------------------------------
        ocp_do_recovery_ctrl_write(8'h00, 8'h00, 1'b0, "RA_SEM_RC_INIT");

        // Write the deterministic one-DWORD image.
        payload = '{ACT_FIFO_DWORD[7:0],  ACT_FIFO_DWORD[15:8],
                    ACT_FIFO_DWORD[23:16], ACT_FIFO_DWORD[31:24]};
        ocp_do_write(OCP_CMD_INDIRECT_FIFO_DATA, payload, ignored_result, "RA_SEM_FIFO_DATA");

        // -----------------------------------------------------------------
        // USB write RECOVERY_CTRL ACTIVATE=0x0F.
        // -----------------------------------------------------------------
        ocp_do_recovery_ctrl_write(8'h00, 8'h00, 1'b1, "RA_SEM_RC_ACTIVATE");

        // -----------------------------------------------------------------
        // Wait RA_ACTIVATE_PENDING; confirm ACTIVATE=0x0F repeatedly.
        // -----------------------------------------------------------------
        ocp_ra_poll_fw_state(RA_SEM_STATE_RA_ACTIVATE_PENDING,
                      "RA_SEM_RA_PENDING");

        for (int unsigned i = 0; i < ACTIVATE_CONFIRM_READS; i++) begin
            ocp_ra_do_read_activate_and_check_length(activate_val,
                $sformatf("RA_SEM_ACTIVATE_CONFIRM_%0d", i));
            if (activate_val !== OCP_RC_ACTIVATE_CODE) begin
                `uvm_error("RA_SEM_SEQ",
                    $sformatf({"RECOVERY_CTRL ACTIVATE confirm read %0d: ",
                               "got 0x%02h expected 0x%02h (pending)."},
                              i, activate_val, OCP_RC_ACTIVATE_CODE))
            end
        end

        ocp_ra_poll_recovery_image_activated_level(1'b1, reached);
        if (!reached || !sem_vif.recovery_image_activated_seen) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Recovery Agent ACTIVATE=0x0F did not assert a fresh activation level and edge.")
        end else begin
            `uvm_info("OCP_ACTIVATION_LEVEL",
                "Recovery Agent ACTIVATE=0x0F asserted the activation level.",
                UVM_NONE)
        end

        // State 0x23 is held until these host observations are complete.
        // The generation-qualified reply confirms the subsequent firmware
        // rewrite/readback, not merely receipt of the command.
        if (sem_vif.get_fw_state() !== RA_SEM_STATE_RA_ACTIVATE_PENDING)
            `uvm_fatal("RA_SEM_SEQ",
                "Firmware advanced past pending activation before host acknowledgment.")
        `uvm_info("RA_SEM_SEQ",
            "Pending activation checks complete; releasing firmware rewrite.",
            UVM_NONE)
        ocp_issue_fw_command_and_wait(
            sem_vif.FW_COMMAND_FLOW_ADVANCE, RA_ACTIVATION_ACK_GENERATION,
            RA_SEM_STATE_FW_NONZERO_AFTER_RA, SEM_MAX_POLLS * SEM_POLL_PERIOD,
            "RA_SEM_PENDING_ACK", "RA_SEM_SEQ");
        `uvm_info("RA_SEM_SEQ",
            "Host acknowledged pending activation; firmware rewrite/readback completed.",
            UVM_NONE)

        // Rewriting the activation code while already high maintains the
        // stored-value level and does not require another edge.
        ocp_ra_poll_fw_post_ra_nonzero();
        ocp_ra_do_read_activate_and_check_length(
            activate_val, "RA_SEM_RC_FW_NONZERO_AFTER_RA");
        if (activate_val !== OCP_RC_ACTIVATE_CODE) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                $sformatf("Firmware post-RA ACTIVATE readback=0x%02h expected 0x%02h.",
                          activate_val, OCP_RC_ACTIVATE_CODE))
        end
        ocp_ra_poll_recovery_image_activated_level(1'b1, reached);
        if (!reached) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Firmware post-RA ACTIVATE=0x0F did not maintain the activation level.")
        end else begin
            `uvm_info("OCP_ACTIVATION_LEVEL",
                "Firmware post-RA ACTIVATE=0x0F maintained the activation level.",
                UVM_NONE)
        end

        // -----------------------------------------------------------------
        // Arm the firmware zero write with a protocol-visible handshake.
        // Firmware waits for PROT_ERROR set, publishes FW_ZERO_ARMED, and
        // waits for the RA DEVICE_STATUS read to clear it.
        // -----------------------------------------------------------------
        payload = '{8'h00};
        ocp_do_write(
            OCP_CMD_PROT_CAP, payload, result, "RA_SEM_ZERO_ARM_TRIGGER", 0);
        if (xfer_wait_timed_out || !ra_last_xfer_stalled) begin
            `uvm_fatal("RA_SEM_SEQ",
                "Pre-zero read-only PROT_CAP write did not terminate with only the expected STALL.")
        end

        ocp_ra_poll_fw_state(RA_SEM_STATE_FW_ZERO_ARMED, "RA_SEM_FW_ZERO_ARMED");
        ocp_ra_poll_recovery_image_activated_level(1'b1, reached);
        if (!reached) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Activation level deasserted before the firmware clear was released.")
        end

        // The RA read clears PROT_ERROR and releases firmware toward the zero
        // write. The exact DEVICE_STATUS length is checked by the command test;
        // this read is used only as the protocol-defined clear operation.
        ocp_do_read(
            OCP_CMD_DEVICE_STATUS, device_status, ignored_result, "RA_SEM_ZERO_ARM_RELEASE");

        // -----------------------------------------------------------------
        // Wait FW_ACTIVATE_CLEARED; verify RECOVERY_CTRL readback zero.
        // -----------------------------------------------------------------
        ocp_ra_poll_fw_state(RA_SEM_STATE_FW_ACTIVATE_CLEARED,
                       "RA_SEM_FW_CLEARED");

        ocp_ra_do_read_activate_and_check_length(activate_val, "RA_SEM_RC_POST_CLEAR");
        if (activate_val !== 8'h00) begin
            `uvm_error("RA_SEM_SEQ",
                $sformatf("RECOVERY_CTRL ACTIVATE=0x%02h after firmware zero-write, expected 0x00.",
                          activate_val))
        end else begin
            `uvm_info("RA_SEM_SEQ",
                "RECOVERY_CTRL ACTIVATE=0x00 confirmed after firmware zero-write.",
                UVM_NONE)
        end

        ocp_ra_poll_recovery_image_activated_level(1'b0, reached);
        if (!reached) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "Firmware ACTIVATE=0 did not deassert the activation level.")
        end else begin
            `uvm_info("OCP_ACTIVATION_LEVEL",
                "Firmware ACTIVATE=0 deasserted the activation level.",
                UVM_NONE)
        end

        ocp_ra_do_check_deactivation_and_reserved_values();

        if (sem_vif.i3c_recovery_image_activated_seen) begin
            `uvm_error("OCP_ACTIVATION_LEVEL",
                "I3C image-activated source asserted during USB route validation.")
        end

        ocp_poll_mcu_axi_idle("OCP_ACTIVATION_LEVEL");
        ocp_publish_transfer_count();

        `uvm_info("RA_SEM_SEQ",
            "OCP_SEM_003 complete: recovery activation stored-level semantics checked.",
            UVM_NONE)

    endtask

endclass

`endif // CALIPTRA_SS_USB_OCP_RECOVERY_ACTIVATION_ACCESS_SEMANTICS_SEQUENCE_SV
