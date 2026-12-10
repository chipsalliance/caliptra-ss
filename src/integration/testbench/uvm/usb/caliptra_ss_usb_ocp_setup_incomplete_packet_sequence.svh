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

`ifndef CALIPTRA_SS_USB_OCP_SETUP_INCOMPLETE_PACKET_SEQUENCE_SVH
`define CALIPTRA_SS_USB_OCP_SETUP_INCOMPLETE_PACKET_SEQUENCE_SVH

// Public USB2 LINK service. The original dequeued packet is never cloned or
// shortened. No packet exception or reconstructed CRC participates in injection.
class caliptra_ss_usb_setup_packet_abort_seq extends svt_usb_link_service_base_sequence;
    `uvm_object_utils(caliptra_ss_usb_setup_packet_abort_seq)
    svt_usb_packet original_packet;
    svt_usb_link_service service_item;
    caliptra_ss_usb_setup_incomplete_context observation;
    logic completed = 0;
    logic active_at_dispatch = 0;
    function new(string name = "caliptra_ss_usb_setup_packet_abort_seq");
        super.new(name);
    endfunction
    virtual task body();
        super.body();
        service_item = new_item("active_setup_packet_abort");
        start_item(service_item);
        active_at_dispatch = observation.evidence_valid && observation.trigger_ready &&
            (original_packet == observation.original_packet) &&
            !original_packet.end_event.is_on() && !observation.packet_ended &&
            !observation.physical_eop && (observation.physical_bytes.size() >= 3) &&
            (observation.physical_bytes.size() < 9);
        if (!active_at_dispatch)
            `uvm_error("SETUP_INCOMPLETE_INJECTION_GAP",
                "PACKET_ABORT arbitration was late/unqualified; no active injection credit")
        service_item.service_type = svt_usb_link_service::PACKET_ABORT;
        service_item.packet = original_packet;
        service_item.link_service_delay = 0;
        observation.dispatched = 1;
        observation.inject_at = $realtime;
        `uvm_info("SETUP_INCOMPLETE_DISPATCH", $sformatf(
            "gen=%0d original=%0d dispatch=%0t active=%b completedPHYBytes=%p",
            observation.generation, original_packet.get_inst_id(),
            observation.inject_at, active_at_dispatch, observation.physical_bytes), UVM_NONE)
        finish_item(service_item);
        `uvm_info("SETUP_INCOMPLETE_SERVICE", $sformatf(
            "stage=SUBMITTED gen=%0d service=%0d original=%0d time=%0t end_event=%b status=%s; NOT completion proof",
            observation.generation, service_item.get_inst_id(), original_packet.get_inst_id(),
            $realtime, service_item.end_event.is_on(), service_item.status.name()), UVM_NONE)
        // Service completion is separate from sequencer acknowledgement and
        // does not establish packet termination or PHY queue retirement.
        service_item.end_event.wait_on();
        completed = 1;
    endtask
endclass

// Cleanup only, never an alternate injection experiment. A protocol abort
// occurring while PHY delivery is outstanding is reported as interference.
class caliptra_ss_usb_setup_incomplete_cleanup_seq extends svt_usb_protocol_service_base_sequence;
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_cleanup_seq)
    logic [6:0] target_address;
    logic flush;
    logic completed = 0;
    int returned;
    function new(string name = "caliptra_ss_usb_setup_incomplete_cleanup_seq");
        super.new(name);
    endfunction
    virtual task body();
        svt_usb_protocol_service item;
        super.body();
        item = new_item("retire_incomplete_setup");
        start_item(item);
        item.service_type = svt_usb_protocol_service::CMD;
        item.protocol_command_type = flush ?
            svt_usb_protocol_service::USB_FLUSH_UNSTARTED_TRANSFERS :
            svt_usb_protocol_service::USB_ABORT_CURRENT_TRANSFER;
        item.device_address = target_address;
        item.endpoint_number = 0;
        item.direction = svt_usb_types::OUT; // Ignored for a CONTROL endpoint.
        item.ustream_id = 0;
        item.force_immediate_abort = 1;
        finish_item(item);
        `uvm_info("SETUP_INCOMPLETE_CLEANUP", $sformatf(
            "flush=%b submittedItem=%0d finishItem=%0t end_event=%b status=%s preliminaryReturn=%0d",
            flush, item.get_inst_id(), $realtime, item.end_event.is_on(),
            item.status.name(), item.return_status), UVM_NONE)
        // Sequence acknowledgement alone is not public service-ended evidence.
        // Never classify the default return_status before that notification.
        item.end_event.wait_on();
        returned = item.return_status;
        completed = 1;
    endtask
endclass

// A separately owned submission sequence allows its waiter to be cancelled on
// timeout without stop_sequences(), or killing a VIP worker/SOF process scope.
class caliptra_ss_usb_setup_incomplete_submit_seq extends uvm_sequence #(svt_usb_transfer);
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_submit_seq)
    svt_usb_transfer request;
    logic completed = 0;
    function new(string name = "caliptra_ss_usb_setup_incomplete_submit_seq");
        super.new(name);
    endfunction
    virtual task body();
        svt_usb_transfer response;
        start_item(request);
        finish_item(request);
        // Keep the owner registered until its routed response is consumed.
        get_response(response, request.get_transaction_id());
        if (response == null)
            `uvm_error("SETUP_INCOMPLETE_SUBMIT_RESPONSE", "Owned submission received a null response")
        else if ((response.get_sequence_id() !== request.get_sequence_id()) ||
                 (response.get_transaction_id() !== request.get_transaction_id()))
            `uvm_error("SETUP_INCOMPLETE_SUBMIT_RESPONSE", "Owned submission response routing mismatch")
        else begin
            `uvm_info("SETUP_INCOMPLETE_SUBMIT_RESPONSE", $sformatf(
                "request=%0d response=%0d sequence=%0d transaction=%0d consumed=%0t",
                request.get_inst_id(), response.get_inst_id(), response.get_sequence_id(),
                response.get_transaction_id(), $realtime), UVM_NONE)
            completed = 1;
        end
    endtask
endclass

// USB 2.0 8.5.3/8.7.1: corrupted SETUP is discarded without handshake.
// Local streaming-boot contract 7.1: only successful complete eight-byte
// SETUP advances generation/owner. Neither rule licenses inferring delivered
// missing EOP from model abort/completion notifications.
class caliptra_ss_usb_ocp_setup_incomplete_packet_sequence
    extends caliptra_ss_usb_ocp_setup_base_sequence;
    `uvm_object_utils(caliptra_ss_usb_ocp_setup_incomplete_packet_sequence)
    localparam time START_BUDGET = 5us;
    localparam time INJECT_BUDGET = 1us;
    localparam time OBSERVE_BUDGET = 2us;
    localparam time RETIRE_BUDGET = 20us;
    localparam time QUIET_BUDGET = 2us;
    localparam time SNAPSHOT_BUDGET = 100us;
    protected caliptra_ss_usb_setup_incomplete_context observation;
    protected virtual caliptra_ss_usb_supersession_csr_if csr;
    protected int attempts, injections, recoveries;

    function new(string name = "caliptra_ss_usb_ocp_setup_incomplete_packet_sequence");
        super.new(name);
    endfunction

    protected task read_debug(output logic [31:0] value);
        logic [1:0] response;
        logic done;
        done = 0;
        csr.enabled = 1;
        fork : bounded_debug
            begin
                csr.ocp_supersession_do_csr_access(1, 0, '0, value, response);
                done = 1;
            end
            #(RETIRE_BUDGET);
        join_any
        disable bounded_debug;
        csr.enabled = 0;
        if (!done || (response !== 2'b00) || $isunknown(value))
            `uvm_fatal("SETUP_INCOMPLETE_CSR", "Diagnostic AXI read unavailable/non-OKAY/unknown")
        if (value[31:13] !== 19'd0)
            `uvm_error("SETUP_INCOMPLETE_CSR", "SETUP_DEBUG reserved bits are nonzero")
    endtask

    protected task checked_valid_request(input logic ocp, input string label);
        svt_usb_transfer request;
        request = ocp_setup_configure_request(ocp, label);
        ocp_setup_arm_scenario(ocp ? 11 : 9);
        `uvm_info("SETUP_INCOMPLETE_RECOVERY", $sformatf(
            "%s start=%0t header=%016h", label, $realtime,
            mixed_checker.ocp_supersession_get_setup_line(request)), UVM_NONE)
        fork
            ocp_setup_do_request_and_check_result(
                request, 0, svt_usb_transfer::DATA_STAGE, label);
            begin
                if (!ocp) ocp_setup_check_and_release_legacy(0);
            end
        join
        if (ocp) transfers_issued++;
        ocp_setup_check_request(0, request, ocp, 1, 1);
        mixed_checker.ocp_supersession_check_window(1);
        if (!mixed_checker.last_window_valid)
            `uvm_error("SETUP_INCOMPLETE_RECOVERY", "Valid reference/recovery failed exact boundary checks")
        `uvm_info("SETUP_INCOMPLETE_RECOVERY", $sformatf(
            "%s end=%0t valid=%b", label, $realtime, mixed_checker.last_window_valid), UVM_NONE)
    endtask

    protected task cleanup_service(input logic flush, output logic safe, output int returned);
        caliptra_ss_usb_setup_incomplete_cleanup_seq service_seq;
        returned = -1;
        service_seq = caliptra_ss_usb_setup_incomplete_cleanup_seq::type_id::create(
            flush ? "flush_setup_queue" : "retire_setup_transfer");
        service_seq.target_address = dev_addr_v;
        service_seq.flush = flush;
        // Only the wait is in the bounded scope, not the VIP service call.
        fork
            service_seq.start(host_agent_h.prot_service_sequencer);
        join_none
        fork : bounded_cleanup_wait
            wait (service_seq.completed === 1'b1);
            #(RETIRE_BUDGET);
        join_any
        disable bounded_cleanup_wait;
        safe = service_seq.completed === 1'b1;
        if (!safe) begin
            service_seq.kill();
            `uvm_error("SETUP_INCOMPLETE_RETIRE",
                "Cleanup service timeout; killed only this sequence, queue retirement NOT established")
        end else begin
            returned = service_seq.returned;
            `uvm_info("SETUP_INCOMPLETE_CLEANUP", $sformatf(
                "gen=%0d flush=%b return=%0d time=%0t",
                scenario_generation, flush, service_seq.returned, $realtime), UVM_NONE)
            if ((flush && (service_seq.returned != 0)) ||
                (!flush && !(service_seq.returned inside {0, 1}))) begin
                // This serialized test never queues additional requests.
                safe = 0;
                `uvm_error("SETUP_INCOMPLETE_RETIRE", "Unexpected cleanup return or hidden queued transfer")
            end
        end
    endtask

    protected task characterize_notifications(output logic available);
        bit found;
        // Use the fixture's existing generation-qualified snapshot after the
        // USB activity retires. Its progress mailbox alone is not a live IRQ
        // counter during a non-dispatching characterization epoch.
        ocp_setup_issue_mcu_command(observer_vif.MCU_COMMAND_PUBLISH_BASELINE);
        observer_vif.receive_snapshot(observer_vif.SNAPSHOT_STATE_BASELINE,
            command_generation, SNAPSHOT_BUDGET, found);
        available = found && observer_vif.snapshot_valid &&
            (observer_vif.snapshot_generation === command_generation) &&
            (observer_vif.snapshot_state === observer_vif.SNAPSHOT_STATE_BASELINE);
        if (!available) begin
            `uvm_error("SETUP_INCOMPLETE_FIRMWARE", "Generation-qualified characterization snapshot unavailable")
            return;
        end
        if ((observer_vif.get_snapshot_field(17) !== 32'd2) ||
            $isunknown({observer_vif.get_snapshot_field(11),
                        observer_vif.get_snapshot_field(16)})) begin
            available = 0;
            `uvm_error("SETUP_INCOMPLETE_FIRMWARE", "Unknown notification/dispatch count or wrong fixture ABI")
        end
        // Characterize actual malformed notification behavior without imposing
        // a new raw IRQ, SETUP-level, SRAM-preservation or descriptor rule.
        `uvm_info("SETUP_INCOMPLETE_FIRMWARE", $sformatf(
            "targetGen=%0d snapshotGen=%0d time=%0t notifications=%0d dispatches=%0d OUT=%0d IN=%0d DEVCMDSTAT=%08h INTSTAT=%08h INTEN=%08h setupSRAM=%08h_%08h",
            scenario_generation, command_generation, $realtime,
            observer_vif.get_snapshot_field(11), observer_vif.get_snapshot_field(16),
            observer_vif.get_snapshot_field(14), observer_vif.get_snapshot_field(15),
            observer_vif.get_snapshot_field(7), observer_vif.get_snapshot_field(8),
            observer_vif.get_snapshot_field(9), observer_vif.get_snapshot_field(2),
            observer_vif.get_snapshot_field(1)), UVM_NONE)
        if (observer_vif.get_snapshot_field(16) !== 32'd0)
            `uvm_error("SETUP_INCOMPLETE_FIRMWARE", "Non-dispatching fixture epoch unexpectedly dispatched work")
    endtask

    protected task one_candidate(input logic ocp_looking, output logic safe);
        svt_usb_transfer request;
        svt_usb_transfer cleanup_target;
        svt_usb_packet active_packets[$];
        caliptra_ss_usb_setup_incomplete_submit_seq submit_seq;
        caliptra_ss_usb_setup_packet_abort_seq abort_seq;
        int unsigned saved_timeout, saved_error, saved_nak, saved_stall;
        logic [31:0] debug_before, debug_after;
        logic cleanup_ok, flush_ok, retired, snapshot_available;
        logic cleanup_was_active, command_abort_qualified;
        logic [15:0] cleanup_generation;
        realtime cleanup_started_at;
        int pending_descriptors, abort_return, flush_return;
        string label;
        label = ocp_looking ? "OCP_LOOKING_PACKET_ABORT" : "LEGACY_PACKET_ABORT";
        safe = 1;
        checked_valid_request(ocp_looking, {label, "_NORMAL_REFERENCE"});
        read_debug(debug_before);
        // One original attempt; no normally repaired or full retry may replace
        // it. Both callback guards still report every attempted retry as error.
        saved_timeout = usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_timeout;
        saved_error = usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_error;
        saved_nak = usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_nak;
        saved_stall = usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_stall;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_timeout = 0;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_error = 0;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_nak = 0;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_stall = 0;
        host_agent_h.reconfigure(usb_cfg);
        request = ocp_setup_configure_request(ocp_looking, label);
        // Existing non-dispatching firmware characterization epoch; its IRQ
        // count is diagnostic, not an invented malformed-IRQ requirement.
        scenario_id = 8;
        scenario_generation = command_generation + 1;
        ocp_setup_issue_mcu_command(CMD_ARM, scenario_id);
        ocp_setup_check_mcu_state(STATE_READY);
        mixed_checker.ocp_supersession_configure_characterization(scenario_generation, dev_addr_v);
        observation.arm(scenario_generation, dev_addr_v,
            mixed_checker.ocp_supersession_get_setup_line(request));
        attempts++;
        submit_seq = caliptra_ss_usb_setup_incomplete_submit_seq::type_id::create("single_setup");
        submit_seq.request = request;
        fork
            submit_seq.start(p_sequencer.xfer_sequencer);
        join_none
        // Callback functions only update persistent evidence. This independent
        // controller owns all blocking sequence/service operations.
        fork : bounded_start_wait
            wait (observation.trigger_ready === 1'b1);
            #(START_BUDGET);
        join_any
        disable bounded_start_wait;
        if (!observation.evidence_valid || !observation.trigger_ready || observation.packet_ended ||
            (observation.original_packet == null) || observation.physical_eop ||
            (observation.physical_bytes.size() >= 9)) begin
            `uvm_error("SETUP_INCOMPLETE_INJECTION_GAP",
                "No bounded original active DATA0 with completed initial PHY byte evidence; not injected")
        end else if (observation.original_packet.end_event.is_on()) begin
            `uvm_error("SETUP_INCOMPLETE_INJECTION_GAP",
                "Original packet already ended at service dispatch; no pre-TX/late-abort credit")
        end else begin
            abort_seq = caliptra_ss_usb_setup_packet_abort_seq::type_id::create("packet_abort");
            abort_seq.original_packet = observation.original_packet;
            abort_seq.observation = observation;
            `uvm_info("SETUP_INCOMPLETE_INJECT", $sformatf(
                "%s gen=%0d packet=%0d SOPdescCompleted=%0t initial=%0t controller=%0t completedBytes=%p nativeByte=%0g..%0g linkEOP=%b",
                label, scenario_generation, observation.original_packet.get_inst_id(),
                observation.sop_at, observation.initial_bytes_at, $realtime,
                observation.physical_bytes, observation.initial_native_start,
                observation.initial_native_end, observation.link_eop), UVM_NONE)
            fork
                abort_seq.start(host_agent_h.link_service_sequencer);
            join_none
            fork : bounded_abort_wait
                wait (abort_seq.completed === 1'b1);
                #(INJECT_BUDGET);
            join_any
            disable bounded_abort_wait;
            if (!abort_seq.completed) begin
                abort_seq.kill();
                safe = 0;
                `uvm_error("SETUP_INCOMPLETE_SERVICE",
                    "PACKET_ABORT service completion not qualified within 1 us; submission is not completion")
            end else begin
                if (abort_seq.active_at_dispatch) injections++;
                `uvm_info("SETUP_INCOMPLETE_SERVICE", $sformatf(
                    "stage=COMPLETED gen=%0d service=%0d completed=%0t end_event=%b service-status=%s; NOT missing-EOP proof",
                    scenario_generation, abort_seq.service_item.get_inst_id(), $realtime,
                    abort_seq.service_item.end_event.is_on(),
                    abort_seq.service_item.status.name()), UVM_NONE)
            end
        end
        #(OBSERVE_BUDGET);
        `uvm_info("SETUP_INCOMPLETE_OBSERVE", $sformatf(
            "%s gen=%0d observe=%0t linkBytes=%p completedPHYBytes=%p modelEOP=%b EOPat=%0t nextSOP=%0t packetEnd=%0t fwHeader=%08h fwCounts=%08h",
            label, scenario_generation, $realtime, observation.link_bytes,
            observation.physical_bytes, observation.physical_eop, observation.eop_at,
            observation.boundary_at, observation.packet_end_at,
            observer_vif.fw_snapshot_header, observer_vif.fw_snapshot_data), UVM_NONE)
        if (observation.dispatched &&
            ((observation.physical_bytes.size() < 3) ||
             (observation.physical_bytes.size() >= 11)))
            `uvm_error("SETUP_INCOMPLETE_INJECTION_GAP", "No callback-qualified partial original DATA0")
        if (observation.actual_transfer != null) begin
            if (caliptra_ss_usb_xfer_successful(observation.actual_transfer))
                `uvm_error("SETUP_INCOMPLETE_NATIVE", "Fault candidate completed successfully; injection unproven")
            if (!observation.bound_retired() && !observation.physical_eop &&
                (observation.boundary_at == 0))
                `uvm_error("SETUP_INCOMPLETE_RETIRE_INTERFERENCE",
                    "Cleanup begins with no observed model termination; later truncation cannot be attributed solely to LINK abort")
        end
        // Always attempt bounded cleanup, even after an injection gap.
        cleanup_target = observation.actual_transfer;
        cleanup_generation = observation.generation;
        cleanup_started_at = $realtime;
        cleanup_was_active = 0;
        if (cleanup_target != null)
            cleanup_was_active = (observation.armed === 1'b1) &&
                (observation.terminal_seen === 1'b0) &&
                (cleanup_target.end_event.is_on() === 1'b0);
        cleanup_service(0, cleanup_ok, abort_return);
        cleanup_service(1, flush_ok, flush_return);
        retired = 0;
        fork : bounded_retire_wait
            begin
                wait (submit_seq.completed === 1'b1);
                if (observation.actual_transfer != null) begin
                    wait (observation.terminal_seen === 1'b1);
                    observation.actual_transfer.end_event.wait_on();
                    if (!observation.bound_retired())
                        `uvm_error("SETUP_INCOMPLETE_RETIRE", "Unbound native terminal generation/object")
                    do begin
                        active_packets.delete();
                        observation.actual_transfer.get_started_not_ended_packets(active_packets);
                        if (active_packets.size() != 0) #1ns;
                    end while (active_packets.size() != 0);
                end else request.end_event.wait_on();
                retired = (observation.actual_transfer == null) ? 1 :
                          observation.bound_retired();
            end
            #(RETIRE_BUDGET);
        join_any
        disable bounded_retire_wait;
        if (!retired) begin
            submit_seq.kill();
            `uvm_error("SETUP_INCOMPLETE_RETIRE",
                "Submission/actual terminal hook/end_event/active packet retirement incomplete")
        end
        if (observation.actual_transfer != null) begin
            command_abort_qualified = (cleanup_ok === 1'b1) && (abort_return === 1) &&
                (cleanup_was_active === 1'b1) &&
                (cleanup_target == observation.actual_transfer) &&
                (cleanup_generation === scenario_generation) &&
                (observation.generation === cleanup_generation) &&
                (observation.bound_retired() === 1'b1) &&
                (observation.terminal_at >= cleanup_started_at);
            `uvm_info("SETUP_INCOMPLETE_NATIVE", $sformatf(
                "gen=%0d actual=%0d status=%s raw=%032h terminalGen=%0d terminalCount=%0d end_event=%b cleanupActual=%0d cleanupGen=%0d cleanupStart=%0t abortReturn=%0d flushReturn=%0d commandQualified=%b",
                scenario_generation, observation.actual_transfer.get_inst_id(),
                observation.actual_transfer.status.name(), observation.actual_transfer.results_status,
                observation.terminal_generation, observation.terminal_count,
                observation.actual_transfer.end_event.is_on(),
                (cleanup_target == null) ? 0 : cleanup_target.get_inst_id(),
                cleanup_generation, cleanup_started_at, abort_return, flush_return,
                command_abort_qualified), UVM_NONE)
            // Public results_status bit 1 identifies a testbench CMD abort.
            // Only the accepted, bound cleanup command may expect exactly it.
            if ((observation.actual_transfer.status !== svt_sequence_item::ABORTED) ||
                (command_abort_qualified ?
                    (observation.actual_transfer.results_status !== 128'h2) :
                    (observation.actual_transfer.results_status !== 128'd0)) ||
                ((abort_return === 1) && !command_abort_qualified))
                `uvm_error("SETUP_INCOMPLETE_NATIVE", "Non-clean native abort result; inspect original VIP diagnostics")
        end
        if (ocp_looking) transfers_issued++;
        #(QUIET_BUDGET);
        pending_descriptors = 0;
        foreach (observation.target_descriptors[i])
            if (!observation.completed_data_ids.exists(
                observation.target_descriptors[i].get_inst_id())) pending_descriptors++;
        foreach (observation.token_descriptors[i])
            if (!observation.completed_data_ids.exists(
                observation.token_descriptors[i].get_inst_id())) pending_descriptors++;
        if (pending_descriptors != 0)
            `uvm_error("SETUP_INCOMPLETE_RETIRE", "Target descriptor queue completion remains unproven")
        safe &= cleanup_ok && flush_ok && retired && (pending_descriptors == 0);
        if ((observation.bindings != 1) || (observation.token_dequeues != 1) ||
            (observation.data_dequeues != 1) || (observation.blocked_packets != 0) ||
            (mixed_checker.char_setup_tokens != 1) ||
            (mixed_checker.char_data0_packets > 1) || (mixed_checker.char_other_tx != 0))
            `uvm_error("SETUP_INCOMPLETE_INVENTORY", "Unbound/duplicate/repaired/missing target packet activity")
        // A truly corrupt SETUP returns NO handshake, not merely no ACK
        // (USB 2.0 8.5.3). This is a candidate check, not stimulus qualification.
        if ((mixed_checker.char_handshakes != 0) || (mixed_checker.char_rx_other != 0))
            `uvm_error("SETUP_INCOMPLETE_RESPONSE", "Device response during corrupt/incomplete candidate")
        mixed_checker.active = 0;
        mixed_checker.characterizing = 0;
        observation.retire();
        characterize_notifications(snapshot_available);
        safe &= snapshot_available;
        read_debug(debug_after);
        if (debug_after !== debug_before)
            `uvm_error("SETUP_INCOMPLETE_CSR",
                "Generation/owner changed during candidate; qualify delivery before alleging a DUT violation")
        `uvm_info("SETUP_INCOMPLETE_RETIRE", $sformatf(
            "%s gen=%0d retired=%0t safe=%b pendingDescriptors=%0d cancelledDescriptors=%0d debug=%08h/%08h",
            label, scenario_generation, observation.retired_at, safe,
            pending_descriptors, observation.cancelled_descriptors, debug_after, debug_before), UVM_NONE)
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_timeout = saved_timeout;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_error = saved_error;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_nak = saved_nak;
        usb_cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_stall = saved_stall;
        host_agent_h.reconfigure(usb_cfg);
        if (safe) begin
            checked_valid_request(0, {label, "_VALID_RECOVERY"});
            if (mixed_checker.last_window_valid) recoveries++;
        end else
            `uvm_error("SETUP_INCOMPLETE_RECOVERY_GAP",
                "No safe protocol retirement; no further USB submission, normal MCU STOP/halt/drain retained")
    endtask

    virtual task body();
        logic safe;
        ocp_setup_do_initialize_and_check_capabilities();
        if (!uvm_config_db#(caliptra_ss_usb_setup_incomplete_context)::get(
            null, "", "usb_setup_incomplete_context", observation) ||
            !uvm_config_db#(virtual caliptra_ss_usb_supersession_csr_if)::get(
                null, "uvm_test_top.env", "usb_supersession_csr_if", csr))
            `uvm_fatal("SETUP_INCOMPLETE_BIND", "Test-local callback context or existing AXI adapter absent")
        csr.ocp_supersession_check_csr_map();
        one_candidate(0, safe);
        if (safe) one_candidate(1, safe);
        ocp_setup_publish_transfer_count();
        uvm_config_db#(bit)::set(null, "", "usb_setup_incomplete_stimulus_completed",
            safe && (attempts == 2) && (injections == 2) && (recoveries == 2));
        `uvm_info("SETUP_INCOMPLETE_SUMMARY", $sformatf(
            "attempts=%0d dispatches=%0d recoveries=%0d; DUT-facing missing-termination coverage=UNPROVEN",
            attempts, injections, recoveries), UVM_NONE)
    endtask
endclass
`endif
