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

`ifndef CALIPTRA_SS_USB_OCP_SETUP_TERMINATION_SEQUENCE_SVH
`define CALIPTRA_SS_USB_OCP_SETUP_TERMINATION_SEQUENCE_SVH

// Service-channel observation only; a remote TLM non-byte message need not
// traverse this callback. Report identity rather than assuming a copied item
// is the submitted request, or that ENDED and end_event coincide in scheduling.
class caliptra_ss_usb_termination_phy_callback extends svt_usb_physical_callback;
    `uvm_object_utils(caliptra_ss_usb_termination_phy_callback)
    svt_usb_physical_service request;
    logic [15:0] generation;

    function new(string name = "caliptra_ss_usb_termination_phy_callback");
        super.new(name);
    endfunction

    function void ocp_termination_log_phy_stage(
        input string stage, input svt_usb_physical component,
        input svt_usb_physical_service data, input int chan_id = -1,
        input logic drop_now = 1'bx);
        if ((request === null) || (data === null)) return;
        if ((data.get_inst_id() !== request.get_inst_id()) &&
            (data.physical_command !== request.physical_command)) return;
        `uvm_info("SETUP_TERMINATION_PHY_TRACE", $sformatf(
            "stage=%s at=%0t generation=%0d component=%s channel=%0d drop-now=%b same-object=%b request-object=%0d request-sequence=%0d request-transaction=%0d request-command=%s request-status=%s request-end=%b observed-object=%0d observed-sequence=%0d observed-transaction=%0d observed-command=%s observed-status=%s observed-end=%b",
            stage, $realtime, generation,
            (component === null) ? "SEQUENCE" : component.get_full_name(),
            chan_id, drop_now, data.get_inst_id() === request.get_inst_id(),
            request.get_inst_id(), request.get_sequence_id(), request.get_transaction_id(),
            request.physical_command.name(), request.status.name(), request.end_event.is_on(),
            data.get_inst_id(), data.get_sequence_id(), data.get_transaction_id(),
            data.physical_command.name(), data.status.name(), data.end_event.is_on()), UVM_NONE)
    endfunction

    virtual function void post_usb_20_physical_service_in_port_get(
        svt_usb_physical component, int chan_id, svt_usb_physical_service data, ref bit drop);
        ocp_termination_log_phy_stage("SERVICE_GET", component, data, chan_id, drop);
    endfunction

    virtual function void usb_20_service_in_ended(
        svt_usb_physical component, svt_usb_physical_service physical_service);
        ocp_termination_log_phy_stage("SERVICE_ENDED", component, physical_service);
    endfunction
endclass

// Keep the service's response owner registered through physical completion
// AND the caller's independent MCU/re-enumeration checks. Native responses
// need not be one-per-request: consume every response, without guessing a
// count or resizing/disabling the UVM response queue.
class caliptra_ss_usb_termination_reset_seq extends svt_usb_link_service_base_sequence;
    `uvm_object_utils(caliptra_ss_usb_termination_reset_seq)
    svt_usb_link_service request;
    logic submit_allowed = 0, physical_complete = 0;
    logic completion_checked = 0, release_owner = 0;
    int responses = 0;

    function new(string name = "caliptra_ss_usb_termination_reset_seq");
        super.new(name);
    endfunction

    virtual function void response_handler(uvm_sequence_item response);
        svt_usb_link_service native_response;
        if ((request == null) || !$cast(native_response, response) ||
            (native_response == null))
            `uvm_fatal("SETUP_TERMINATION_RESET_RESPONSE", "Null/wrong-type native reset response")
        if ((native_response.get_sequence_id() !== request.get_sequence_id()) ||
            (native_response.get_transaction_id() !== request.get_transaction_id()) ||
            (native_response.service_type !== svt_usb_link_service::LINK_20_PORT_COMMAND) ||
            (native_response.link_20_command_type !== svt_usb_link_service::USB_20_PORT_RESET))
            `uvm_fatal("SETUP_TERMINATION_RESET_RESPONSE", "Native reset response ownership/transaction mismatch")
        responses++;
        `uvm_info("SETUP_TERMINATION_RESET_RESPONSE", $sformatf(
            "request=%0d response=%0d sequence=%0d transaction=%0d consumed=%0t status=%s response-number=%0d",
            request.get_inst_id(), native_response.get_inst_id(),
            native_response.get_sequence_id(), native_response.get_transaction_id(),
            $realtime, native_response.status.name(), responses), UVM_NONE)
    endfunction

    virtual task body();
        super.body();
        // Documented inherited UVM API; delivery invokes the qualified
        // handler synchronously, including multiple native notifications.
        use_response_handler(1);
        request = new_item("termination_port_reset");
        wait (submit_allowed === 1'b1);
        start_item(request);
        if (!request.randomize() with {
            service_type == svt_usb_link_service::LINK_20_PORT_COMMAND;
            link_20_command_type == svt_usb_link_service::USB_20_PORT_RESET;
            prereq_link_20_state == svt_usb_types::ENABLED;
            link_service_delay_longint == 0;
            prereq_ltssm_delay_longint == 0;
        }) `uvm_fatal("SETUP_TERMINATION_RESET_RESPONSE", "Reset service randomization failed")
        finish_item(request);
        // Neither submission nor a response is physical reset completion.
        request.end_event.wait_on();
        wait (physical_complete === 1'b1);
        wait (responses > 0);
        if (request.status !== svt_sequence_item::ACCEPT)
            `uvm_fatal("SETUP_TERMINATION_RESET_RESPONSE", "Native reset service did not end ACCEPT")
        completion_checked = 1;
        // Caller holds the owner through the later, timed AXI/MCU checks,
        // not just the ENABLED event's scheduling slot. No VIP worker is killed.
        wait (release_owner === 1'b1);
    endtask
endclass

// Reuse real enumeration, but select the runtime bConfigurationValue rather
// than assuming configuration 1. USB 2.0 9.1/9.4.7/9.6.3.
class caliptra_ss_usb_ocp_setup_termination_init_sequence
    extends caliptra_ss_usb_init_sequence;
    `uvm_object_utils(caliptra_ss_usb_ocp_setup_termination_init_sequence)
    logic [7:0] configuration_value;
    logic reset_recovery_checked = 0;

    function new(string name = "caliptra_ss_usb_ocp_setup_termination_init_sequence");
        super.new(name);
    endfunction

    protected virtual task settle_before_enumeration();
        caliptra_ss_usb_supersession_checker recovery_checker;
        int sof_before, setup_before;
        realtime recovery_start;
        if (!uvm_config_db#(caliptra_ss_usb_supersession_checker)::get(
            null, "", "usb_supersession_checker", recovery_checker)) begin
            `uvm_error("SETUP_TERMINATION_RESET_RECOVERY", "Recovery observer unavailable")
            `uvm_fatal("SETUP_TERMINATION_RESET_RECOVERY", "Cannot qualify reset recovery")
        end
        reset_recovery_checked = 0;
        recovery_start = $realtime;
        sof_before = recovery_checker.observed_sofs;
        setup_before = recovery_checker.accepted_setups;
        // body() has waited for ENABLED and established SOF intent. Reuse
        // the single ordinary 20 us firmware settling delay, not trstrcy as
        // a post-ENABLED readiness delay. This is FUNCTIONAL qualification,
        // NOT the full USB 2.0 9.2.6.2 10 ms reset/resume recovery interval.
        super.settle_before_enumeration();
        // USB 2.0 8.4.3 spaces HS SOFs at 125 us, not 20 us. Require a
        // completed TX SOF newer than this post-reset baseline, even if the
        // barrier adds a microframe. The enclosing initial/re-enumeration
        // 100 ms watchdog bounds the wait; do not change SOF period timers.
        while (recovery_checker.observed_sofs <= sof_before) begin
            if ((recovery_checker.accepted_setups != setup_before) ||
                !((shared_status.link_usb_20_state === svt_usb_types::ENABLED) ||
                  (shared_status.link_usb_20_state === svt_usb_types::TRANSMIT))) begin
                `uvm_error("SETUP_TERMINATION_RESET_RECOVERY",
                    "Fresh-SOF barrier contains premature SETUP or lost the enabled link")
                `uvm_fatal("SETUP_TERMINATION_RESET_RECOVERY", "Functional reset qualification incomplete")
            end
            @(recovery_checker.observed_sofs or recovery_checker.accepted_setups or
              shared_status.link_usb_20_state);
        end
        if ((recovery_checker.observed_sofs <= sof_before) ||
            (recovery_checker.accepted_setups != setup_before) ||
            !((shared_status.link_usb_20_state === svt_usb_types::ENABLED) ||
              (shared_status.link_usb_20_state === svt_usb_types::TRANSMIT))) begin
            `uvm_error("SETUP_TERMINATION_RESET_RECOVERY",
                "Functional qualification lacks fresh SOF, contains premature SETUP, or lost the enabled link")
            `uvm_fatal("SETUP_TERMINATION_RESET_RECOVERY", "Functional reset qualification incomplete")
        end
        reset_recovery_checked = 1;
        `uvm_info("SETUP_TERMINATION_RESET_RECOVERY", $sformatf(
            "FUNCTIONAL_MODEL inherited-20us+fresh-SOF start=%0t qualified=%0t interval=%0t fresh-SOFs=%0d accepted-SETUP-delta=%0d link=%p; NOT full 10ms recovery or host-only firmware readiness",
            recovery_start, $realtime, $realtime - recovery_start,
            recovery_checker.observed_sofs - sof_before,
            recovery_checker.accepted_setups - setup_before, shared_status.link_usb_20_state), UVM_NONE)
        // The four teardown paths independently check MCU reset/Default
        // state before this hook. Real enumeration and runtime configuration
        // readbacks still follow; ENABLED/SOF alone is not firmware readiness.
    endtask

    protected task standard_request(input bit read_request,
        input logic [7:0] request, input logic [15:0] value,
        input logic [15:0] length, input string label);
        bit failed;
        do_control_xfer(
            .bm_request_type_dir(read_request ? svt_usb_types::DEVICE_TO_HOST :
                                               svt_usb_types::HOST_TO_DEVICE),
            .bm_request_type_type(svt_usb_types::STANDARD),
            .bm_request_type_recip(svt_usb_types::BMREQ_DEVICE),
            .brequest_val(request), .wvalue(value), .windex(0),
            .wlength(length), .device_addr(1), .label(label), .usb_cfg(usb_cfg));
        last_ctrl_seq_item.end_event.wait_on();
        check_xfer_status(last_ctrl_seq_item, label, length, failed);
        if (failed)
            `uvm_fatal("SETUP_TERMINATION_ENUM", "Runtime configuration request failed")
    endtask

    protected virtual task select_config_1();
        standard_request(1, 8'h08, 0, 1, "TERMINATION_UNCONFIGURED");
        if (last_ctrl_seq_item.payload.data[0] !== 8'h00)
            `uvm_error("SETUP_TERMINATION_ENUM", "Reset device was not in Address/unconfigured state")
        standard_request(1, 8'h06, 16'h0200, 9, "TERMINATION_CONFIG_HEADER");
        configuration_value = last_ctrl_seq_item.payload.data[5];
        if ((last_ctrl_seq_item.payload.data[0] !== 8'd9) ||
            (last_ctrl_seq_item.payload.data[1] !== 8'h02) ||
            $isunknown(configuration_value) || (configuration_value === 8'h00)) begin
            `uvm_error("SETUP_TERMINATION_ENUM", "Invalid runtime configuration header")
            `uvm_fatal("SETUP_TERMINATION_ENUM", "No legal configuration to select")
        end
        standard_request(0, 8'h09, {8'd0, configuration_value}, 0, "TERMINATION_SET_CONFIG");
        standard_request(1, 8'h08, 0, 1, "TERMINATION_CONFIGURED");
        if (last_ctrl_seq_item.payload.data[0] !== configuration_value)
            `uvm_error("SETUP_TERMINATION_ENUM", "Runtime configuration did not take effect")
    endtask
endclass

// USB 2.0 5.5.5/8.6.1: each cause acts on a real L->O replacement,
// independently qualified before the first DATA or STATUS transaction.
// Reset and claim abort: USB2_uArch_Description.md#recovery-clock-reset-and-teardown
// Path disable: USB2_uArch_Description.md#classification-and-routing
// SETUP generation and owner: USB2_uArch_Description.md#caliptra-diagnostic-registers
class caliptra_ss_usb_ocp_setup_termination_sequence
    extends caliptra_ss_usb_ocp_setup_debug_csr_sequence;
    `uvm_object_utils(caliptra_ss_usb_ocp_setup_termination_sequence)

    typedef enum {PORT_RESET, DISCONNECT, PATH_DISABLE, CLAIM_ABORT} cause_e;
    localparam logic [3:0] CMD_TERMINATION = 9;
    localparam logic [3:0] ACTION_DISABLE = 0, ACTION_ENABLE = 1,
                           ACTION_ABORT = 2, ACTION_NORMAL_SERVICE = 3,
                           ACTION_FALLBACK = 4;
    protected caliptra_ss_usb_stale_publication_protocol gate;
    protected logic [7:0] boundaries = '0, retired_cases = '0, passed_cases = '0;
    protected int diagnostic_checks, control_checks, fresh_legacy, fresh_ocp;
    protected int fallback_checks, enumeration_checks;
    protected int reset_completion_checks, reset_recovery_checks;
    protected caliptra_ss_usb_termination_reset_seq reset_owner;
    // Stimulus budgets, not PHY timer overrides. Stage qualification raises
    // the SETUP lower bound; a late observer fails rather than detaching late.
    localparam int SETUP_CLEAR_MIN_NS = 1000, SETUP_CLEAR_MAX_NS = 10000;
    localparam int CLEAR_DETACH_MIN_NS = 50000, CLEAR_DETACH_MAX_NS = 75000;
    protected rand int unsigned disconnect_setup_ns, disconnect_detach_ns;
    protected string disconnect_timing;
    protected logic disconnect_cleanup_negative;
    protected int sof_start;
    protected int runtime_interface;
    protected virtual svt_usb_if disconnect_vif;
    protected logic disconnect_observing, disconnect_observer_armed;
    protected logic disconnect_terminal_seen, reconnect_attach_sent;
    protected realtime disconnect_first_terminal, reconnect_attach_at;

    function new(string name = "caliptra_ss_usb_ocp_setup_termination_sequence");
        super.new(name);
    endfunction

    protected function int error_count();
        uvm_report_server reports;
        reports = uvm_report_server::get_server();
        return reports.get_severity_count(UVM_ERROR);
    endfunction

    protected virtual task ocp_do_initialize_and_check_transport();
        caliptra_ss_usb_ocp_setup_termination_init_sequence init_seq;
        resolve_xfer_handles(host_agent_h, usb_cfg, shared_status);
        // The existing packet callback observes SOFs only while acceptance
        // tracking (or a scenario window) is active. Cover initial recovery
        // as well as re-enumeration without changing the shared callback.
        mixed_checker.ocp_supersession_configure_acceptance_tracking(0);
        mixed_checker.track_enumeration_addresses = 1;
        init_seq = caliptra_ss_usb_ocp_setup_termination_init_sequence::type_id::create("init_seq");
        init_seq.start(p_sequencer, this);
        if (init_seq.reset_recovery_checked !== 1'b1)
            incomplete("Initial reset recovery was not qualified");
        reset_recovery_checks++;
        dev_addr_v = 1;
        mixed_checker.track_enumeration_addresses = 0;
        mixed_checker.ocp_supersession_configure_acceptance_tracking(dev_addr_v);
        ocp_do_discover_and_check_functional_descriptor();
    endtask

    protected virtual function int ocp_get_iface_num();
        return runtime_interface;
    endfunction

    protected virtual task ocp_do_discover_and_check_functional_descriptor();
        bit [7:0] header[$], blob[$];
        int total, offset, length, interfaces;
        caliptra_ss_usb_shared_cfg shared_cfg;
        super.ocp_do_discover_and_check_functional_descriptor();
        // OCP 8.5.2/8.5.4: derive bInterfaceNumber from the actual interface
        // descriptor. Keep shared observers' classification config consistent.
        ocp_do_read_and_check_configuration_descriptor(9, header, "TERMINATION_INTERFACE_HEADER");
        if (header.size() != 9) incomplete("No runtime interface header");
        total = ocp_get_le16(header, 2);
        if ((total < 9) || (total > 4096)) incomplete("Runtime descriptor exceeds bounded fixture budget");
        ocp_do_read_and_check_configuration_descriptor(total, blob, "TERMINATION_INTERFACE_BLOB");
        if (blob.size() != total) incomplete("Incomplete runtime interface descriptors");
        interfaces = 0;
        offset = 0;
        while (offset + 2 <= total) begin
            length = blob[offset];
            if ((length < 2) || (offset + length > total))
                incomplete("Invalid runtime interface descriptor framing");
            if ((length == 9) && (blob[offset + 1] === 8'h04) &&
                (blob[offset + 5] === 8'hEF) && (blob[offset + 6] === 8'h08) &&
                (blob[offset + 7] === 8'h01)) begin
                if ((blob[offset + 3] !== 8'h00) || (blob[offset + 4] !== 8'h00))
                    incomplete("Recovery interface is not alternate zero / EP0 only");
                runtime_interface = blob[offset + 2];
                interfaces++;
            end
            offset += length;
        end
        if ((interfaces != 1) || (offset != total)) incomplete("No unique runtime OCP interface");
        if (!uvm_config_db#(caliptra_ss_usb_shared_cfg)::get(null, "", "cfg", shared_cfg))
            incomplete("Shared runtime USB classification config not available");
        shared_cfg.ocp_recovery_iface_num = runtime_interface;
        mixed_checker.recovery_interface = 16'(runtime_interface);
    endtask

    // Missing stimulus evidence is an ERROR even when a fatal is needed to
    // prevent applying a cause to an unqualified transfer.
    protected function void incomplete(input string message);
        `uvm_error("SETUP_TERMINATION_INCOMPLETE", message)
        `uvm_fatal("SETUP_TERMINATION_INCOMPLETE", "No credit for unproven stimulus")
    endfunction

    protected task command(input logic [3:0] opcode, input logic [3:0] argument = 0);
        bit acknowledged;
        if (command_generation === 16'hFFFF) incomplete("MCU command generation exhausted");
        command_generation++;
        observer_vif.issue_mcu_command_bounded(
            opcode, command_generation, argument, 100us, acknowledged);
        if (!acknowledged) incomplete($sformatf("MCU command op=%h arg=%h gen=%0d not acknowledged",
                                              opcode, argument, command_generation));
    endtask

    protected task snapshot(output logic [31:0] reset_count,
                            output logic [31:0] configuration);
        bit found;
        command(observer_vif.MCU_COMMAND_PUBLISH_BASELINE);
        observer_vif.receive_snapshot(observer_vif.SNAPSHOT_STATE_BASELINE,
                                      command_generation, 100us, found);
        if (!found) incomplete("Generation-qualified MCU snapshot did not retire");
        reset_count = observer_vif.get_snapshot_field(12);
        configuration = observer_vif.get_snapshot_field(10);
        if ($isunknown({reset_count, configuration})) incomplete("Unknown MCU snapshot fields");
    endtask

    protected function void ocp_termination_check_snapshot_service_counts();
        logic [31:0] notifications, dispatches;
        // The supersession snapshot uses TRANSFERS for notifications and
        // DISPATCH_COUNT for the ARM-relative dispatch delta. At READY the
        // live data pin still carries VERSION, not the packed progress word.
        notifications = observer_vif.get_snapshot_field(observer_vif.SNAPSHOT_FIELD_TRANSFERS);
        dispatches = observer_vif.get_snapshot_field(observer_vif.SNAPSHOT_FIELD_DISPATCH_COUNT);
        if ($isunknown({notifications, dispatches, legacy_notifications, legacy_dispatches}) ||
            (notifications !== legacy_notifications) || (dispatches !== legacy_dispatches))
            incomplete($sformatf(
                "Notified/dispatch count gen=%0d snapshot-gen=%0d actual=%08h/%08h expected=%08h/%08h",
                scenario_generation, command_generation, notifications, dispatches,
                legacy_notifications, legacy_dispatches));
    endfunction

    protected function logic [31:0] expected_debug(input bit owner);
        return {19'd0, owner,
                12'(debug_baseline[11:0] + mixed_checker.accepted_setups - accepted_baseline)};
    endfunction

    protected task diagnostics(input logic [31:0] expected,
                               input logic [2:0] state,
                               input string label, input bit prerequisite = 0,
                               input bit checker_negative = 0);
        logic [31:0] debug_data, status_data;
        bit matched;
        matched = 0;
        csr.enabled = 1;
        // State words are not an atomic snapshot. Host gate prevents endpoint
        // tokens; allow only a bounded CDC/arbiter settling interval.
        for (int poll = 0; poll < 32; poll++) begin
            ocp_setup_csr_do_read_pair_and_check_response(debug_data, status_data);
            if ((debug_data === expected) && (status_data[6:4] === state) &&
                (status_data[31:7] === '0)) begin
                matched = 1;
                break;
            end
            #100ns;
        end
        repeat (2) begin
            ocp_setup_csr_do_read_pair_and_check_response(debug_data, status_data);
            if ((debug_data !== expected) || (status_data[6:4] !== state) ||
                (status_data[31:7] !== '0)) matched = 0;
        end
        csr.enabled = 0;
        // Checker-only negative trial: withhold qualification, never alter
        // DUT state or repair it using a later PHY/reset action.
        if (checker_negative) begin
            `uvm_info("SETUP_TERMINATION_CLEANUP_NEGATIVE",
                "CHECKER_NEGATIVE withholding cleanup qualification; PHY assistance must not occur", UVM_NONE)
            matched = 0;
        end
        diagnostic_checks++;
        `uvm_info("SETUP_TERMINATION_CSR", $sformatf(
            "%s debug=%08h expected=%08h state=%0d expected=%0d matched=%b",
            label, debug_data, expected, status_data[6:4], state, matched), UVM_NONE)
        if (!matched) begin
            `uvm_error("SETUP_TERMINATION_CSR", {label, ": diagnostic generation/owner/state mismatch"})
            if (prerequisite) incomplete({label, ": mandatory diagnostic prerequisite not established"});
        end
    endtask

    protected task control_readback(input bit disabled);
        logic [31:0] data;
        logic [1:0] response;
        bit completed;
        csr.enabled = 1;
        completed = 0;
        fork : control_watchdog
            begin
                #20us;
                if (!completed) incomplete("Control AXI readback did not retire");
            end
        join_none
        csr.ocp_termination_read_control(data, response);
        completed = 1;
        disable control_watchdog;
        csr.enabled = 0;
        control_checks++;
        if ((response !== 2'b00) || $isunknown(data) ||
            (data[0] !== disabled) || (data[1] !== 1'b0))
            `uvm_error("SETUP_TERMINATION_CTRL",
                $sformatf("Control readback=%08h response=%b expected disable=%b abort=0",
                          data, response, disabled))
    endtask

    protected task interrupted_original(input svt_usb_transfer req, input bit status_pending);
        fork : original_watchdog
            begin #100us; incomplete("Original VIP retirement exceeded 100 us"); end
        join_none
        fork
            begin
                start_item(req, -1, p_sequencer.xfer_sequencer);
                finish_item(req, -1);
            end
            begin
                req.wait_for_control_transfer_stage(status_pending ?
                    svt_usb_transfer::DATA_STAGE : svt_usb_transfer::SETUP_STAGE, 1'b1);
                req.abort(1'b1);
            end
            req.end_event.wait_on();
            begin
                if (status_pending) ocp_setup_check_and_release_legacy(0);
            end
        join
        disable original_watchdog;
        if (ocp_get_xfer_result(req) != OCP_XFER_ABORTED)
            incomplete("Original VIP did not interrupt at the selected completed stage");
        if (!status_pending) ocp_setup_check_legacy_notification(0);
    endtask

    protected task qualify_boundary(input svt_usb_transfer old_req,
        input svt_usb_transfer replacement, input bit status_pending, input int ordinal);
        bit valid;
        logic [7:0] original_bytes[$];
        foreach (new_bytes[i]) original_bytes.push_back(new_bytes[i]);
        for (int poll = 0; poll < 2000; poll++) begin
            if (gate.termination_boundary_reached) break;
            #10ns;
        end
        if (!gate.termination_boundary_reached || replacement.end_event.is_on())
            incomplete("Replacement never reached a live pre-token gate");
        if (mixed_checker.evidence.size() != 2)
            incomplete("Replacement lacks exactly two independently observed SETUPs");
        valid = mixed_checker.ocp_supersession_check_request_matches(
            mixed_checker.evidence[0], mixed_checker.ocp_supersession_get_setup_line(old_req),
            0, status_pending, original_bytes);
        valid &= mixed_checker.ocp_supersession_check_request_matches(
            mixed_checker.evidence[1], mixed_checker.ocp_supersession_get_setup_line(replacement),
            0, status_pending, ocp_bytes);
        valid &= mixed_checker.evidence[0].notified &&
            mixed_checker.evidence[1].ocp_supersession_check_is_ocp() &&
            (mixed_checker.evidence[1].setup_at >
             (status_pending ? mixed_checker.evidence[0].data_ack_at :
                               mixed_checker.evidence[0].setup_ack_at));
        if (!valid) incomplete("Wire evidence does not prove L->O supersession at the selected stage");
        diagnostics(expected_debug(1), status_pending ? CSR_STATUS : CSR_DATA,
                    "PRE_CAUSE_PENDING", 1);
        boundaries[ordinal] = 1;
        `uvm_info("SETUP_TERMINATION_BOUNDARY", $sformatf(
            "case=%0d gen=%0d old STATUS=0 replacement SETUP_ACK=1 DATA_ACK=%0d STATUS=0",
            ordinal, scenario_generation, status_pending), UVM_NONE)
    endtask

    protected function bit ocp_termination_is_host_detached(input logic [31:0] link_state);
        return (link_state === svt_usb_types::DISCONNECTED) ||
               (link_state === svt_usb_types::POWERED_OFF);
    endfunction

    // Called only inside the existing 100 ms replacement or re-enumeration
    // watchdog. Arm before the request: finish_item is submission, not reset
    // completion. Do not cancel either branch or its persistent VIP children.
    protected task reset_and_wait(input bit reconnect);
        logic observer_armed, request_started;
        logic [15:0] generation;
        realtime requested_at, resetting_at, enabled_at, profile_reset_interval;
        observer_armed = 0;
        request_started = 0;
        generation = scenario_generation;
        // Functional coordinated VIP profile, not a physical 50 ms root
        // reset claim. The active public tdrst is in ps; 1ps converts units,
        // not a normative-to-compressed timing ratio. Pre-transfer recovery
        // uses inherited settling plus fresh SOF FUNCTIONAL qualification.
        profile_reset_interval = usb_cfg.tdrst * 1ps;
        if (!(profile_reset_interval > 0.0))
            incomplete("Active functional profile has no positive reset-drive interval");
        if ($isunknown(host_agent_h.shared_status.link_usb_20_state) ||
            (host_agent_h.shared_status.link_usb_20_state === svt_usb_types::RESETTING))
            incomplete("Reset barrier cannot arm on unknown/already RESETTING link");
        if (reconnect) begin
            reconnect_attach_sent = 0;
            if (!ocp_termination_is_host_detached(shared_status.link_usb_20_state))
                incomplete("Reconnect reset barrier must arm on a detached host");
        end else begin
            if (reset_owner != null) incomplete("Previous reset response owner has not retired");
            reset_owner = caliptra_ss_usb_termination_reset_seq::type_id::create("termination_reset");
            // This child deliberately outlives reset_and_wait. Its response
            // handler remains registered until reenumerate releases it.
            fork
                reset_owner.start(p_sequencer.link_service_sequencer, this);
            join_none
        end
        fork
            begin
                observer_armed = 1;
                while (host_agent_h.shared_status.link_usb_20_state !== svt_usb_types::RESETTING) begin
                    if ($isunknown(host_agent_h.shared_status.link_usb_20_state))
                        incomplete("Unknown link state while waiting for requested RESETTING");
                    if (reconnect && !reconnect_attach_sent &&
                        !ocp_termination_is_host_detached(shared_status.link_usb_20_state))
                        incomplete("Host left detached state before the local ATTACH_DEVICE request");
                    @(host_agent_h.shared_status.link_usb_20_state);
                end
                if ((reconnect && !reconnect_attach_sent) ||
                    (!reconnect && !request_started))
                    incomplete("Unrequested RESETTING cannot qualify this cause");
                resetting_at = $realtime;
                `uvm_info("SETUP_TERMINATION_RESET_START", $sformatf(
                    "FUNCTIONAL_MODEL reconnect=%b generation=%0d request=%0t RESETTING=%0t active-tdrst-ps=%0.0f",
                    reconnect, generation, reconnect ? reconnect_attach_at : requested_at,
                    resetting_at, usb_cfg.tdrst), UVM_NONE)
                @(host_agent_h.shared_status.link_usb_20_state);
                if (host_agent_h.shared_status.link_usb_20_state !== svt_usb_types::ENABLED)
                    incomplete("Requested RESETTING did not transition to fresh ENABLED");
                enabled_at = $realtime;
                if (enabled_at - resetting_at < profile_reset_interval)
                    incomplete("Observed functional reset ended before active VIP tdrst");
                if (!reconnect) reset_owner.physical_complete = 1;
            end
            begin
                // The observer executes through its event wait before this
                // branch can submit a command or initiate auto-attach.
                wait (observer_armed === 1'b1);
                if (reconnect) begin
                    host_agent_h.reconfigure(usb_cfg);
                    // Restore the DUT connection control before exposing the
                    // modeled attachment to the host's automatic reset.
                    command(observer_vif.MCU_COMMAND_SET_DCON);
                    disconnect_readback(1, "ASSISTED_RECONNECT_DCON");
                    ocp_termination_do_phy_command_and_check(
                        svt_usb_physical_service::ATTACH_DEVICE);
                end else begin
                    requested_at = $realtime;
                    request_started = 1;
                    reset_owner.submit_allowed = 1;
                    wait (reset_owner.completion_checked === 1'b1);
                end
            end
        join
        if (scenario_generation !== generation)
            incomplete("Reset observation crossed the scenario generation");
        reset_completion_checks++;
        `uvm_info("SETUP_TERMINATION_RESET_COMPLETE", $sformatf(
            "FUNCTIONAL_MODEL reconnect=%b generation=%0d RESETTING=%0t fresh-ENABLED=%0t duration=%0t; NOT physical root timing; DUT checks follow",
            reconnect, generation, resetting_at, enabled_at, enabled_at - resetting_at), UVM_NONE)
    endtask

    protected task apply_cause(input cause_e cause, input bit status_pending,
        input svt_usb_transfer old_req, input svt_usb_transfer replacement,
        input logic [31:0] reset_before);
        logic [31:0] retained;
        retained = expected_debug(1);
        case (cause)
            PORT_RESET: begin
                reset_and_wait(0);
                diagnostics(0, CSR_IDLE, "PORT_RESET_ZERO");
            end
            DISCONNECT: begin
                ocp_termination_do_assisted_disconnect_and_check(
                    old_req, replacement, status_pending, reset_before);
            end
            PATH_DISABLE: begin
                command(CMD_TERMINATION, ACTION_DISABLE);
                control_readback(1);
                diagnostics(retained, status_pending ? CSR_STATUS : CSR_DATA,
                            "DISABLE_RETAINS_CURRENT");
            end
            CLAIM_ABORT: begin
                command(CMD_TERMINATION, ACTION_ABORT);
                control_readback(0);
                diagnostics(retained, CSR_IDLE, "ABORT_RETAINS_DIAGNOSTIC");
            end
        endcase
        // DISCONNECT checks the final pre-assistance snapshot, not progress.
        if (cause != DISCONNECT) ocp_setup_check_service_counts();
        `uvm_info("SETUP_TERMINATION_CAUSE", $sformatf(
            "cause=%s stage=%s applied after qualified pending replacement",
            cause.name(), status_pending ? "STATUS" : "DATA"), UVM_NONE)
    endtask

    protected task fresh_service(input bit ocp, input bit fallback = 0);
        svt_usb_transfer req;
        logic [7:0] empty[$];
        int count_before;
        count_before = mixed_checker.accepted_setups;
        ocp_setup_arm_scenario(11);
        if (fallback) command(CMD_TERMINATION, ACTION_FALLBACK);
        req = ocp_setup_configure_request(ocp, fallback ? "DISABLED_OCP_FALLBACK" :
                                                     (ocp ? "FRESH_CLAIMED" : "FRESH_LEGACY"));
        fork : fresh_watchdog
            begin #100us; incomplete("Fresh service exceeded 100 us"); end
        join_none
        fork
            begin
                start_item(req, -1, p_sequencer.xfer_sequencer);
                finish_item(req, -1);
                req.end_event.wait_on();
            end
            begin
                if (!ocp || fallback) begin
                    if (fallback) begin
                        ocp_setup_check_mcu_state(STATE_HELD);
                        legacy_notifications++;
                        ocp_setup_check_service_counts();
                        mixed_checker.ocp_supersession_wait_evidence(0, 1, TRANSFER_TIMEOUT);
                        mixed_checker.ocp_supersession_check_notification(0, scenario_generation, 1);
                        mixed_checker.ocp_supersession_check_release(0);
                        command(CMD_RELEASE);
                        ocp_setup_check_mcu_state(STATE_RELEASED);
                        legacy_dispatches++;
                        ocp_setup_check_service_counts();
                    end else ocp_setup_check_and_release_legacy(0);
                end
            end
        join
        disable fresh_watchdog;
        if (fallback) begin
            // Existing fixture's class hook deliberately rejects legacy OCP
            // service. Only an actual post-release STALL is acceptable.
            mixed_checker.ocp_supersession_check_request(0, req, 0, 0, empty,
                                                        TRANSFER_TIMEOUT, 1);
            // USB 2.0 STALL retires natively as ABORTED. Exact raw 0x10
            // and post-release wire evidence distinguish it from other aborts.
            if ((ocp_get_xfer_result(req) != OCP_XFER_ABORTED) ||
                (req.results_status[4] !== 1'b1) ||
                ((req.results_status & ~128'h10) !== '0))
                `uvm_error("SETUP_TERMINATION_FALLBACK", "Fallback did not retire with STALL")
            fallback_checks++;
        end else begin
            if (ocp_get_xfer_result(req) != OCP_XFER_SUCCESS)
                `uvm_error("SETUP_TERMINATION_SERVICE", "Fresh transfer did not complete")
            ocp_setup_check_request(0, req, ocp, 1, 1);
            if (ocp) fresh_ocp++;
            else fresh_legacy++;
        end
        // The OCP scoreboard counts class-shaped fallback transfers too.
        if (ocp) transfers_issued++;
        mixed_checker.ocp_supersession_check_window(1);
        if (mixed_checker.accepted_setups - count_before != 1)
            `uvm_error("SETUP_TERMINATION_SERVICE", "Fresh service lacks exactly one accepted SETUP")
        ocp_setup_check_service_counts();
        diagnostics(expected_debug(ocp && !fallback), CSR_IDLE, "FRESH_SERVICE_DIAGNOSTIC");
    endtask

    protected task reenumerate(input cause_e cause, input logic [31:0] reset_before);
        caliptra_ss_usb_ocp_setup_termination_init_sequence init_seq;
        svt_usb_protocol_service_20_sof_off_sequence sof_off;
        logic [31:0] reset_after, configuration, reset_pre_setup, configuration_pre_setup;
        int enumeration_before;
        fork : reenumeration_watchdog
            begin #100ms; incomplete("Post-teardown enumeration exceeded 100 ms"); end
        join_none
        // No new endpoint traffic before reconnect reset (streaming spec 8).
        usb_cfg.remote_device_cfg[0].device_address = 0;
        dev_addr_v = 0;
        if (cause != DISCONNECT) host_agent_h.reconfigure(usb_cfg);
        mixed_checker.ocp_supersession_configure_acceptance_tracking(0);
        mixed_checker.track_enumeration_addresses = 1;
        enumeration_before = mixed_checker.accepted_setups;
        accepted_baseline = enumeration_before;
        debug_baseline = 0;
        if (cause == DISCONNECT) begin
            sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("termination_sof_off");
            sof_off.start(p_sequencer.prot_service_sequencer, this);
            // Restore the modeled cable, not the host power source. The
            // attach-induced reset is qualified independently of PHY ACCEPT.
            reset_and_wait(1);
            start_sof_generation();
            diagnostics(0, CSR_IDLE, "RECONNECT_RESET_ZERO", 1);
        end
        command(CMD_TERMINATION, ACTION_NORMAL_SERVICE);
        snapshot(reset_pre_setup, configuration_pre_setup);
        if ((reset_pre_setup !== reset_before + 32'd1) ||
            (configuration_pre_setup !== 32'd0))
            incomplete("Reset/Default firmware state not observed before new endpoint traffic");
        if (mixed_checker.accepted_setups != enumeration_before)
            incomplete("Endpoint SETUP occurred before reconnect reset qualification");
        `uvm_info("SETUP_TERMINATION_RESET_DEFAULT", $sformatf(
            "cause=%s generation=%0d MCU reset=%0d->%0d configuration=%0d accepted-SETUP-delta=%0d before new EP0 traffic",
            cause.name(), scenario_generation, reset_before, reset_pre_setup,
            configuration_pre_setup, mixed_checker.accepted_setups - enumeration_before), UVM_NONE)
        init_seq = caliptra_ss_usb_ocp_setup_termination_init_sequence::type_id::create("reenumerate");
        init_seq.post_reset_only = 1;
        init_seq.start(p_sequencer, this);
        if (init_seq.reset_recovery_checked !== 1'b1)
            incomplete("Post-teardown reset recovery was not qualified");
        reset_recovery_checks++;
        dev_addr_v = 1;
        mixed_checker.track_enumeration_addresses = 0;
        mixed_checker.ocp_supersession_configure_acceptance_tracking(dev_addr_v);
        ocp_do_discover_and_check_functional_descriptor();
        snapshot(reset_after, configuration);
        if ((reset_after !== reset_before + 32'd1) ||
            (configuration !== {24'd0, init_seq.configuration_value}))
            `uvm_error("SETUP_TERMINATION_RESET", "MCU did not observe one reset and runtime reconfiguration")
        if (mixed_checker.accepted_setups <= enumeration_before)
            incomplete("No independently counted post-reset enumeration SETUPs");
        diagnostics(expected_debug(0), CSR_IDLE, "REENUMERATION_COUNT");
        enumeration_checks++;
        `uvm_info("SETUP_TERMINATION_ENUM", $sformatf(
            "accepted re-enumeration SETUPs=%0d MCU reset=%0d->%0d configuration=%0d",
            mixed_checker.accepted_setups - enumeration_before,
            reset_before, reset_after, configuration), UVM_NONE)
        if (cause == PORT_RESET) begin
            if ((reset_owner == null) || (reset_owner.completion_checked !== 1'b1) ||
                (reset_owner.responses == 0))
                incomplete("Reset response owner lacks native/physical completion");
            `uvm_info("SETUP_TERMINATION_RESET_RESPONSE_OWNER", $sformatf(
                "release=%0t request=%0d sequence=%0d transaction=%0d consumed=%0d native-end=%b physical-complete=%b; independent re-enumeration/MCU checks finished",
                $realtime, reset_owner.request.get_inst_id(),
                reset_owner.request.get_sequence_id(), reset_owner.request.get_transaction_id(),
                reset_owner.responses, reset_owner.request.end_event.is_on(),
                reset_owner.physical_complete), UVM_NONE)
            reset_owner.release_owner = 1;
            reset_owner.wait_for_sequence_state(UVM_FINISHED);
            reset_owner = null;
        end
        disable reenumeration_watchdog;
    endtask

    protected task ocp_termination_do_release_gate(
        input svt_usb_transfer replacement, input logic [15:0] generation, input bit teardown);
        // The gate aborts the bound native descriptor. The submitted item
        // can be distinct, so also abort it if it is still live.
        gate.ocp_termination_release_gate(generation, teardown);
        if (teardown && !replacement.end_event.is_on())
            replacement.abort(1'b1);
    endtask

    protected task scenario(input cause_e cause, input bit status_pending, input int ordinal);
        svt_usb_transfer old_req, replacement;
        logic [31:0] reset_before, configuration, reset_after, configuration_after;
        logic native_retirement_armed, submitted_retired;
        int errors_before;
        errors_before = error_count();
        native_retirement_armed = 0;
        submitted_retired = 0;
        snapshot(reset_before, configuration);
        old_req = ocp_setup_configure_request(0, "TERMINATION_ORIGINAL_LEGACY");
        replacement = ocp_setup_configure_request(1, "TERMINATION_REPLACEMENT_OCP");
        ocp_setup_arm_scenario(11);
        interrupted_original(old_req, status_pending);
        gate.ocp_termination_configure_gate(replacement, scenario_generation, status_pending);
        // Only watchdogs are cancelled. Request workers retire normally, so
        // reconfiguration's persistent protocol descendants remain alive.
        fork : replacement_watchdog
            begin #100ms; incomplete("Replacement/cause exceeded 100 ms"); end
        join_none
        fork
            begin
                start_item(replacement, -1, p_sequencer.xfer_sequencer);
                finish_item(replacement, -1);
                replacement.end_event.wait_on();
                submitted_retired = 1;
            end
            begin
                qualify_boundary(old_req, replacement, status_pending, ordinal);
                apply_cause(cause, status_pending, old_req, replacement, reset_before);
                // Keep the guard live through BOTH native and submitted
                // retirement, including any blocking abort or terminal hook.
                fork : native_retirement_watchdog
                    begin
                        native_retirement_armed = 1;
                        #2ms;
                        incomplete($sformatf(
                            "case=%0d cause=%s generation=%0d native/submitted retirement incomplete 2 ms after cause",
                            ordinal, cause.name(), scenario_generation));
                    end
                join_none
                wait (native_retirement_armed === 1'b1);
                ocp_termination_do_release_gate(replacement, scenario_generation, cause != PATH_DISABLE);
                wait (submitted_retired === 1'b1);
                gate.ocp_termination_check_and_retire_gate(scenario_generation);
                disable native_retirement_watchdog;
            end
        join
        disable replacement_watchdog;
        transfers_issued++;
        if ((cause == PATH_DISABLE) && (ocp_get_xfer_result(replacement) != OCP_XFER_SUCCESS))
            `uvm_error("SETUP_TERMINATION_RETAINED", "Disable alone lost the accepted current transfer")
        if ((cause != PATH_DISABLE) && (ocp_get_xfer_result(replacement) != OCP_XFER_ABORTED))
            `uvm_error("SETUP_TERMINATION_RETIRE", "Teardown replacement retirement was not explicitly aborted")
        ocp_setup_check_request(0, old_req, 0, 0, status_pending);
        ocp_setup_check_request(1, replacement, 1, cause == PATH_DISABLE,
                                status_pending || (cause == PATH_DISABLE));
        mixed_checker.ocp_supersession_check_window(2);
        if ((cause == DISCONNECT) &&
            (!mixed_checker.last_window_valid || (error_count() != errors_before)))
            incomplete("Disconnect retirement/wire checks failed; reconnect forbidden");
        if (cause inside {PORT_RESET, DISCONNECT}) reenumerate(cause, reset_before);
        if (cause == PATH_DISABLE) begin
            fresh_service(1, 1);
            command(CMD_TERMINATION, ACTION_ENABLE);
            control_readback(0);
        end
        fresh_service(0);
        fresh_service(1);
        if (!(cause inside {PORT_RESET, DISCONNECT})) begin
            snapshot(reset_after, configuration_after);
            if ((reset_after !== reset_before) || (configuration_after !== configuration))
                `uvm_error("SETUP_TERMINATION_RESET", "Disable/claim-abort reset MCU state")
        end
        retired_cases[ordinal] = 1;
        if (error_count() == errors_before)
            passed_cases[ordinal] = 1;
        `uvm_info("SETUP_TERMINATION_CASE", $sformatf(
            "case=%0d cause=%s stage=%s boundary=%b retired=%b passed=%b",
            ordinal, cause.name(), status_pending ? "STATUS" : "DATA",
            boundaries[ordinal], retired_cases[ordinal], passed_cases[ordinal]), UVM_NONE)
    endtask

    protected function string ocp_termination_get_option(input string name,
                                                        input string default_value);
        uvm_cmdline_processor cmdline;
        string args[$], prefix;
        cmdline = uvm_cmdline_processor::get_inst();
        prefix = {"+", name, "="};
        void'(cmdline.get_arg_matches({"+", name}, args));
        if (args.size() == 0) return default_value;
        if ((args.size() != 1) || (args[0].len() <= prefix.len()) ||
            (args[0].substr(0, prefix.len() - 1) != prefix))
            incomplete({name, " requires exactly one nonempty value"});
        return args[0].substr(prefix.len(), args[0].len() - 1);
    endfunction

    protected function void ocp_termination_check_pending_window(
        input svt_usb_transfer old_req, input svt_usb_transfer replacement,
        input bit status_pending, input int accepted_before,
        input int replacement_in_before, input logic [15:0] generation);
        if ((scenario_generation !== generation) ||
            (mixed_checker.accepted_setups != accepted_before) ||
            (mixed_checker.evidence.size() != 2))
            incomplete("Assisted disconnect crossed a generation or accepted a new SETUP");
        if (!mixed_checker.ocp_supersession_check_request_matches(
                mixed_checker.evidence[0],
                mixed_checker.ocp_supersession_get_setup_line(old_req), 0, status_pending, new_bytes) ||
            !mixed_checker.ocp_supersession_check_request_matches(
                mixed_checker.evidence[1],
                mixed_checker.ocp_supersession_get_setup_line(replacement), 0, status_pending, ocp_bytes) ||
            (mixed_checker.evidence[1].in_tokens !== replacement_in_before) ||
            (!status_pending && (mixed_checker.evidence[1].in_tokens !== 0)))
            incomplete("Replacement DATA/STATUS escaped the assisted disconnect gate");
    endfunction

    protected task ocp_termination_do_assisted_disconnect_and_check(
        input svt_usb_transfer old_req, input svt_usb_transfer replacement,
        input bit status_pending, input logic [31:0] reset_before);
        logic [31:0] reset_sample, configuration, configuration_before, pending_debug;
        logic [15:0] generation;
        int accepted_before, replacement_in_before, setup_floor_ns, timing_mode;
        realtime setup_ack_at, boundary_at, command_at, command_ack_at;
        realtime readback_at, cleanup_at, prerequisites_at, detach_end_at, host_stable_at;
        realtime target_clear_at, target_detach_at;
        generation = scenario_generation;
        accepted_before = mixed_checker.accepted_setups;
        replacement_in_before = mixed_checker.evidence[1].in_tokens;
        setup_ack_at = mixed_checker.evidence[1].setup_ack_at;
        boundary_at = $realtime;
        pending_debug = expected_debug(1);
        if ($isunknown({generation, pending_debug}) || (generation === 16'd0) ||
            (pending_debug[11:0] === 12'd0) || (pending_debug[12] !== 1'b1))
            incomplete("Assisted disconnect requires the current OCP owner and nonzero generation");
        if (!uvm_config_db#(virtual svt_usb_if)::get(
            null, "uvm_test_top.env", "usb_20_mac_if", disconnect_vif) || (disconnect_vif == null))
            incomplete("Existing DUT-facing interface unavailable for assisted observation");
        disconnect_observing = 1;
        disconnect_observer_armed = 0;
        disconnect_terminal_seen = 0;
        disconnect_first_terminal = 0;
        fork
            observe_disconnect();
        join_none
        // This fork contains only passive observers; no VIP descendants.
        // Counter monotonicity and the link event guard forbid another SETUP
        // or reset from supplying the DUT cleanup witness.
        fork : assisted_pre_detach_guard
            begin
                forever begin
                    if ($isunknown(shared_status.link_usb_20_state) ||
                        (shared_status.link_usb_20_state === svt_usb_types::RESETTING) ||
                        (mixed_checker.accepted_setups != accepted_before))
                        incomplete("SETUP/reset/unknown link intervened before assisted PHY detach");
                    @(shared_status.link_usb_20_state or mixed_checker.accepted_setups);
                end
            end
        join_none
        wait (disconnect_observer_armed === 1'b1);
        snapshot(reset_sample, configuration_before);
        if (reset_sample !== reset_before)
            incomplete("MCU reset changed before assisted disconnect");
        disconnect_readback(1, "ASSISTED_BEFORE_CLEAR");
        // Preserve the deterministic stage; randomize only a legal offset
        // from the actual replacement SETUP ACK, after all qualification.
        setup_floor_ns = int'($ceil(($realtime - setup_ack_at) / 1ns)) + SETUP_CLEAR_MIN_NS;
        if (setup_floor_ns > SETUP_CLEAR_MAX_NS)
            incomplete("Stage/observer latency exhausted the bounded SETUP-to-clear stimulus window");
        timing_mode = (disconnect_timing == "LOWER") ? 1 :
                      (disconnect_timing == "UPPER") ? 2 : 0;
        if (!this.randomize(disconnect_setup_ns, disconnect_detach_ns) with {
            disconnect_setup_ns inside {[local::setup_floor_ns:SETUP_CLEAR_MAX_NS]};
            disconnect_detach_ns inside {[CLEAR_DETACH_MIN_NS:CLEAR_DETACH_MAX_NS]};
            if (local::timing_mode == 1) {
                disconnect_setup_ns == local::setup_floor_ns;
                disconnect_detach_ns == CLEAR_DETACH_MIN_NS;
            }
            if (local::timing_mode == 2) {
                disconnect_setup_ns == SETUP_CLEAR_MAX_NS;
                disconnect_detach_ns == CLEAR_DETACH_MAX_NS;
            }
        }) `uvm_fatal("SETUP_TERMINATION_TIMING", "Disconnect timing randomization failed")
        target_clear_at = setup_ack_at + disconnect_setup_ns * 1ns;
        `uvm_info("SETUP_TERMINATION_ASSISTED_TIMING", $sformatf(
            "stage=%s scenario-generation=%0d accepted-SETUP-generation=%0d mode=%s SETUP_ACK=%0t boundary=%0t legal-SETUP-offset-ns=[%0d,%0d] requested-SETUP-to-command=%0dns target-command=%0t requested-ACK-to-reconfirm=%0dns final-confirm-budget=20us",
            status_pending ? "STATUS" : "DATA", generation, pending_debug[11:0],
            disconnect_timing, setup_ack_at, boundary_at, setup_floor_ns,
            SETUP_CLEAR_MAX_NS, disconnect_setup_ns, target_clear_at,
            disconnect_detach_ns), UVM_NONE)
        if (target_clear_at < $realtime) incomplete("Randomized clear target already expired");
        #(target_clear_at - $realtime);
        ocp_termination_check_pending_window(old_req, replacement, status_pending,
            accepted_before, replacement_in_before, generation);
        command_at = $realtime;
        `uvm_info("SETUP_TERMINATION_ASSISTED_COMMAND", $sformatf(
            "CLEAR_DCON issue=%0t next-command-generation=%0d SETUP-ACK-to-issue=%0t",
            command_at, command_generation + 1, command_at - setup_ack_at), UVM_NONE)
        command(observer_vif.MCU_COMMAND_CLEAR_DCON);
        command_ack_at = $realtime;
        `uvm_info("SETUP_TERMINATION_ASSISTED_COMMAND", $sformatf(
            "CLEAR_DCON ACK=%0t command-generation=%0d issue=%0t; independent readback/cleanup still required, not exact MMIO effect",
            command_ack_at, command_generation, command_at), UVM_NONE)
        disconnect_readback(0, "ASSISTED_CLEAR_ACK_READBACK");
        readback_at = $realtime;
        // HARD gate: no PHY/VBUS/reset, explicit native abort or gate release
        // is reachable on mismatch. The MCU ACK is not the MMIO effect time.
        diagnostics(0, CSR_IDLE, "ASSISTED_CLEAR_ZERO_BEFORE_PHY", 1,
                    disconnect_cleanup_negative);
        cleanup_at = $realtime;
        snapshot(reset_sample, configuration);
        if ((reset_sample !== reset_before) || (configuration !== configuration_before))
            incomplete("Intervening MCU reset/configuration change invalidates DCON-only cleanup");
        ocp_termination_check_pending_window(old_req, replacement, status_pending,
            accepted_before, replacement_in_before, generation);
        // 50..75 us requested from command ACK to final confirmation. This
        // accommodates the existing 3.2 us settling loop plus AXI/MCU reads,
        // remains below shared 300 us inactivity, and changes no VIP timer.
        // Slow observers fail closed: never silently extend the chosen hold.
        target_detach_at = command_ack_at + disconnect_detach_ns * 1ns;
        if ($realtime > target_detach_at)
            incomplete("Cleanup observation overran the requested clear-to-detach hold");
        #(target_detach_at - $realtime);
        // Bound the FINAL confirmation cost separately, so reported realized
        // ACK-to-detach includes it and cannot grow without bound (max 95 us).
        fork : assisted_reconfirm_watchdog
            begin #20us; incomplete("Pre-detach reconfirmation exceeded 20 us; PHY forbidden"); end
        join_none
        disconnect_readback(0, "ASSISTED_IMMEDIATELY_BEFORE_PHY");
        diagnostics(0, CSR_IDLE, "ASSISTED_RECONFIRM_ZERO_BEFORE_PHY", 1);
        snapshot(reset_sample, configuration);
        if ((reset_sample !== reset_before) || (configuration !== configuration_before))
            incomplete("Reset/configuration changed immediately before PHY detach");
        ocp_termination_check_pending_window(old_req, replacement, status_pending,
            accepted_before, replacement_in_before, generation);
        ocp_termination_check_snapshot_service_counts();
        disable assisted_reconfirm_watchdog;
        prerequisites_at = $realtime;
        `uvm_info("SETUP_TERMINATION_ASSISTED_PREREQUISITES", $sformatf(
            "PHY_ASSISTED stage=%s generation=%0d accepted=%0d reset=%0d DCON=0 debug=0 arb=IDLE no-escaped-DATA/STATUS; SETUP_ACK=%0t boundary=%0t command-issue=%0t command-ACK=%0t readback=%0t cleanup=%0t prerequisites-met=%0t; timing=%s requested-SETUP-to-command=%0dns realized=%0t requested-ACK-to-reconfirm=%0dns realized-ACK-to-prerequisites=%0t; ACK/readback bracket effect, NOT exact MMIO-write time; automatic DCON-only host recognition NOT covered",
            status_pending ? "STATUS" : "DATA", generation, accepted_before, reset_before,
            setup_ack_at, boundary_at, command_at, command_ack_at, readback_at,
            cleanup_at, prerequisites_at, disconnect_timing, disconnect_setup_ns,
            command_at - setup_ack_at, disconnect_detach_ns,
            prerequisites_at - command_ack_at), UVM_NONE)
        ocp_termination_do_phy_command_and_check(
            svt_usb_physical_service::DETACH_DEVICE, target_detach_at + 20us);
        detach_end_at = $realtime;
        disconnect_observe_terminal();
        disable assisted_pre_detach_guard;
        host_stable_at = $realtime;
        ocp_termination_check_pending_window(old_req, replacement, status_pending,
            accepted_before, replacement_in_before, generation);
        disconnect_observing = 0;
        `uvm_info("SETUP_TERMINATION_ASSISTED_DISCONNECT", $sformatf(
            "PHY_ASSISTED stage=%s generation=%0d observed-native-end-ACCEPT=%0t first-host-terminal=%0t host-stable20us=%0t; retirement/reset/re-enumeration/fresh service still required",
            status_pending ? "STATUS" : "DATA", generation, detach_end_at,
            disconnect_first_terminal, host_stable_at), UVM_NONE)
    endtask

    protected task disconnect_readback(input logic expected, input string label);
        logic [31:0] data;
        logic [1:0] response;
        logic dcon, completed;
        completed = 0;
        csr.enabled = 1;
        fork : dcon_read_watchdog
            begin #20us; if (!completed) incomplete("DCON AXI readback did not retire"); end
        join_none
        csr.ocp_termination_read_dcon(data, dcon, response);
        completed = 1;
        disable dcon_read_watchdog;
        csr.enabled = 0;
        `uvm_info("SETUP_TERMINATION_DCON", $sformatf(
            "%s at=%0t DEVCMDSTAT=%08h AXI-response=%b DCON=%b expected=%b",
            label, $realtime, data, response, dcon, expected), UVM_NONE)
        if ((response !== 2'b00) || $isunknown(data) || (dcon !== expected))
            incomplete("DCON effect not proven by independent AXI readback; host recognition is not the verdict");
    endtask

    // Sample events, not USB-clock polling: link intermediates and final
    // output changes remain visible even when SuspendM stops the UTMI clock.
    protected task observe_disconnect();
        logic [31:0] previous_link;
        logic [10:0] pins, previous_pins;
        logic first_sample;
        previous_link = 'x;
        previous_pins = 'x;
        first_sample = 1;
        while (disconnect_observing === 1'b1) begin
            pins = {disconnect_vif.utmi_dut_mac_if.SuspendM,
                    disconnect_vif.utmi_dut_mac_if.OpMode,
                    disconnect_vif.utmi_dut_mac_if.TermSelect,
                    disconnect_vif.utmi_dut_mac_if.XcvrSelect,
                    disconnect_vif.utmi_dut_mac_if.TXValid,
                    disconnect_vif.utmi_dut_mac_if.RXActive,
                    disconnect_vif.utmi_dut_mac_if.RXValid,
                    disconnect_vif.utmi_dut_mac_if.LineState};
            if (first_sample || (previous_link !== shared_status.link_usb_20_state)) begin
                `uvm_info("SETUP_TERMINATION_LINK_EVENT", $sformatf(
                    "PHY_ASSISTED at=%0t host=%p",
                    $realtime, shared_status.link_usb_20_state), UVM_NONE)
            end
            if (ocp_termination_is_host_detached(shared_status.link_usb_20_state) &&
                !disconnect_terminal_seen) begin
                disconnect_terminal_seen = 1;
                disconnect_first_terminal = $realtime;
            end
            if (first_sample || (pins !== previous_pins)) begin
                `uvm_info("SETUP_TERMINATION_UTMI_EVENT", $sformatf(
                    "PHY_ASSISTED at=%0t SuspendM=%b OpMode=%b TermSelect=%b XcvrSelect=%b TXValid=%b RXActive=%b RXValid=%b LineState=%b",
                    $realtime, pins[10], pins[9:8],
                    pins[7], pins[6:5], pins[4], pins[3], pins[2], pins[1:0]), UVM_NONE)
            end
            previous_link = shared_status.link_usb_20_state;
            previous_pins = pins;
            first_sample = 0;
            disconnect_observer_armed = 1;
            @(shared_status.link_usb_20_state or
              disconnect_vif.utmi_dut_mac_if.SuspendM or disconnect_vif.utmi_dut_mac_if.OpMode or
              disconnect_vif.utmi_dut_mac_if.TermSelect or disconnect_vif.utmi_dut_mac_if.XcvrSelect or
              disconnect_vif.utmi_dut_mac_if.TXValid or disconnect_vif.utmi_dut_mac_if.RXActive or
              disconnect_vif.utmi_dut_mac_if.RXValid or disconnect_vif.utmi_dut_mac_if.LineState or
              disconnect_observing);
        end
    endtask

    // SVT physical_service::physical_command: local cable attachment and
    // upstream VBUS drive are distinct supported USB2 services. ACCEPT/end
    // is not a host-state witness. No timer or report configuration changes.
    protected task ocp_termination_do_phy_command_and_check(
        input svt_usb_physical_service::physical_command_type_enum phy_command,
        input realtime dispatch_deadline = 0.0);
        svt_usb_physical_service item;
        caliptra_ss_usb_termination_phy_callback trace_cb;
        svt_configuration base_cfg, remote_base_cfg;
        svt_usb_configuration service_cfg, remote_cfg;
        logic completed;
        if (p_sequencer.usb_20_phys_service_sequencer == null)
            incomplete("USB2 physical-service sequencer unavailable");
        p_sequencer.usb_20_phys_service_sequencer.get_cfg(base_cfg);
        host_agent_h.get_remote_cfg(remote_base_cfg);
        if (!$cast(service_cfg, base_cfg) || (service_cfg == null) ||
            !$cast(remote_cfg, remote_base_cfg) || (remote_cfg == null))
            incomplete("Physical-service host/remote configuration unavailable");
        if ((service_cfg.component_type != svt_usb_types::HOST) ||
            (service_cfg.usb_20_signal_interface != svt_usb_configuration::USB_20_TLM) ||
            (remote_cfg.component_type != svt_usb_types::DEVICE) ||
            (remote_cfg.component_subtype != svt_usb_configuration::PHY) ||
            (remote_cfg.usb_20_signal_interface != svt_usb_configuration::UTMI_IF))
            incomplete("PHY service requires the host-TLM/remote-device-UTMI topology");
        if (!(phy_command inside {svt_usb_physical_service::DETACH_DEVICE,
                                 svt_usb_physical_service::ATTACH_DEVICE}))
            incomplete("Unsupported termination PHY service");
        item = svt_usb_physical_service::type_id::create("termination_phy_service");
        item.cfg = service_cfg;
        // The API defaults to SS; select the USB2 service channel explicitly.
        item.speed = svt_usb_types::HS;
        item.physical_command = phy_command;
        completed = 0;
        trace_cb = caliptra_ss_usb_termination_phy_callback::type_id::create("termination_phy_trace");
        if ((trace_cb === null) || (host_agent_h.phys_lane[0] === null) ||
            (host_agent_h.remote_phys_lane[0] === null))
            incomplete("Passive PHY service callback handles unavailable");
        trace_cb.request = item;
        trace_cb.generation = scenario_generation;
        uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::add(
            host_agent_h.phys_lane[0], trace_cb);
        uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::add(
            host_agent_h.remote_phys_lane[0], trace_cb);
        `uvm_info("SETUP_TERMINATION_PHY_TRACE_BIND", $sformatf(
            "generation=%0d request-object=%0d callback-object=%0d local=%s remote=%s; passive service-channel observation only",
            scenario_generation, item.get_inst_id(), trace_cb.get_inst_id(),
            host_agent_h.phys_lane[0].get_full_name(),
            host_agent_h.remote_phys_lane[0].get_full_name()), UVM_NONE)
        fork : phy_service_watchdog
            begin
                #2ms;
                if (!completed) begin
                    trace_cb.ocp_termination_log_phy_stage("WATCHDOG", null, item);
                    incomplete({phy_command.name(), " PHY service did not retire within 2 ms"});
                end
            end
        join_none
        `uvm_info("SETUP_TERMINATION_PHY_CONTROL", $sformatf(
            "PHY_ASSISTED %s awaiting grant at=%0t object=%0d sequencer=%s",
            item.physical_command.name(), $realtime, item.get_inst_id(),
            p_sequencer.usb_20_phys_service_sequencer.get_full_name()), UVM_NONE)
        start_item(item, -1, p_sequencer.usb_20_phys_service_sequencer);
        // Arbitration grants no PHY action. Check the stimulus deadline
        // BEFORE finish_item can send DETACH to the native service driver.
        // The passive SETUP/reset guard remains live throughout submission.
        if ((phy_command == svt_usb_physical_service::DETACH_DEVICE) &&
            ((dispatch_deadline <= 0.0) || ($realtime > dispatch_deadline)))
            incomplete("Assisted detach arbitration exceeded the bounded hold/confirmation interval; PHY forbidden");
        if (phy_command == svt_usb_physical_service::ATTACH_DEVICE) begin
            if (!ocp_termination_is_host_detached(shared_status.link_usb_20_state))
                incomplete("Host must still be detached at local ATTACH_DEVICE dispatch");
            reconnect_attach_at = $realtime;
            reconnect_attach_sent = 1;
        end
        `uvm_info("SETUP_TERMINATION_PHY_CONTROL", $sformatf(
            "PHY_ASSISTED %s granted/send at=%0t object=%0d; native end_event/ACCEPT and actual host state still required",
            item.physical_command.name(), $realtime, item.get_inst_id()), UVM_NONE)
        trace_cb.ocp_termination_log_phy_stage("FINISH_ENTER", null, item);
        finish_item(item);
        trace_cb.ocp_termination_log_phy_stage("FINISH_RETURN", null, item);
        `uvm_info("SETUP_TERMINATION_PHY_CONTROL", $sformatf(
            "PHY_ASSISTED %s submission-ACK at=%0t object=%0d native-end-now=%b; ACK alone is not completion",
            item.physical_command.name(), $realtime, item.get_inst_id(), item.end_event.is_on()), UVM_NONE)
        // Submission acknowledgement is not native service completion.
        trace_cb.ocp_termination_log_phy_stage("END_WAIT_ENTER", null, item);
        item.end_event.wait_on();
        trace_cb.ocp_termination_log_phy_stage("END_WAIT_RETURN", null, item);
        completed = 1;
        disable phy_service_watchdog;
        uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::delete(
            host_agent_h.phys_lane[0], trace_cb);
        uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::delete(
            host_agent_h.remote_phys_lane[0], trace_cb);
        `uvm_info("SETUP_TERMINATION_PHY_CONTROL", $sformatf(
            "PHY_ASSISTED %s native-end at=%0t object=%0d status=%s; independent host-state qualification required",
            item.physical_command.name(), $realtime, item.get_inst_id(), item.status.name()), UVM_NONE)
        if (item.status !== svt_sequence_item::ACCEPT)
            incomplete({phy_command.name(), " PHY service did not retire ACCEPT"});
    endtask

    protected task disconnect_observe_terminal();
        bit stable;
        stable = 0;
        // The entire recognition interval, including the continuous dwell,
        // fits within the existing 2 ms ceiling. No worker is inside this fork.
        fork : terminal_observation
            begin
                while (!stable) begin
                    wait (ocp_termination_is_host_detached(shared_status.link_usb_20_state));
                    fork : terminal_dwell
                        begin
                            #20us;
                            stable = ocp_termination_is_host_detached(shared_status.link_usb_20_state);
                        end
                        wait (!ocp_termination_is_host_detached(shared_status.link_usb_20_state));
                    join_any
                    disable terminal_dwell;
                end
            end
            #2ms;
        join_any
        disable terminal_observation;
        if (!stable)
            incomplete("Local detach ended, but host DISCONNECTED/POWERED_OFF was not stable for 20 us within 2 ms");
    endtask

    virtual task body();
        logic [31:0] again;
        uvm_cmdline_processor cmdline;
        string obsolete_args[$];
        string negative_option;
        cmdline = uvm_cmdline_processor::get_inst();
        if (cmdline.get_arg_matches("+OCP_TERMINATION_DISCONNECT_DIAG", obsolete_args) ||
            cmdline.get_arg_matches("+OCP_TERMINATION_RECOVERY_EXPERIMENT", obsolete_args))
            incomplete("Disconnect experiment selectors were removed; run the complete termination matrix");
        disconnect_timing = ocp_termination_get_option("OCP_TERMINATION_TIMING", "RANDOM");
        if (!((disconnect_timing == "RANDOM") || (disconnect_timing == "LOWER") ||
              (disconnect_timing == "UPPER")))
            incomplete("OCP_TERMINATION_TIMING must be RANDOM, LOWER or UPPER");
        negative_option = ocp_termination_get_option("OCP_TERMINATION_CLEANUP_NEGATIVE", "0");
        if (!((negative_option == "0") || (negative_option == "1")))
            incomplete("OCP_TERMINATION_CLEANUP_NEGATIVE must be 0 or 1");
        disconnect_cleanup_negative = (negative_option == "1");
        fork : initialization_watchdog
            begin #100ms; incomplete("USB/OCP initialization exceeded 100 ms"); end
        join_none
        ocp_setup_do_initialize_and_check_capabilities();
        disable initialization_watchdog;
        if (!uvm_config_db#(caliptra_ss_usb_stale_publication_protocol)::get(
            null, "", "usb_termination_gate", gate)) incomplete("Protocol gate not configured");
        if (!uvm_config_db#(virtual caliptra_ss_usb_supersession_csr_if)::get(
            null, "uvm_test_top.env", "usb_supersession_csr_if", csr))
            incomplete("Existing AXI diagnostic adapter not configured");
        csr.ocp_supersession_check_csr_map();
        mixed_checker.ocp_supersession_configure_acceptance_tracking(dev_addr_v);
        sof_start = mixed_checker.observed_sofs;
        accepted_baseline = mixed_checker.accepted_setups;
        csr.enabled = 1;
        ocp_setup_csr_do_access_and_check_response(1, 0, '0, debug_baseline);
        ocp_setup_csr_do_access_and_check_response(1, 0, '0, again);
        csr.enabled = 0;
        if ($isunknown(debug_baseline) || (debug_baseline !== again) ||
            (debug_baseline[31:13] !== '0)) incomplete("Unstable/unknown initial diagnostic baseline");
        if (mixed_checker.accepted_setups != accepted_baseline)
            incomplete("Unexpected USB SETUP during initial diagnostic baseline");
        control_readback(0);
        for (int cause = 0; cause < 4; cause++)
            for (int stage = 0; stage < 2; stage++)
                scenario(cause_e'(cause), bit'(stage), 2 * cause + stage);
        if ((boundaries !== 8'hFF) || (retired_cases !== 8'hFF) || (passed_cases !== 8'hFF) ||
            (fresh_legacy != 8) || (fresh_ocp != 8) ||
            (fallback_checks != 2) || (enumeration_checks != 4) ||
            (reset_completion_checks != 4) || (reset_recovery_checks != 5) ||
            (mixed_checker.observed_sofs <= sof_start))
            `uvm_error("SETUP_TERMINATION_INCOMPLETE", "Eight-case stimulus/recovery/SOF inventory incomplete")
        `uvm_info("SETUP_TERMINATION_SUMMARY", $sformatf(
            "boundaries=%02h retired=%02h passed=%02h legacy=%0d claimed=%0d fallback=%0d enumeration=%0d reset-completions=%0d reset-recoveries=%0d diagnostic-checkpoints=%0d control-checks=%0d SOFs=%0d",
            boundaries, retired_cases, passed_cases, fresh_legacy, fresh_ocp,
            fallback_checks, enumeration_checks, reset_completion_checks,
            reset_recovery_checks, diagnostic_checks, control_checks,
            mixed_checker.observed_sofs - sof_start), UVM_NONE)
        ocp_setup_publish_transfer_count();
        uvm_config_db#(bit)::set(null, "", "usb_setup_termination_stimulus_completed",
            (boundaries === 8'hFF) && (retired_cases === 8'hFF) && (passed_cases === 8'hFF) &&
            (fresh_legacy == 8) && (fresh_ocp == 8) &&
            (fallback_checks == 2) && (enumeration_checks == 4) &&
            (reset_completion_checks == 4) && (reset_recovery_checks == 5) &&
            (mixed_checker.observed_sofs > sof_start));
    endtask
endclass
`endif
