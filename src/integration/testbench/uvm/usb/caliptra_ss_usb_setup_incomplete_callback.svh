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

`ifndef CALIPTRA_SS_USB_SETUP_INCOMPLETE_CALLBACK_SVH
`define CALIPTRA_SS_USB_SETUP_INCOMPLETE_CALLBACK_SVH

// These callbacks observe model progress, not DUT-facing UTMI. In particular,
// descriptor completion, packet end_event and native ABORTED do not prove EOP.
class caliptra_ss_usb_setup_incomplete_context extends uvm_object;
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_context)
    logic armed = 0;
    logic dispatched, trigger_ready, terminal_seen, packet_ended, evidence_valid;
    logic [15:0] generation, terminal_generation;
    logic [6:0] address;
    logic [63:0] header;
    svt_usb_transfer actual_transfer, terminal_transfer;
    svt_usb_packet protocol_token, protocol_data, original_packet;
    svt_usb_packet link_token;
    int bindings, token_dequeues, data_dequeues, blocked_packets, terminal_count;
    int cancelled_descriptors;
    logic [7:0] link_bytes[$], physical_bytes[$];
    svt_usb_data token_descriptors[$], target_descriptors[$];
    // Keep retired identities across both attempts and through valid recovery.
    svt_usb_transfer retired_transfers[$];
    svt_usb_packet retired_packets[$];
    logic retired_data_ids[int];
    logic completed_data_ids[int];
    logic link_eop, physical_sop, physical_eop, physical_token_end;
    realtime armed_at, token_at, dequeue_at, sop_at, initial_bytes_at;
    realtime inject_at, packet_end_at, terminal_at, eop_at, boundary_at, retired_at;
    real initial_native_start, initial_native_end;
    // Slot 0 = link output. Slot 1 = completed local-PHY TX descriptors.
    // Framing runs continuously, including SOFs that span arming/retirement.
    logic frame_active[2], pid_known[2];
    logic [7:0] frame_pid[2];
    int frame_kind[2]; // 0 unrelated, 1 target SETUP token, 2 target DATA0
    int token_frames[2], data_frames[2];
    svt_usb_data frame_descriptors[2][$];

    function new(string name = "caliptra_ss_usb_setup_incomplete_context");
        super.new(name);
        for (int side = 0; side < 2; side++) begin
            frame_active[side] = 0;
            pid_known[side] = 0;
        end
    endfunction

    function void arm(logic [15:0] gen, logic [6:0] addr, logic [63:0] setup_line);
        if (armed)
            `uvm_fatal("SETUP_INCOMPLETE_BIND", "Overlapping incomplete-packet epochs")
        generation = gen;
        address = addr;
        header = setup_line;
        armed = 1;
        dispatched = 0;
        trigger_ready = 0;
        evidence_valid = 1;
        terminal_seen = 0;
        packet_ended = 0;
        terminal_generation = '0;
        actual_transfer = null;
        terminal_transfer = null;
        protocol_token = null;
        protocol_data = null;
        original_packet = null;
        link_token = null;
        bindings = 0;
        token_dequeues = 0;
        data_dequeues = 0;
        blocked_packets = 0;
        terminal_count = 0;
        cancelled_descriptors = 0;
        token_descriptors.delete();
        target_descriptors.delete();
        completed_data_ids.delete();
        link_bytes.delete();
        physical_bytes.delete();
        link_eop = 0;
        physical_sop = 0;
        physical_eop = 0;
        physical_token_end = 0;
        armed_at = $realtime;
        token_at = 0;
        dequeue_at = 0;
        sop_at = 0;
        initial_bytes_at = 0;
        inject_at = 0;
        packet_end_at = 0;
        terminal_at = 0;
        eop_at = 0;
        boundary_at = 0;
        retired_at = 0;
        initial_native_start = 0;
        initial_native_end = 0;
        for (int side = 0; side < 2; side++) begin
            token_frames[side] = 0;
            data_frames[side] = 0;
        end
        `uvm_info("SETUP_INCOMPLETE_ARM", $sformatf(
            "gen=%0d armed=%0t addr=%0d originalHeader=%016h",
            generation, armed_at, address, header), UVM_NONE)
    endfunction

    function void reject(string id, string message);
        evidence_valid = 0;
        `uvm_error(id, message)
    endfunction

    function void note_terminal(svt_usb_transfer transfer);
        if (!armed || (transfer == null) || (transfer != actual_transfer)) return;
        terminal_count++;
        if (terminal_seen)
            `uvm_error("SETUP_INCOMPLETE_RETIRE", "Duplicate bound terminal hook")
        terminal_transfer = transfer;
        terminal_generation = generation;
        terminal_seen = 1;
        terminal_at = $realtime;
        `uvm_info("SETUP_INCOMPLETE_NATIVE", $sformatf(
            "gen=%0d actual=%0d terminal=%0t status=%s raw=%032h end_event=%b injection=%0t",
            generation, transfer.get_inst_id(), terminal_at, transfer.status.name(),
            transfer.results_status, transfer.end_event.is_on(), inject_at), UVM_NONE)
    endfunction

    function logic bound_retired();
        if ((actual_transfer == null) || !terminal_seen) return 0;
        return (terminal_transfer == actual_transfer) &&
               (terminal_generation === generation) && (terminal_count == 1) &&
               actual_transfer.end_event.is_on();
    endfunction

    function logic descriptor_matches(svt_usb_data data, logic token_descriptor);
        if (token_descriptor) begin
            foreach (token_descriptors[i])
                if (token_descriptors[i] == data) return 1;
        end else begin
            foreach (target_descriptors[i])
                if (target_descriptors[i] == data) return 1;
        end
        return 0;
    endfunction

    // Public link/PHY callbacks have no guaranteed packet payload on global
    // SOP/EOP events. Correlate descriptor identity as well as serialized PID.
    // If this topology copies descriptors, fail closed instead of guessing.
    function void observe_data(svt_usb_data data, logic physical, logic dropped = 0);
        int side, kind, n;
        logic byte_valid;
        logic [7:0] value, expected;
        side = physical ? 1 : 0;
        if (data == null) begin
            if (armed) reject("SETUP_INCOMPLETE_PROGRESS", "Null USB2 descriptor");
            return;
        end
        if (retired_data_ids.exists(data.get_inst_id())) begin
            `uvm_error("SETUP_INCOMPLETE_LATE", "Retired target descriptor reappeared")
            return;
        end
        if (physical && armed && (data.status === svt_sequence_item::ABORTED) &&
            (descriptor_matches(data, 0) || descriptor_matches(data, 1))) begin
            // Cancellation can produce a terminal notification too. It is
            // queue-retirement evidence, never completion of a physical byte.
            completed_data_ids[data.get_inst_id()] = 1;
            cancelled_descriptors++;
            `uvm_info("SETUP_INCOMPLETE_DESCRIPTOR_ABORT", $sformatf(
                "gen=%0d descriptor=%0d cancelled=%0t nativeData=%0g..%0g",
                generation, data.get_inst_id(), $realtime,
                data.data_start_time, data.data_end_time), UVM_NONE)
            if (!dispatched)
                reject("SETUP_INCOMPLETE_PROGRESS", "Descriptor cancelled before active LINK injection");
            return;
        end
        if (dropped) begin
            if (armed) reject("SETUP_INCOMPLETE_PROGRESS", "Descriptor was already dropped");
            return;
        end
        if (data.is_sop) begin
            if (armed && frame_active[side] && (frame_kind[side] == 2)) begin
                // A new SOP can close an aborted model frame without proving
                // what the UTMI adapter delivered as receive termination.
                if (physical) boundary_at = $realtime;
                `uvm_info("SETUP_INCOMPLETE_BOUNDARY", $sformatf(
                    "gen=%0d physical=%b nextSOP=%0t prior target lacked descriptor EOP",
                    generation, physical, $realtime), UVM_NONE)
                if (!dispatched)
                    reject("SETUP_INCOMPLETE_PROGRESS", "Target boundary preceded injection");
            end
            frame_active[side] = 1;
            pid_known[side] = 0;
            frame_kind[side] = 0;
            frame_descriptors[side].delete();
        end
        if (!frame_active[side]) begin
            if (armed)
                reject("SETUP_INCOMPLETE_PROGRESS", "Descriptor has no tracked SOP");
            return;
        end
        if (frame_descriptors[side].size() >= 64) begin
            if (armed)
                reject("SETUP_INCOMPLETE_PROGRESS", "Frame descriptor budget exceeded");
            return;
        end
        frame_descriptors[side].push_back(data);
        byte_valid = data.is_byte_data && data.get_data_valid_val();
        value = data.get_data_val();
        if (byte_valid && !pid_known[side]) begin
            pid_known[side] = 1;
            frame_pid[side] = value;
            if (armed && (value !== 8'hA5)) begin
                if ((value === 8'h2D) && (token_dequeues == 1) &&
                    (link_token != null)) begin
                    frame_kind[side] = 1;
                    token_frames[side]++;
                    if (token_frames[side] != 1)
                        reject("SETUP_INCOMPLETE_RETRY", "Repeated serialized SETUP token");
                end
                else if ((value === 8'hC3) && (data_dequeues == 1) &&
                         (original_packet != null)) begin
                    frame_kind[side] = 2;
                    data_frames[side]++;
                    if (data_frames[side] != 1)
                        reject("SETUP_INCOMPLETE_RETRY", "Repeated serialized DATA0 frame");
                end
                else
                    reject("SETUP_INCOMPLETE_PROGRESS",
                        "Unrelated non-SOF frame in exclusive target epoch");
            end
        end
        kind = frame_kind[side];
        if (armed && (kind != 0)) begin
            if (!physical) begin
                for (int i = 0; i < frame_descriptors[side].size(); i++) begin
                    if (!descriptor_matches(frame_descriptors[side][i], kind == 1)) begin
                        if (kind == 1)
                            token_descriptors.push_back(frame_descriptors[side][i]);
                        else target_descriptors.push_back(frame_descriptors[side][i]);
                    end
                end
            end else begin
                // Include a preceding SOP-only descriptor in this identity
                // check when the first byte/PID arrives in a separate object.
                for (int i = 0; i < frame_descriptors[side].size(); i++) begin
                    if (!descriptor_matches(frame_descriptors[side][i], kind == 1)) begin
                        reject("SETUP_INCOMPLETE_PROGRESS",
                            "PHY completion is not the original link descriptor");
                        return;
                    end
                    completed_data_ids[frame_descriptors[side][i].get_inst_id()] = 1;
                end
            end
            if ((kind == 2) && byte_valid) begin
                if (data.valid_data_field != svt_usb_data::DATA) begin
                    reject("SETUP_INCOMPLETE_PROGRESS", "Target byte representation unavailable");
                    return;
                end
                n = physical ? physical_bytes.size() : link_bytes.size();
                if (n == 0) expected = 8'hC3;
                else if (n <= 8) expected = header[(n-1)*8 +: 8];
                else begin
                    logic [15:0] crc;
                    crc = caliptra_ss_usb_supersession_checker::
                        ocp_supersession_get_setup_crc16(header, 8);
                    expected = (n == 9) ? crc[7:0] : crc[15:8];
                end
                if ((n >= 11) || (value !== expected))
                    reject("SETUP_INCOMPLETE_PROGRESS", "Target byte is not the original PID/header/CRC");
                if (physical) begin
                    physical_bytes.push_back(value);
                    if (physical_bytes.size() == 1) begin
                        physical_sop = frame_descriptors[side][0].is_sop;
                        sop_at = $realtime;
                    end
                    // PID plus two completed payload bytes, not dequeues.
                    if (physical_bytes.size() == 3) begin
                        initial_bytes_at = $realtime;
                        initial_native_start = data.data_start_time;
                        initial_native_end = data.data_end_time;
                        if (evidence_valid && physical_sop && physical_token_end &&
                            (data.data_end_time > data.data_start_time) &&
                            (initial_bytes_at > sop_at) && !data.is_eop &&
                            !packet_ended)
                            trigger_ready = 1;
                        else
                            `uvm_error("SETUP_INCOMPLETE_PROGRESS",
                                "Initial byte completion did not establish active target progress")
                    end
                    if ((physical_bytes.size() == 11) && dispatched)
                        `uvm_error("SETUP_INCOMPLETE_FULL",
                            "Original complete header and CRC reached local PHY completion; truncation unproven")
                end else link_bytes.push_back(value);
            end
            if (data.is_eop) begin
                if (physical && (kind == 1)) physical_token_end = 1;
                if (kind == 2) begin
                    if (physical) begin
                        physical_eop = 1;
                        eop_at = $realtime;
                    end else link_eop = 1;
                end
            end
        end
        if (data.is_eop) frame_active[side] = 0;
    endfunction

    function void retire();
        retired_at = $realtime;
        if (actual_transfer != null) retired_transfers.push_back(actual_transfer);
        if (link_token != null) retired_packets.push_back(link_token);
        if (original_packet != null) retired_packets.push_back(original_packet);
        foreach (target_descriptors[i])
            retired_data_ids[target_descriptors[i].get_inst_id()] = 1;
        foreach (token_descriptors[i])
            retired_data_ids[token_descriptors[i].get_inst_id()] = 1;
        armed = 0;
        // Do not carry an aborted target's identity into normal recovery.
        // Preserve SOF framing, including an SOF already in progress.
        for (int side = 0; side < 2; side++)
            if (frame_kind[side] != 0) begin
                frame_kind[side] = 0;
                frame_active[side] = 0;
                frame_descriptors[side].delete();
            end
    endfunction
endclass

// The local terminal hook survives native cancellation, unlike a task's
// post-wait release latch. No pre-token gate is armed by this test.
class caliptra_ss_usb_setup_incomplete_protocol
    extends caliptra_ss_usb_stale_publication_protocol;
    `uvm_component_utils(caliptra_ss_usb_setup_incomplete_protocol)
    caliptra_ss_usb_setup_incomplete_context observation;
    function new(string name = "caliptra_ss_usb_setup_incomplete_protocol",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction
    virtual function void transfer_ended(svt_usb_transfer transfer);
        super.transfer_ended(transfer);
        if (observation != null) observation.note_terminal(transfer);
    endfunction
endclass

class caliptra_ss_usb_setup_incomplete_protocol_callback extends svt_usb_protocol_callbacks;
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_protocol_callback)
    caliptra_ss_usb_setup_incomplete_context observation;
    function new(string name = "caliptra_ss_usb_setup_incomplete_protocol_callback");
        super.new(name);
    endfunction
    // Bind at the processor's documented pre-transaction boundary, before
    // packet output. transfer_started is not a pre-output ordering contract.
    virtual function void pre_transaction(
        svt_usb_protocol component, svt_usb_transfer transfer, int transaction_ix);
        svt_usb_transaction transaction;
        if ((observation == null) || !observation.armed || (transfer == null)) return;
        if ((transaction_ix < 0) || (transaction_ix >= transfer.implementation.size()) ||
            !$cast(transaction, transfer.implementation[transaction_ix])) begin
            observation.reject("SETUP_INCOMPLETE_BIND", "Missing actual pre-transaction descriptor");
            return;
        end
        if (transaction.xact_type != svt_usb_types::SETUP_TRANSACTION) return;
        if ((observation.actual_transfer != null) ||
            (transfer.xfer_type != svt_usb_transfer::CONTROL_TRANSFER) ||
            (transfer.device_address !== observation.address) ||
            (transfer.endpoint_number !== 0) ||
            (caliptra_ss_usb_supersession_checker::ocp_supersession_get_setup_line(transfer)
                !== observation.header)) begin
            observation.reject("SETUP_INCOMPLETE_BIND", "Unexpected actual transfer in exclusive epoch");
            return;
        end
        observation.actual_transfer = transfer;
        observation.bindings++;
        if ((transfer.cfg == null) || (transfer.cfg.remote_device_cfg.size() == 0) ||
            (transfer.cfg.remote_device_cfg[0].endpoint_cfg.size() == 0)) begin
            observation.reject("SETUP_INCOMPLETE_BIND", "Actual transfer has no remote EP0 retry configuration");
            return;
        end
        if ((transfer.cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_timeout != 0) ||
            (transfer.cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_error != 0) ||
            (transfer.cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_nak != 0) ||
            (transfer.cfg.remote_device_cfg[0].endpoint_cfg[0].max_retry_due_to_stall != 0))
            observation.reject("SETUP_INCOMPLETE_BIND", "Actual transfer retry budgets are not zero");
        `uvm_info("SETUP_INCOMPLETE_BIND", $sformatf(
            "gen=%0d actual=%0d addr=%0d header=%016h transaction=%0d transactionIndex=%0d preTransaction=%0t",
            observation.generation, transfer.get_inst_id(), observation.address,
            observation.header, transaction.get_inst_id(), transaction_ix, $realtime), UVM_NONE)
    endfunction
    virtual function void pre_usb_20_packet_out_port_put(
        svt_usb_protocol component, int chan_id, svt_usb_packet packet,
        svt_usb_transaction transaction, int packet_ix, svt_usb_transfer transfer,
        int transaction_ix, ref bit drop);
        if (observation == null) return;
        foreach (observation.retired_transfers[i])
            if ((transfer != null) && (transfer == observation.retired_transfers[i])) begin
                drop = 1;
                `uvm_error("SETUP_INCOMPLETE_LATE", "Retired transfer attempted more output")
                return;
            end
        if (!observation.armed || (transfer == null)) return;
        if ((packet != null) && (packet.pid_name == svt_usb_packet::SOF)) return;
        if (transfer != observation.actual_transfer) begin
            drop = 1;
            observation.reject("SETUP_INCOMPLETE_BIND", "Unbound transfer attempted output");
            return;
        end
        if ((packet == null) || (transaction == null)) begin
            drop = 1;
            observation.reject("SETUP_INCOMPLETE_BIND", "Missing original packet/transaction");
            return;
        end
        if ((transaction.xact_type == svt_usb_types::SETUP_TRANSACTION) &&
            (packet.pid_name == svt_usb_packet::SETUP) &&
            (observation.protocol_token == null)) observation.protocol_token = packet;
        else if ((transaction.xact_type == svt_usb_types::SETUP_TRANSACTION) &&
                 (packet.pid_type == svt_usb_packet::DATA) &&
                 (packet.pid_name == svt_usb_packet::DATA0) &&
                 (observation.protocol_token != null) &&
                 (observation.protocol_data == null)) observation.protocol_data = packet;
        else begin
            // This guard is not a success workaround: every attempted retry,
            // repair or subsequent stage invalidates the experiment visibly.
            drop = 1;
            observation.blocked_packets++;
            `uvm_error("SETUP_INCOMPLETE_RETRY", "Blocked retry/repair/post-target protocol output")
        end
    endfunction
endclass

class caliptra_ss_usb_setup_incomplete_link_callback extends svt_usb_link_callback;
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_link_callback)
    caliptra_ss_usb_setup_incomplete_context observation;
    function new(string name = "caliptra_ss_usb_setup_incomplete_link_callback");
        super.new(name);
    endfunction
    virtual function void post_usb_20_packet_in_port_get(
        svt_usb_link component, int chan_id, svt_usb_packet packet, ref bit drop);
        bit [7:0] bytes[];
        logic [63:0] actual_header;
        if ((observation == null) || (packet == null)) return;
        foreach (observation.retired_packets[i])
            if (packet == observation.retired_packets[i]) begin
                drop = 1;
                `uvm_error("SETUP_INCOMPLETE_LATE", "Retired packet dequeued again")
                return;
            end
        if (!observation.armed || (packet.pid_name == svt_usb_packet::SOF)) return;
        if ((packet == observation.protocol_token) && (observation.token_dequeues == 0)) begin
            observation.token_dequeues++;
            observation.link_token = packet;
            observation.token_at = $realtime;
            `uvm_info("SETUP_INCOMPLETE_TOKEN", $sformatf(
                "gen=%0d originalToken=%0d dequeued=%0t", observation.generation,
                packet.get_inst_id(), observation.token_at), UVM_NONE)
            if (drop || (packet.get_device_address_val() !== observation.address) ||
                (packet.ept_num !== 0) || (packet.is_pkt_error_free(0, 0) !== 1'b1))
                observation.reject("SETUP_INCOMPLETE_BIND", "Original SETUP token was not intact/addressed");
        end else if ((packet == observation.protocol_data) &&
                     (observation.token_dequeues == 1) && (observation.data_dequeues == 0)) begin
            if (drop || (packet.speed != svt_usb_types::HS) ||
                (packet.pid_type != svt_usb_packet::DATA) ||
                (packet.pid_name != svt_usb_packet::DATA0) ||
                (packet.get_payload_byte_count() != 8) || (packet.payload == null) ||
                (packet.payload_offset < 0) ||
                (packet.is_pkt_error_free(0, 0) !== 1'b1) ||
                (packet.get_crc16_val(1) !== packet.get_crc16_val(0))) begin
                observation.reject("SETUP_INCOMPLETE_BIND", "Original SETUP DATA0 was not intact/eight bytes");
                return;
            end
            if ((packet.payload_offset > packet.payload.get_pack_byte_cnt()) ||
                (8 > packet.payload.get_pack_byte_cnt() - packet.payload_offset) ||
                !packet.payload.get_bytes(packet.payload_offset, 8, bytes) || (bytes.size() != 8)) begin
                observation.reject("SETUP_INCOMPLETE_BIND", "Original SETUP payload unavailable");
                return;
            end
            foreach (bytes[i]) actual_header[i*8 +: 8] = bytes[i];
            if (actual_header !== observation.header) begin
                observation.reject("SETUP_INCOMPLETE_BIND", "Original SETUP bytes differ from submitted request");
                return;
            end
            observation.original_packet = packet; // Never clone the abort target.
            observation.data_dequeues++;
            observation.dequeue_at = $realtime;
            `uvm_info("SETUP_INCOMPLETE_PACKET", $sformatf(
                "gen=%0d actual=%0d token=%0d originalDATA0=%0d dequeue=%0t bytes=%p CRC=%04h",
                observation.generation, observation.actual_transfer.get_inst_id(),
                observation.link_token.get_inst_id(), packet.get_inst_id(),
                $realtime, bytes, packet.get_crc16_val(0)), UVM_NONE)
        end else begin
            drop = 1;
            observation.blocked_packets++;
            `uvm_error("SETUP_INCOMPLETE_RETRY", "Blocked unbound/repeated non-SOF link packet")
        end
    endfunction
    virtual function void pre_usb_20_data_out_port_put(
        svt_usb_link component, int chan_id, svt_usb_data data, ref bit drop);
        if (observation != null) observation.observe_data(data, 0, drop);
    endfunction
    virtual function void usb_20_packet_in_ended(svt_usb_link component, svt_usb_packet packet);
        if ((observation != null) && observation.armed &&
            (packet != null) && (packet == observation.original_packet)) begin
            observation.packet_ended = 1;
            observation.packet_end_at = $realtime;
        end
    endfunction
endclass

class caliptra_ss_usb_setup_incomplete_physical_callback extends svt_usb_physical_callback;
    `uvm_object_utils(caliptra_ss_usb_setup_incomplete_physical_callback)
    caliptra_ss_usb_setup_incomplete_context observation;
    function new(string name = "caliptra_ss_usb_setup_incomplete_physical_callback");
        super.new(name);
    endfunction
    virtual function void usb_20_link_data_in_ended(svt_usb_physical component, svt_usb_data data);
        if (observation != null) observation.observe_data(data, 1);
    endfunction
endclass
`endif
