// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Predict address epochs from passive native completions and checked CSR responses.
class usb_address_scoreboard extends uvm_scoreboard;
  `uvm_component_utils(usb_address_scoreboard)
  uvm_analysis_imp #(usb_ocp_event, usb_address_scoreboard) analysis_export;
  uvm_analysis_port #(usb_address_evidence) checked_ap;
  usb_address_env_cfg cfg;
  usb_address_probe_policy probe;
  logic [63:0] command_address[2];
  logic [31:0] address_mask[2];
  logic [31:0] reset_mask[2];
  int unsigned address_shift[2];
  logic [6:0] current_address[3];
  logic [7:0] configuration[3];
  logic [7:0] identity[3][$];
  bit identity_known[3];
  bit addressed_identity[3];
  bit final_default_identity[3];
  bit reset_seen[2];
  int unsigned assignments;
  int unsigned completion_count;
  int unsigned mismatches;
  int unsigned silence_checks;
  realtime assigned_at[3];
  bit recovery_pending[3];
  bit recovery_start_valid[3];
  bit state_verified[3];
  bit epoch_verified[4];
  bit csr_address_failure[2];

  // Construct the passive checking boundary and independently fan out evidence.
  function new(string name = "usb_address_scoreboard", uvm_component parent = null);
    super.new(name, parent);
    analysis_export = new("analysis_export", this);
    checked_ap = new("checked_ap", this);
    foreach (current_address[i]) begin
      current_address[i] = 0;
      configuration[i] = 0;
    end
  endfunction

  // Publish owned checked context; coverage never receives stimulus intent.
  function void publish(usb_address_evidence::kind_e kind, int unsigned slot, logic [6:0] address = 0,
                        logic [20:0] addresses = 0, int unsigned entry = 0);
    usb_address_evidence item;
    item = usb_address_evidence::type_id::create("checked_address_evidence");
    item.kind = kind;
    item.slot = slot;
    item.address = address;
    item.addresses = addresses;
    item.entry = entry;
    item.final_epoch = cfg.final_reset;
    if (kind == usb_address_evidence::SILENCE && !cfg.final_reset) item.before_new_setup = recovery_pending[slot];
    checked_ap.write(item);
  endfunction

  // Retain all mismatches with stable context; no success-shaped replacement.
  function void reject(string reason);
    mismatches++;
    `uvm_error("USB_ADDRESS_SCB", reason)
  endfunction

  // Reset an observed domain; retain terminal default proof only across another zero-state reset.
  function void reset_domain(int unsigned slot);
    if (!cfg.final_reset || current_address[slot] !== 0 || configuration[slot] !== 0) begin
      final_default_identity[slot] = 0;
    end
    current_address[slot] = 0;
    configuration[slot] = 0;
    addressed_identity[slot] = 0;
    state_verified[slot] = 0;
    if (slot != 0) begin
      csr_address_failure[slot - 1] = 0;
    end
    recovery_pending[slot] = 0;
    recovery_start_valid[slot] = 0;
    if (cfg.final_reset) publish(usb_address_evidence::RESET, slot);
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Observed reset domain=%0d; address/configuration model returned to zero", slot), UVM_LOW)
  endfunction

  // Consume owned completed transactions; never modify an analysis item.
  virtual function void write(usb_ocp_event item);
    int unsigned slot;
    logic [31:0] word;
    logic [`SVT_USB_RESULTS_STATUS_SIZE-1:0] allowed_results;
    if (item == null || cfg == null) `uvm_fatal("USB_ADDRESS_SCB", "Missing observation/configuration")
    if (item.kind == usb_ocp_event::USB_PACKET) begin
      if (probe != null && probe.active) begin
        if (item.host_tx && item.pid === svt_usb_packet::SETUP && item.address === probe.address && item.packet_valid) begin
          probe.sent_setup_tokens++;
          if (!cfg.final_reset && item.packet_started_at < assigned_at[probe.slot] + usb_init_host_seq::SET_ADDRESS_RECOVERY) begin
            probe.recovery_valid = 0;
          end
        end
        if (!item.host_tx) begin
          probe.received_packets++;
          if (probe.sent_setup_tokens != 0 && probe.recovery_valid) begin
            reject($sformatf("DUT responded during old-address silence probe: address=%02h pid=%s", probe.address, item.pid.name()));
          end
        end
      end else if (item.host_tx && item.pid === svt_usb_packet::SETUP && item.packet_valid) begin
        foreach (current_address[i]) begin
          if (current_address[i] !== 0 && item.address === current_address[i] && recovery_pending[i]) begin
            recovery_start_valid[i] = item.packet_started_at >= assigned_at[i] + usb_init_host_seq::SET_ADDRESS_RECOVERY;
            recovery_pending[i] = 0;
          end
        end
      end
      return;
    end
    if (item.kind == usb_ocp_event::USB_RESET) begin
      // Software recovery can finish while SE0 is still being driven. Do not
      // discard its actual readback evidence again at reset completion.
      if (!item.reset_complete) begin
        foreach (current_address[i]) reset_domain(i);
      end
      return;
    end
    if (item.kind == usb_ocp_event::AXI_COMPLETED) begin
      if (item.write_access || !item.response_ok || item.bytes.size() != 4) return;
      word = {item.bytes[3], item.bytes[2], item.bytes[1], item.bytes[0]};
      if (cfg.final_reset && item.manager inside {1, 3}) begin
        int unsigned index;
        logic [31:0] expected[3];
        index = item.manager == 1 ? 0 : 1;
        // Guide4.2.1/4.2.2 defines EP0 OUT/SETUP/IN layout and field encoding.
        expected[0] = 32'h8000_4000 | (cfg.ep0_out_offset >> 6);
        expected[1] = cfg.setup_offset >> 6;
        expected[2] = cfg.ep0_in_offset >> 6;
        for (int unsigned entry = 0; entry < 3; entry++) begin
          if (item.axi_address !== 64'(cfg.endpoint_list_base + 4 * entry)) continue;
          if (word !== expected[entry]) begin
            reject($sformatf("DEV%0d EP0 reset readback mismatch: entry=%0d actual=%08h expected=%08h", index, entry, word, expected[entry]));
          end else publish(usb_address_evidence::STORAGE, index + 1, 0, 0, entry);
        end
        return;
      end
      for (int unsigned i = 0; i < 2; i++) begin
        if (item.manager != (i == 0 ? 0 : 2) || item.axi_address !== command_address[i]) continue;
        if ($isunknown(word & (address_mask[i] | reset_mask[i]))) reject("Unknown address/reset state in completed CSR observation");
        if ((word & reset_mask[i]) === reset_mask[i]) begin
          if (!reset_seen[i]) reset_domain(i + 1);
          reset_seen[i] = 1;
          if ((word & address_mask[i]) !== 0) reject($sformatf("DEV%0d raw reset observation did not return address zero", i));
        end else begin
          reset_seen[i] = 0;
          if ((addressed_identity[i + 1] || final_default_identity[i + 1]) && !csr_address_failure[i] &&
              ((word & address_mask[i]) >> address_shift[i]) !== 32'(current_address[i + 1])) begin
            reject($sformatf("DEV%0d address changed without observed reset/SetAddress", i));
            csr_address_failure[i] = 1;
          end
        end
      end
      return;
    end
    if (item.kind != usb_ocp_event::USB_TRANSFER || item.endpoint !== 0) return;
    slot = item.device_slot;
    if (slot > 2) begin
      `uvm_error("USB_ADDRESS_OBS", "Native EP0 completion has no hub/DEV0/DEV1 source context")
      return;
    end
    if (item.expected_device_timeout) begin
      allowed_results = '0;
      allowed_results[2] = 1;
      allowed_results[7] = 1;
      if (probe == null) `uvm_fatal("USB_ADDRESS_OBS", "Old-address probe completion lacks observation policy")
      if (probe.sent_setup_tokens == 0 || !probe.recovery_valid) begin
        `uvm_error("USB_ADDRESS_OBS", "Old-address probe lacks transmitted SETUP evidence after full SetAddress recovery; silence not verified")
        return;
      end
      // A native read payload window may retain allocated intent bytes after
      // timeout. Actual packet absence, not that window, proves silence.
      if (!item.native_aborted || item.results !== allowed_results || probe.received_packets != 0) begin
        reject($sformatf("Old-address probe responded or ended unexpectedly: slot=%0d address=%02h results=%h", slot, item.address, item.results));
      end else begin
        silence_checks++;
        publish(usb_address_evidence::SILENCE, slot, current_address[slot]);
      end
      return;
    end
    allowed_results = '0;
    if (item.setup[0][7] === 0 && item.setup[6] === 0 && item.setup[7] === 0) allowed_results[5] = 1;
    if (item.transfer_type !== svt_usb_transfer::CONTROL_TRANSFER ||
        $isunknown({item.address, item.setup[0], item.setup[1], item.setup[2], item.setup[3],
                    item.setup[4], item.setup[5], item.setup[6], item.setup[7]})) begin
      `uvm_error("USB_ADDRESS_OBS", $sformatf("Missing known control-request context: slot=%0d address=%02h", slot, item.address))
      return;
    end
    if (!item.transfer_ok || item.results !== allowed_results) begin
      reject($sformatf("Unexpected failed control completion: slot=%0d address=%02h", slot, item.address));
      return;
    end
    if (item.address !== current_address[slot]) begin
      `uvm_error("USB_ADDRESS_OBS", $sformatf("Completion source/address correlation mismatch: slot=%0d actual=%02h expected=%02h",
        slot, item.address, current_address[slot]))
      return;
    end
    case (item.setup[1])
      5: begin
        current_address[slot] = item.setup[2][6:0];
        assigned_at[slot] = item.observed_at;
        recovery_pending[slot] = 1;
        recovery_start_valid[slot] = 0;
        state_verified[slot] = 0;
        assignments++;
        publish(usb_address_evidence::ASSIGNED, slot, current_address[slot]);
        `uvm_info("USB_ADDRESS_SCB", $sformatf("Observed SetAddress: slot=%0d epoch=%0d old=%02h new=%02h assignments=%0d",
          slot, cfg.epoch, item.address, current_address[slot], assignments), UVM_LOW)
      end
      9: begin
        configuration[slot] = item.setup[2];
        state_verified[slot] = 0;
      end
      8: begin
        if (item.bytes.size() != 1 || item.bytes[0] !== configuration[slot]) reject("Observed configuration response differs from reset/selection model");
        else if (item.address !== 0) begin
          state_verified[slot] = 1;
          publish(usb_address_evidence::STATE, slot, item.address);
        end
      end
      6: begin
        if (item.setup[0] === 8'h80 && item.setup[3] === 1 && item.bytes.size() == 18) begin
          if (!identity_known[slot]) begin
            identity[slot] = item.bytes;
            identity_known[slot] = 1;
          end else if (identity[slot] !== item.bytes) begin
            reject($sformatf("Descriptor identity changed/routed across address epochs: slot=%0d", slot));
            return;
          end
          if (item.address !== 0) begin
            if (!recovery_start_valid[slot]) begin
              `uvm_error("USB_ADDRESS_OBS", "Addressed identity response lacks post-recovery native SETUP evidence; lifecycle not verified")
              return;
            end
            addressed_identity[slot] = 1;
            publish(usb_address_evidence::IDENTITY, slot, item.address);
          end
          if (cfg.final_reset && item.address === 0 && configuration[slot] === 0) begin
            final_default_identity[slot] = 1;
            publish(usb_address_evidence::DEFAULT_IDENTITY, slot);
            `uvm_info("USB_ADDRESS_SCB", $sformatf("Default EP0 identity verified after terminal reset: slot=%0d", slot), UVM_LOW)
          end
        end
      end
    endcase
    // Deduplicate observed tuple coverage without requiring any tuple to occur.
    if (!cfg.final_reset && !epoch_verified[cfg.epoch] &&
        addressed_identity[0] && addressed_identity[1] && addressed_identity[2] &&
        state_verified[0] && state_verified[1] && state_verified[2] &&
        current_address[0] === cfg.pattern(cfg.epoch) &&
        current_address[1] === cfg.pattern(cfg.epoch + 1) &&
        current_address[2] === cfg.pattern(cfg.epoch + 2)) begin
      epoch_verified[cfg.epoch] = 1;
      publish(usb_address_evidence::EPOCH, 0, 0, {current_address[0], current_address[1], current_address[2]});
      `uvm_info("USB_ADDRESS_SCB", $sformatf("Observed complete unique-address/identity/state epoch=%0d tuple=%02h/%02h/%02h",
        cfg.epoch, current_address[0], current_address[1], current_address[2]), UVM_LOW)
    end
    completion_count++;
    if (completion_count == 1 || completion_count % 32 == 0) begin
      `uvm_info("USB_ADDRESS_SCB", $sformatf("Control completion progress: processed=%0d mismatches=%0d assignments=%0d silence=%0d",
        completion_count, mismatches, assignments, silence_checks), UVM_LOW)
    end
  endfunction

  // Compare observed child identities and report activity without coverage requirements.
  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (identity_known[1] && identity_known[2] && identity[1] === identity[2]) reject("Child fixture identities were not independently distinguishable");
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Final totals: processed=%0d mismatches=%0d assignments=%0d silence=%0d",
      completion_count, mismatches, assignments, silence_checks), UVM_LOW)
  endfunction

  // Emit bootstrap context without printing every observed transaction.
  virtual task run_phase(uvm_phase phase);
    `uvm_info("USB_ADDRESS_SCB", "Address/reset model initialized; observing native completions, physical silence and CSR reset/address state", UVM_LOW)
  endtask
endclass
