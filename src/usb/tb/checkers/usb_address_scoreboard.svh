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
  usb_address_env_cfg cfg;
  logic [63:0] command_address[2];
  logic [63:0] packet_memory_base[2];
  // EP0 reset entries checked since the latest reset of each child domain.
  bit [2:0] reset_entries_seen[2];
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
  bit csr_address_failure[2];

  // Construct the passive checking boundary.
  function new(string name = "usb_address_scoreboard", uvm_component parent = null);
    super.new(name, parent);
    analysis_export = new("analysis_export", this);
    foreach (current_address[i]) begin
      current_address[i] = 0;
      configuration[i] = 0;
    end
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
    if (slot != 0) begin
      csr_address_failure[slot - 1] = 0;
      reset_entries_seen[slot - 1] = '0;
    end
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Observed reset domain=%0d; address/configuration model returned to zero", slot), UVM_LOW)
  endfunction

  // Consume owned completed transactions; never modify an analysis item.
  virtual function void write(usb_ocp_event item);
    int unsigned slot;
    logic [31:0] word;
    logic [`SVT_USB_RESULTS_STATUS_SIZE-1:0] allowed_results;
    if (item == null || cfg == null) `uvm_fatal("USB_ADDRESS_SCB", "Missing observation/configuration")
    if (item.kind == usb_ocp_event::USB_PACKET) return;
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
          if (item.axi_address !== packet_memory_base[index] + 64'(cfg.endpoint_list_base + 4 * entry)) continue;
          reset_entries_seen[index][entry] = 1'b1;
          if (word !== expected[entry]) begin
            reject($sformatf("DEV%0d EP0 reset readback mismatch: entry=%0d actual=%08h expected=%08h", index, entry, word, expected[entry]));
          end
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
        // Firmware writes DEV_ADDR after the status stage; re-arm the CSR check
        // only after the entity answers at its new address.
        addressed_identity[slot] = 0;
        assignments++;
        `uvm_info("USB_ADDRESS_SCB", $sformatf("Observed SetAddress: slot=%0d epoch=%0d old=%02h new=%02h assignments=%0d",
          slot, cfg.epoch, item.address, current_address[slot], assignments), UVM_LOW)
      end
      9: begin
        configuration[slot] = item.setup[2];
      end
      8: begin
        if (item.bytes.size() != 1 || item.bytes[0] !== configuration[slot]) reject("Observed configuration response differs from reset/selection model");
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
          if (item.address !== 0) addressed_identity[slot] = 1;
          if (cfg.final_reset && item.address === 0 && configuration[slot] === 0) begin
            final_default_identity[slot] = 1;
            `uvm_info("USB_ADDRESS_SCB", $sformatf("Default EP0 identity verified after terminal reset: slot=%0d", slot), UVM_LOW)
          end
        end
      end
    endcase
    completion_count++;
    if (completion_count == 1 || completion_count % 32 == 0) begin
      `uvm_info("USB_ADDRESS_SCB", $sformatf("Control completion progress: processed=%0d mismatches=%0d assignments=%0d",
        completion_count, mismatches, assignments), UVM_LOW)
    end
  endfunction

  // Compare observed child identities and report activity without coverage requirements.
  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (identity_known[1] && identity_known[2] && identity[1] === identity[2]) reject("Child fixture identities were not independently distinguishable");
    if (cfg != null && cfg.final_reset) begin
      foreach (reset_entries_seen[i]) begin
        if (reset_entries_seen[i] !== 3'b111) begin
          reject($sformatf("DEV%0d EP0 entries checked after its final reset: %03b, expected 111", i, reset_entries_seen[i]));
        end
      end
    end
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Final totals: processed=%0d mismatches=%0d assignments=%0d reset_entries_seen=%03b/%03b",
      completion_count, mismatches, assignments, reset_entries_seen[0], reset_entries_seen[1]), UVM_LOW)
  endfunction

  // Emit bootstrap context without printing every observed transaction.
  virtual task run_phase(uvm_phase phase);
    `uvm_info("USB_ADDRESS_SCB", "Address/reset model initialized; observing native completions and CSR reset/address state", UVM_LOW)
  endtask
endclass
