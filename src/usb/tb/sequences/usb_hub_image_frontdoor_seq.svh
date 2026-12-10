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

// Standalone checked image transport/oracle; it never serializes descriptors or attaches USB.
class usb_hub_image_frontdoor_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_image_frontdoor_seq)

  typedef enum {PROGRAM_READBACK, READBACK_ONLY} operation_e;
  operation_e operation = PROGRAM_READBACK;
  usb_hub_image_result lifetime;
  protected logic [31:0] expected[];
  protected bit selected[];
  protected logic [31:0] base, active_mask;
  protected usb_hub_image_checker data_checker;
  bit completed;
  int unsigned programmed;
  int unsigned compared;

  // Select programming/readback or independent qualification readback through typed operation.
  function new(string name = "usb_hub_image_frontdoor_seq");
    super.new(name);
  endfunction

  // Freeze the caller's single serialized image or service-contract pattern before bus activity.
  function void configure(const ref logic [31:0] words[], const ref bit programmable[]);
    expected = new[words.size()](words);
    selected = new[programmable.size()](programmable);
  endfunction

  // Reject malformed requests before any architectural access.
  protected function bit validate_request();
    if (expected.size() != USB_HUB_FIFO_SIZE || selected.size() != expected.size() ||
        (!(operation === PROGRAM_READBACK) && !(operation === READBACK_ONLY))) begin
      `uvm_fatal("USB_HUB_IMAGE", "Invalid frontdoor image request")
      return 0;
    end
    foreach (selected[index]) begin
      if (!(selected[index] === !(index inside {12, 13, 15}))) begin
        `uvm_fatal("USB_HUB_IMAGE", "Invalid frontdoor CSR exclusion mask")
        return 0;
      end
    end
    return 1;
  endfunction

  // Program when selected, then feed every architectural observation to the shared comparator.
  protected task transfer_image(output bit transferred);
    logic [31:0] actual;
    transferred = 0;
    if (operation === PROGRAM_READBACK) begin
      foreach (expected[index]) begin
        if (lifetime != null && !p_sequencer.hub_image_access.epoch_matches(lifetime)) return;
        if (!selected[index]) continue;
        write32(USB_HUB, base + 4 * index, expected[index]);
        programmed++;
        if (programmed % 64 == 0) `uvm_info("USB_HUB_IMAGE", $sformatf("Hub image programming checkpoint: words=%0d", programmed), UVM_LOW)
      end
      `uvm_info("USB_HUB_IMAGE", $sformatf("Hub image writes complete: words=%0d; starting full readback comparison", programmed), UVM_LOW)
    end
    foreach (expected[index]) begin
      if (lifetime != null && !p_sequencer.hub_image_access.epoch_matches(lifetime)) return;
      if (!selected[index]) continue;
      read32(USB_HUB, base + 4 * index, actual);
      if (!data_checker.observe(index, actual)) begin
        `uvm_fatal("USB_HUB_IMAGE", "Checked frontdoor image comparison failed; hub stays disabled")
        return;
      end
      compared++;
    end
    transferred = 1;
  endtask

  // Require full readback and disabled state before submitting optional lifetime completion.
  protected task finish_operation();
    logic [31:0] control;
    ral_read32("HUB_IMAGE_STILL_DISABLED", p_sequencer.reg_model.combo.hub.CONTROL, control);
    if (lifetime != null && !p_sequencer.hub_image_access.epoch_matches(lifetime)) return;
    if (!data_checker.finish() || !((control & active_mask) === 32'b0) ||
        (operation === PROGRAM_READBACK && programmed != compared)) begin
      `uvm_fatal("USB_HUB_IMAGE", "Hub image completion/pre-enable invariant failed; no attach permitted")
      return;
    end
    if (lifetime != null && !p_sequencer.hub_image_access.finish_frontdoor(lifetime, programmed, compared)) return;
    completed = 1;
    `uvm_info("USB_HUB_IMAGE", $sformatf("Frontdoor operation verified: operation=%s written=%0d matched=%0d mismatches=0 pending=0",
      operation.name(), programmed, compared), UVM_LOW)
  endtask

  // Keep the entire frontdoor flow here; lifecycle validity/readiness remain service-owned.
  virtual task body();
    logic [31:0] control;
    bit transferred;
    completed = 0;
    programmed = 0;
    compared = 0;
    if (!validate_request()) return;
    data_checker = usb_hub_image_checker::type_id::create("frontdoor_checker");
    data_checker.configure("FRONTDOOR_READBACK", expected, selected);
    base = mem_word_offset(USB_HUB, p_sequencer.reg_model.combo.hub.DESCRIPTOR_LOW.m_mem, 0);
    active_mask = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE) |
                  ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.DCON);
    ral_read32("HUB_IMAGE_DISABLED", p_sequencer.reg_model.combo.hub.CONTROL, control);
    if (lifetime != null && !p_sequencer.hub_image_access.epoch_matches(lifetime)) return;
    if (!((control & active_mask) === 32'b0)) begin
      `uvm_fatal("USB_HUB_IMAGE", "Hub image access requires disabled/disconnected state")
      return;
    end
    `uvm_info("USB_HUB_IMAGE", $sformatf("Starting frontdoor image operation=%s base=%08h capacity=%0d",
      operation.name(), base, expected.size()), UVM_LOW)
    transfer_image(transferred);
    if (!transferred) return;
    finish_operation();
  endtask
endclass
