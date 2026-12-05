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

// Sample only checked passive evidence, never intended sequence values.
class usb_address_coverage extends uvm_subscriber #(usb_address_evidence);
  `uvm_component_utils(usb_address_coverage)
  int unsigned samples;

  covergroup address_cg with function sample(int unsigned slot, logic [6:0] address);
    option.per_instance = 1;
    entity: coverpoint slot { bins entities[] = {[0:2]}; }
    pattern: coverpoint address { bins required[] = {7'h01, 7'h2a, 7'h55, 7'h7f}; }
    entity_pattern: cross entity, pattern;
    bit0: coverpoint address[0];
    bit1: coverpoint address[1];
    bit2: coverpoint address[2];
    bit3: coverpoint address[3];
    bit4: coverpoint address[4];
    bit5: coverpoint address[5];
    bit6: coverpoint address[6];
  endgroup

  covergroup epoch_cg with function sample(logic [20:0] addresses);
    option.per_instance = 1;
    tuple: coverpoint addresses {
      bins epoch0 = {{7'h01, 7'h2a, 7'h55}};
      bins epoch1 = {{7'h2a, 7'h55, 7'h7f}};
      bins epoch2 = {{7'h55, 7'h7f, 7'h01}};
      bins epoch3 = {{7'h7f, 7'h01, 7'h2a}};
    }
  endgroup

  covergroup lifecycle_cg with function sample(int unsigned slot, logic [6:0] address, int unsigned stage);
    option.per_instance = 1;
    entity: coverpoint slot { bins entities[] = {[0:2]}; }
    pattern: coverpoint address { bins required[] = {7'h01, 7'h2a, 7'h55, 7'h7f}; }
    operation: coverpoint stage {
      bins status_complete = {0};
      bins addressed_identity = {1};
      bins old_address_silent_before_new_setup = {2};
      bins addressed_state = {3};
      bins old_address_silent_after_new_setup = {4};
    }
    entity_pattern_operation: cross entity, pattern, operation;
  endgroup

  covergroup cleanup_cg with function sample(int unsigned slot, bit final_epoch, int unsigned stage);
    option.per_instance = 1;
    entity: coverpoint slot { bins entities[] = {[0:2]}; }
    final_reset: coverpoint final_epoch { bins terminal = {1}; ignore_bins intermediate = {0}; }
    operation: coverpoint stage { bins reset = {0}; bins default_identity = {1}; bins old_address_silent = {2}; }
    entity_final_reset: cross entity, final_reset, operation;
  endgroup

  covergroup storage_cg with function sample(int unsigned controller, int unsigned entry);
    option.per_instance = 1;
    device: coverpoint controller { bins controllers[] = {[0:1]}; }
    ep0_entry: coverpoint entry { bins descriptors[] = {[0:2]}; }
    device_entry: cross device, ep0_entry;
  endgroup

  // Construct all coverage instances through the standard SV covergroup API.
  function new(string name = "usb_address_coverage", uvm_component parent = null);
    super.new(name, parent);
    address_cg = new();
    epoch_cg = new();
    lifecycle_cg = new();
    cleanup_cg = new();
    storage_cg = new();
  endfunction

  // One checked observation can feed coverage, audit logging and future consumers.
  virtual function void write(usb_address_evidence t);
    usb_address_evidence item = t;
    if (item == null) `uvm_fatal("USB_ADDRESS_COV", "Null checked evidence")
    case (item.kind)
      usb_address_evidence::ASSIGNED: begin
        address_cg.sample(item.slot, item.address);
        lifecycle_cg.sample(item.slot, item.address, 0);
      end
      usb_address_evidence::IDENTITY: lifecycle_cg.sample(item.slot, item.address, 1);
      usb_address_evidence::STATE: lifecycle_cg.sample(item.slot, item.address, 3);
      usb_address_evidence::SILENCE: begin
        if (item.final_epoch) cleanup_cg.sample(item.slot, 1, 2);
        else lifecycle_cg.sample(item.slot, item.address, item.before_new_setup ? 2 : 4);
      end
      usb_address_evidence::RESET: if (item.final_epoch) cleanup_cg.sample(item.slot, 1, 0);
      usb_address_evidence::DEFAULT_IDENTITY: cleanup_cg.sample(item.slot, item.final_epoch, 1);
      usb_address_evidence::STORAGE: storage_cg.sample(item.slot - 1, item.entry);
      usb_address_evidence::EPOCH: epoch_cg.sample(item.addresses);
    endcase
    samples++;
    if (samples == 1 || samples % 32 == 0) `uvm_info("USB_ADDRESS_COV", $sformatf("Checked observation progress: samples=%0d", samples), UVM_LOW)
  endfunction

  // Coverage has no objections or driving; the producer/checker owns completeness.
  virtual task run_phase(uvm_phase phase);
    `uvm_info("USB_ADDRESS_COV", "Passive coverage active for entity/pattern/lifecycle/epoch/default/reset/storage observations", UVM_LOW)
  endtask

  // Report sampling activity, not a measured score or runtime acceptance claim.
  virtual function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info("USB_ADDRESS_COV", $sformatf("Final checked evidence samples=%0d; coverage scores require separate VDB evidence", samples), UVM_LOW)
  endfunction
endclass
