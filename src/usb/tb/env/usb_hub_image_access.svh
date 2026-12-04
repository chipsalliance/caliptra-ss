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

import "DPI-C" context function int usb_hub_image_native_abi();
import "DPI-C" context function chandle usb_hub_image_native_open(string instance_path, int unsigned words);
import "DPI-C" context function string usb_hub_image_native_name(chandle handle);
import "DPI-C" context function int usb_hub_image_native_peek(chandle handle, int unsigned index,
                                                          output int unsigned data, output int unsigned unknown);
import "DPI-C" context function int usb_hub_image_native_deposit(chandle handle, int unsigned index, int unsigned data);
import "DPI-C" context function int usb_hub_image_native_close(chandle handle);
import "DPI-C" context function string usb_hub_image_native_error();

// Own checked native access and reset lifetime; lookup is lazy and never required by hub_bypass/OCP tests.
class usb_hub_image_access extends uvm_component;
  `uvm_component_utils(usb_hub_image_access)

  // MHPI uses the source instance path and a documented explicit hierarchy delimiter.
  protected string instance_path = "usb_top_tb.dut.u_hub_compound.usb_ep0_hub_descr_1";
  protected virtual usb_hub_image_control_if control;
  protected chandle native_handle;
  protected usb_hub_image_result active_result;
  protected bit busy;
  protected bit ready;
  protected bit frontdoor_pending;
  protected bit authorization_granted;
  protected bit authorization_pending;
  protected bit active_session;
  protected usb_hub_image_result granted_result;
  protected bit csr_baseline_valid;
  protected logic [31:0] csr_baseline[3];
  protected longint unsigned next_identity;
  string detail;

  // No native handles are acquired during construction.
  function new(string name = "usb_hub_image_access", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Bind the standalone control abstraction, with an optional instance-specific native identity.
  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(virtual usb_hub_image_control_if)::get(this, "", "control_vif", control) || control == null) begin
      `uvm_fatal("USB_HUB_IMAGE_ACCESS", "Missing hub image control VIF")
    end
    void'(uvm_config_db#(string)::get(this, "", "native_instance_path", instance_path));
  endfunction

  // Centralize the three co-resident CSR exclusions for the selected storage ABI.
  function bit programmable_word(int unsigned index);
    return index < USB_HUB_FIFO_SIZE && !(index inside {12, 13, 15});
  endfunction

  // Ignore only fields refreshed by RTL while the quiescent load is running.
  protected function logic [31:0] csr_stable_mask(int unsigned slot);
    case (slot)
      0: return ~(32'h00c0_0000 | 32'h1000_0000); // CONTROL speed and VBUS.
      1: return ~32'h0000_000f; // LPM HIRD from hardware.
      default: return '1;
    endcase
  endfunction

  // Resolve the actual array and every indexed word before the first native write.
  function bit qualify();
    int native_abi;
    if (native_handle != null) return 1;
    native_abi = usb_hub_image_native_abi();
    if (!(native_abi === 3)) begin
      detail = $sformatf("Native backend ABI mismatch: expected=3 actual=%0d", native_abi);
      return 0;
    end
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Qualifying native backend: ABI=%0d mixed_instance=%s leaf=ep0_mem words=%0d holes=12,13,15",
      native_abi, instance_path, USB_HUB_FIFO_SIZE), UVM_LOW)
    native_handle = usb_hub_image_native_open(instance_path, USB_HUB_FIFO_SIZE);
    if (native_handle == null) begin
      detail = usb_hub_image_native_error();
      return 0;
    end
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Exact native storage/geometry resolved: array=%s; dynamic mapping/ownership checks remain required",
      usb_hub_image_native_name(native_handle)), UVM_LOW)
    return 1;
  endfunction

  // Return actual storage only; unknown/weak/held values and native failures cannot compare successfully.
  function bit peek(int unsigned index, output logic [31:0] observed);
    int unsigned data, unknown;
    observed = 'x;
    if (native_handle == null || index >= USB_HUB_FIFO_SIZE) begin
      detail = "Native peek requires a qualified handle and in-range index";
      return 0;
    end
    if (usb_hub_image_native_peek(native_handle, index, data, unknown) != 1) begin
      detail = $sformatf("Native peek failed: word=%0d %s", index, usb_hub_image_native_error());
      return 0;
    end
    if (unknown != 0) begin
      detail = $sformatf("Native peek contains unknown/non-binary bits: word=%0d value=%08h unknown_mask=%08h", index, data, unknown);
      return 0;
    end
    observed = data;
    return 1;
  endfunction

  // Normalize native deposit status and preserve failure detail at the service boundary.
  protected virtual function bit deposit_word(int unsigned index, logic [31:0] expected);
    if (usb_hub_image_native_deposit(native_handle, index, expected) != 1) begin
      detail = $sformatf("Native deposit failed at word=%0d: %s", index, usb_hub_image_native_error());
      return 0;
    end
    return 1;
  endfunction

  // Capture stable CSR fields before work, then continuously preserve them until load completion/reset.
  protected function bit capture_csrs();
    int unsigned indices[3] = '{12, 13, 15};
    foreach (indices[slot]) if (!peek(indices[slot], csr_baseline[slot])) return 0;
    if (!((csr_baseline[0] & 32'h0001_0001) === 32'b0)) begin
      detail = "Native loading requires hub ENABLE/DCON clear";
      return 0;
    end
    csr_baseline_valid = 1;
    return 1;
  endfunction

  // This checker never drives the store and masks only explicitly live fields.
  protected function bit check_csrs();
    int unsigned indices[3] = '{12, 13, 15};
    logic [31:0] actual;
    foreach (indices[slot]) begin
      if (!peek(indices[slot], actual)) return 0;
      if (!((actual & csr_stable_mask(slot)) === (csr_baseline[slot] & csr_stable_mask(slot)))) begin
        detail = $sformatf("Co-resident CSR changed: word=%0d expected=%08h actual=%08h stable_mask=%08h",
          indices[slot], csr_baseline[slot], actual, csr_stable_mask(slot));
        return 0;
      end
    end
    return 1;
  endfunction

  // Invalidate shared result/readiness without releasing an in-progress caller's ownership early.
  protected function void invalidate(string reason);
    detail = reason;
    ready = 0;
    csr_baseline_valid = 0;
    frontdoor_pending = 0;
    authorization_granted = 0;
    authorization_pending = 0;
    active_session = 0;
    granted_result = null;
    if (active_result != null) begin
      active_result.valid = 0;
      active_result.detail = reason;
    end
  endfunction

  // Finish a rejected/interrupted request with its partial counts intact.
  protected function void fail_load(string reason);
    detail = reason;
    invalidate(reason);
    busy = 0;
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Load rejected/cancelled: %s", reason), UVM_LOW)
  endfunction

  // Consumers may use only the last complete result from the actual current reset epoch.
  function bit is_current(usb_hub_image_result result);
    if (result == null) return 0;
    return epoch_matches(result) && result.valid && ready && !busy;
  endfunction

  // Frontdoor transport may check an in-progress result before it becomes ready.
  function bit epoch_matches(usb_hub_image_result result);
    if (result == null) return 0;
    return result == active_result && (control.reset_n === 1'b1) && result.reset_epoch == control.reset_epoch;
  endfunction

  // Derive counts from the selected geometry and exclusions rather than a fixed image size.
  protected function int unsigned programmable_count();
    int unsigned count = 0;
    for (int unsigned index = 0; index < USB_HUB_FIFO_SIZE; index++) if (programmable_word(index)) count++;
    return count;
  endfunction

  // Start a bus-owned image lifetime without requesting native backend capability.
  function usb_hub_image_result begin_frontdoor();
    if (busy || authorization_granted || authorization_pending || active_session) begin
      `uvm_fatal("USB_HUB_IMAGE_ACCESS", "Frontdoor image ownership conflicts with an active operation")
      return null;
    end
    if (!(control.reset_n === 1'b1)) begin detail = "Frontdoor load requested in reset"; return null; end
    invalidate("New frontdoor image request");
    busy = 1;
    frontdoor_pending = 1;
    active_result = usb_hub_image_result::type_id::create("frontdoor_result", this);
    active_result.identity = ++next_identity;
    active_result.reset_epoch = control.reset_epoch;
    active_result.transport = USB_HUB_IMAGE_FRONTDOOR;
    active_result.verification = USB_HUB_IMAGE_FRONTDOOR_READBACK;
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Frontdoor lifetime started: identity=%0d epoch=%0d",
      active_result.identity, active_result.reset_epoch), UVM_LOW)
    return active_result;
  endfunction

  // Hold readiness while the optional MEMORY/FRONTDOOR_READBACK policy performs its bus oracle.
  function bit begin_frontdoor_readback(usb_hub_image_result result);
    if (!is_current(result) || authorization_granted || authorization_pending || active_session) return 0;
    ready = 0;
    result.valid = 0;
    result.verification = USB_HUB_IMAGE_FRONTDOOR_READBACK;
    busy = 1;
    frontdoor_pending = 1;
    return 1;
  endfunction

  // Accept complete checked bus counts only for the same unreset load identity.
  function bit finish_frontdoor(usb_hub_image_result result, int unsigned written, int unsigned compared);
    if (result == null || result != active_result) begin
      detail = "Stale/missing frontdoor completion ignored";
      return 0;
    end
    if (!epoch_matches(result) || !busy || !frontdoor_pending || compared != programmable_count() ||
        ((result.transport === USB_HUB_IMAGE_FRONTDOOR) && written != compared) ||
        ((result.transport === USB_HUB_IMAGE_MEMORY) && (written != 0 || result.written != compared || result.matched != compared))) begin
      fail_load("Frontdoor completion has stale epoch or incomplete/incorrect counts");
      return 0;
    end
    if (result.transport === USB_HUB_IMAGE_FRONTDOOR) begin
      result.written = written;
      result.matched = compared;
    end
    result.frontdoor_matched = compared;
    result.valid = 1;
    ready = 1;
    busy = 0;
    frontdoor_pending = 0;
    result.detail = "Complete checked frontdoor verification in current epoch";
    detail = result.detail;
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Frontdoor lifetime verified: identity=%0d epoch=%0d written=%0d matched=%0d",
      result.identity, result.reset_epoch, written, compared), UVM_LOW)
    return 1;
  endfunction

  // End a lease only after architectural disable/readback; a queued command cannot be silently forgotten.
  function void end_session();
    if (busy || authorization_granted || authorization_pending) begin
      `uvm_fatal("USB_HUB_IMAGE_ACCESS", "Cannot end an in-progress image/control operation")
      return;
    end
    invalidate("Architecturally disabled image session ended");
  endfunction

  // Atomically recheck the grant and arm reset fail-stop before any sequencer/driver submission can block.
  protected function bit begin_control_submission(usb_hub_image_result result);
    if (authorization_pending || !authorization_granted || granted_result != result || !is_current(result)) begin
      detail = "Image authorization revoked before control submission";
      return 0;
    end
    authorization_granted = 0;
    authorization_pending = 1;
    return 1;
  endfunction

  // Grants are checked before and after the handoff; old callbacks cannot restore a revoked image.
  task authorize_control(usb_hub_image_result result, output bit permitted);
    permitted = 0;
    if (result == null) begin detail = "Missing image result at control authorization"; return; end
    if (authorization_pending || authorization_granted || !is_current(result)) begin
      detail = "Stale/conflicting image authorization request rejected";
      return;
    end
    if (!is_current(result)) begin detail = "Image result is not current at control authorization"; return; end
    authorization_granted = 1;
    granted_result = result;
    permitted = begin_control_submission(result);
    if (permitted) begin
      `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Control submission fenced through response/readback: identity=%0d epoch=%0d",
        result.identity, result.reset_epoch), UVM_LOW)
    end
  endtask

  // Keep the fence active through checked response and architectural readback, not merely request construction.
  function bit finish_control(usb_hub_image_result result);
    if (!authorization_pending || granted_result != result || !is_current(result)) begin
      detail = "Stale image/control completion rejected";
      return 0;
    end
    authorization_pending = 0;
    granted_result = null;
    active_session = 1;
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Authorized control accepted/read back: identity=%0d epoch=%0d",
      result.identity, result.reset_epoch), UVM_LOW)
    return 1;
  endfunction

  // Snapshot, deposit only permitted words, then compare actual storage after two full bus edges.
  task load(const ref logic [31:0] words[], const ref bit programmable[], output usb_hub_image_result result);
    logic [31:0] expected[];
    bit selected[];
    logic [31:0] actual;
    usb_hub_image_checker data_checker;
    int unsigned required_count;
    if (busy || authorization_granted || authorization_pending || active_session) begin
      `uvm_fatal("USB_HUB_IMAGE_ACCESS", "Concurrent native image ownership is forbidden")
      result = null;
      return;
    end
    invalidate("New native image request");
    detail = "";
    busy = 1;
    ready = 0;
    csr_baseline_valid = 0;
    result = usb_hub_image_result::type_id::create("load_result", this);
    result.identity = ++next_identity;
    result.reset_epoch = control.reset_epoch;
    result.transport = USB_HUB_IMAGE_MEMORY;
    result.verification = USB_HUB_IMAGE_LOCAL_MEMORY;
    active_result = result;
    expected = new[words.size()](words);
    selected = new[programmable.size()](programmable);
    required_count = 0;
    if (expected.size() != USB_HUB_FIFO_SIZE || selected.size() != USB_HUB_FIFO_SIZE || !(control.reset_n === 1'b1)) begin
      fail_load("Invalid native load geometry or reset asserted");
      return;
    end
    foreach (selected[index]) begin
      if (selected[index] != programmable_word(index) || (selected[index] && $isunknown(expected[index]))) begin
        fail_load($sformatf("Invalid exclusion mask/unknown expected data at word=%0d", index));
        return;
      end
      if (selected[index]) required_count++;
    end
    if (!qualify()) begin fail_load(detail); return; end
    @(negedge control.clk);
    if (!(control.reset_n === 1'b1) || result.reset_epoch != control.reset_epoch) begin
      fail_load("Reset before first native deposit");
      return;
    end
    if (!capture_csrs()) begin fail_load(detail); return; end
    data_checker = usb_hub_image_checker::type_id::create("native_checker", this);
    data_checker.configure("NATIVE_STORAGE", expected, selected);
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Starting checked native load: identity=%0d epoch=%0d required=%0d",
      result.identity, result.reset_epoch, required_count), UVM_LOW)
    foreach (expected[index]) begin
      if (!selected[index]) continue;
      @(negedge control.clk);
      if (!(control.reset_n === 1'b1) || result.reset_epoch != control.reset_epoch) begin
        fail_load($sformatf("Reset interrupted load after %0d deposits", result.written));
        return;
      end
      if (!deposit_word(index, expected[index])) begin fail_load(detail); return; end
      result.written++;
      if (result.written % 64 == 0) begin
        `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Native load checkpoint: identity=%0d written=%0d",
          result.identity, result.written), UVM_LOW)
      end
    end
    `uvm_info("USB_HUB_IMAGE_ACCESS", "All native deposits returned; waiting for two bus rising edges and settled falling edge", UVM_LOW)
    repeat (2) @(posedge control.clk);
    @(negedge control.clk);
    if (!(control.reset_n === 1'b1) || result.reset_epoch != control.reset_epoch) begin
      fail_load("Reset during native persistence wait");
      return;
    end
    foreach (expected[index]) begin
      if (!selected[index]) continue;
      if (!peek(index, actual)) begin fail_load(detail); return; end
      if (!data_checker.observe(index, actual)) begin fail_load($sformatf("Local verification failed: word=%0d", index)); return; end
      result.matched++;
    end
    if (!data_checker.finish() || !check_csrs()) begin fail_load({"Native completion/CSR check failed: ", detail}); return; end
    if (!(control.reset_n === 1'b1) || result.reset_epoch != control.reset_epoch || result.matched != required_count) begin
      fail_load("Native completion epoch/count mismatch");
      return;
    end
    csr_baseline_valid = 0;
    busy = 0;
    ready = 1;
    result.valid = 1;
    result.detail = "Complete checked native load in current reset epoch";
    detail = result.detail;
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Native load verified: identity=%0d epoch=%0d written=%0d matched=%0d",
      result.identity, result.reset_epoch, result.written, result.matched), UVM_LOW)
  endtask

  // Continuously observe reset lifetime and preserve co-resident CSRs during native loading.
  virtual task run_phase(uvm_phase phase);
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Reset observer active: reset_n=%b epoch=%0d; native lookup deferred",
      control.reset_n, control.reset_epoch), UVM_LOW)
    fork
      forever begin
        bit must_stop;
        @(negedge control.reset_n);
        must_stop = authorization_pending || active_session || frontdoor_pending;
        invalidate("Actual TB reset invalidated load/result");
        `uvm_info("USB_HUB_IMAGE_ACCESS", "Observed actual reset assertion; readiness/results invalidated", UVM_LOW)
        // Do not guess VIP queue-cancellation behavior: terminate before any post-reset request/host work can resume.
        if (must_stop) `uvm_fatal("USB_HUB_IMAGE_RESET", "Reset interrupted submitted control/frontdoor work or active INIT; stale continuation prohibited")
      end
      forever begin
        @(posedge control.reset_n);
        `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Observed reset release: epoch=%0d; older image results remain invalid", control.reset_epoch), UVM_LOW)
      end
      forever begin
        @(negedge control.clk);
        if (!(control.reset_n === 1'b1) || native_handle == null) continue;
        if (busy && csr_baseline_valid && !check_csrs()) `uvm_fatal("USB_HUB_IMAGE_ACCESS", detail)
      end
    join
  endtask

  // Drain native resources and report failures before the test's report-phase pass/fail decision.
  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (busy) `uvm_error("USB_HUB_IMAGE_ACCESS", "Native load remained pending at end of task phases")
    if (authorization_granted || authorization_pending || frontdoor_pending) begin
      `uvm_error("USB_HUB_IMAGE_ACCESS", "Image/control handoff remained pending at end of task phases")
    end
    if (native_handle != null) begin
      if (usb_hub_image_native_close(native_handle) != 1) begin
        `uvm_error("USB_HUB_IMAGE_ACCESS", {"Native handle cleanup failed: ", usb_hub_image_native_error()})
      end else begin
        `uvm_info("USB_HUB_IMAGE_ACCESS", "Native handles released after task drain; entering final test status checks", UVM_LOW)
      end
      native_handle = null;
    end
    invalidate("Image session closed after task-phase drain");
  endfunction

  // Report service drain status; handle cleanup has already completed before report phase.
  virtual function void final_phase(uvm_phase phase);
    super.final_phase(phase);
    `uvm_info("USB_HUB_IMAGE_ACCESS", $sformatf("Service drained: requests=%0d busy=%b ready=%b", next_identity, busy, ready), UVM_LOW)
  endfunction
endclass
