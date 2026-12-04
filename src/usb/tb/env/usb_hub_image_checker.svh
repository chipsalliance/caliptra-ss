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

// Reusable complete-word comparator for native storage and independent architectural readback.
// Image comparisons supplement the always-on native bus/protocol checks.
class usb_hub_image_checker extends uvm_object;
  `uvm_object_utils(usb_hub_image_checker)

  protected logic [31:0] expected[];
  protected bit enabled[];
  protected bit seen[];
  protected string source;
  protected int unsigned required_count;
  int unsigned matched_count;
  int unsigned mismatches;

  // Keep data checking factory-replaceable independently of the stimulus and access backend.
  function new(string name = "usb_hub_image_checker");
    super.new(name);
  endfunction

  // Snapshot expectations before any load; reject unknown data and mismatched dimensions.
  function void configure(string label, const ref logic [31:0] words[], const ref bit programmable[]);
    if (words.size() == 0 || words.size() != programmable.size()) `uvm_fatal("USB_HUB_IMAGE_CHECK", "Invalid checker geometry")
    expected = new[words.size()](words);
    enabled = new[programmable.size()](programmable);
    seen = new[words.size()];
    source = label;
    required_count = 0;
    matched_count = 0;
    mismatches = 0;
    foreach (expected[index]) begin
      if (enabled[index]) begin
        if ($isunknown(expected[index])) `uvm_fatal("USB_HUB_IMAGE_CHECK", "Unknown expected image data")
        required_count++;
      end
    end
    `uvm_info("USB_HUB_IMAGE_CHECK", $sformatf("Checker initialized: source=%s required=%0d", source, required_count), UVM_LOW)
  endfunction

  // Compare one actual observation; no input-buffer echo or duplicate word earns credit.
  function bit observe(int unsigned index, logic [31:0] actual);
    if (index >= expected.size() || !enabled[index] || seen[index]) begin
      mismatches++;
      `uvm_error("USB_HUB_IMAGE_CHECK", $sformatf("Unexpected/duplicate observation: source=%s word=%0d", source, index))
      return 0;
    end
    seen[index] = 1;
    if (!(actual === expected[index])) begin
      mismatches++;
      `uvm_error("USB_HUB_IMAGE_CHECK", $sformatf("Mismatch: source=%s word=%0d expected=%08h actual=%08h",
        source, index, expected[index], actual))
      return 0;
    end
    matched_count++;
    if (matched_count == 1 || matched_count % 64 == 0) begin
      `uvm_info("USB_HUB_IMAGE_CHECK", $sformatf("Comparison checkpoint: source=%s matched=%0d pending=%0d",
        source, matched_count, required_count - matched_count), UVM_LOW)
    end
    return 1;
  endfunction

  // Require all expected observations and report drain totals, not just the successful subset.
  function bit finish();
    int unsigned pending;
    pending = 0;
    foreach (enabled[index]) if (enabled[index] && !seen[index]) pending++;
    `uvm_info("USB_HUB_IMAGE_CHECK", $sformatf("Comparison totals: source=%s matched=%0d mismatches=%0d pending=%0d",
      source, matched_count, mismatches, pending), UVM_LOW)
    return required_count != 0 && matched_count == required_count && mismatches == 0 && pending == 0;
  endfunction
endclass
