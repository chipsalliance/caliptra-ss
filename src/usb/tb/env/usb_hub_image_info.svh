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

// Immutable serializer metadata for the independent USB consumer check; not another image builder.
class usb_hub_image_info extends uvm_object;
  `uvm_object_utils(usb_hub_image_info)

  protected bit initialized;
  protected logic [15:0] vendor_id;
  protected logic [15:0] product_id;
  protected logic [7:0] protocol;
  protected string format_id;

  // Create an empty metadata snapshot; initialize it once from the validated serializer.
  function new(string name = "usb_hub_image_info");
    super.new(name);
  endfunction

  // Freeze expected fixture identity independently of DUT reset values.
  function void initialize(logic [15:0] vendor, logic [15:0] product, logic [7:0] device_protocol, string abi);
    if (initialized || $isunknown({vendor, product, device_protocol})) begin
      `uvm_fatal("USB_HUB_FIXTURE", "Invalid/repeated immutable fixture metadata initialization")
      return;
    end
    vendor_id = vendor;
    product_id = product;
    protocol = device_protocol;
    format_id = abi;
    initialized = 1;
    `uvm_info("USB_HUB_FIXTURE", $sformatf("Fixture snapshot: ABI=%s VID=%04h PID=%04h protocol=%0d",
      format_id, vendor_id, product_id, protocol), UVM_LOW)
  endfunction

  // Check actual returned USB bytes in addition to the host's independent USB structural checks.
  virtual function bit check_device_descriptor(byte unsigned data[$]);
    if (!initialized || data.size() != 18) begin
      `uvm_error("USB_HUB_FIXTURE", "Missing fixture metadata or incomplete consumed device descriptor")
      return 0;
    end
    if (!({data[9], data[8]} === vendor_id) || !({data[11], data[10]} === product_id) || !(data[6] === protocol)) begin
      `uvm_error("USB_HUB_FIXTURE", $sformatf("Consumed fixture mismatch: expected VID=%04h PID=%04h protocol=%0d actual VID=%04h PID=%04h protocol=%0d",
        vendor_id, product_id, protocol, {data[9], data[8]}, {data[11], data[10]}, data[6]))
      return 0;
    end
    `uvm_info("USB_HUB_FIXTURE", $sformatf("Actual USB fixture consumed: VID=%04h PID=%04h protocol=%0d ABI=%s",
      vendor_id, product_id, protocol, format_id), UVM_LOW)
    return 1;
  endfunction

  // A fresh factory clone can copy metadata; an existing frozen snapshot cannot be rewritten.
  virtual function void do_copy(uvm_object rhs);
    usb_hub_image_info source;
    super.do_copy(rhs);
    if (initialized || !$cast(source, rhs)) begin
      `uvm_fatal("USB_HUB_FIXTURE", "Cannot overwrite or copy invalid immutable fixture metadata")
      return;
    end
    if (source == null || !source.initialized) begin
      `uvm_fatal("USB_HUB_FIXTURE", "Cannot copy uninitialized fixture metadata")
      return;
    end
    initialize(source.vendor_id, source.product_id, source.protocol, source.format_id);
  endfunction

  // Compare immutable identities without DUT-derived expectations.
  virtual function bit do_compare(uvm_object rhs, uvm_comparer comparer);
    usb_hub_image_info other;
    if (!$cast(other, rhs)) return 0;
    if (other == null) return 0;
    return super.do_compare(rhs, comparer) && initialized == other.initialized && vendor_id === other.vendor_id &&
           product_id === other.product_id && protocol === other.protocol && format_id == other.format_id;
  endfunction
endclass
