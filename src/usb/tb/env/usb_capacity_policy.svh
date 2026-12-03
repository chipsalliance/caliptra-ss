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

// Private draw policy separates wire bytes, receive capacity and reserved storage without perturbing legacy length-policy RNGs.
class usb_capacity_policy extends uvm_object;
  `uvm_object_utils(usb_capacity_policy)

  // The existing OUT helper leaves a partial final 64-byte allocation unqualified; place the over-capacity oracle beyond that ambiguity.
  localparam int unsigned REDZONE_GRANULE_BYTES = 64;
  int unsigned packet_bytes;
  int unsigned interval_bytes;
  bit over_capacity;
  rand int unsigned armed_bytes;
  rand int unsigned wire_bytes;
  rand logic [7:0] payload_base;
  rand bit full_service;

  constraint capacity_c {
    armed_bytes > packet_bytes;
    armed_bytes < interval_bytes;
    if (over_capacity) {
      armed_bytes % REDZONE_GRANULE_BYTES == 0;
      wire_bytes > armed_bytes;
      wire_bytes <= interval_bytes;
      full_service dist {0 := 1, 1 := 1};
      if (full_service) wire_bytes == interval_bytes;
      else wire_bytes < interval_bytes;
    } else {
      full_service == 0;
      armed_bytes % packet_bytes != 0;
      wire_bytes == armed_bytes;
    }
    solve full_service before armed_bytes;
    solve armed_bytes before wire_bytes;
    solve wire_bytes before payload_base;
  }

  // Construct only for the opt-in capacity families; existing packet/stream/HB policy construction is unchanged.
  function new(string name = "usb_capacity_policy");
    super.new(name);
  endfunction

  // Bind a legal high-bandwidth ISO service; clean lengths remain byte-granular.
  function void configure(int unsigned mps, int unsigned transactions, bit oversized);
    if (!(mps === 1024) || !(transactions inside {2,3})) begin
      `uvm_fatal("USB_CAPACITY_POLICY", "Capacity randomization requires HS ISO M1024 and two or three transactions")
      return;
    end
    packet_bytes = mps;
    interval_bytes = mps * transactions;
    over_capacity = oversized;
    `uvm_info("USB_CAPACITY_POLICY",
      $sformatf("Capacity draws configured: M=%0d A=%0d over_capacity=%0b C in (%0d,%0d), capacity_granule=%0d wire<=A; no fixed remainder",
        packet_bytes, interval_bytes, over_capacity, packet_bytes, interval_bytes, over_capacity ? REDZONE_GRANULE_BYTES : 1), UVM_LOW)
    if (over_capacity)
      `uvm_info("USB_CAPACITY_POLICY", "Oversized wire-family weights: full aggregate 1, interior (C,A) 1; uniform capacity then conditional wire", UVM_LOW)
  endfunction
endclass
