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

// Extend the existing native packet callback to retain actual TX-start timestamps.
class usb_address_packet_callback extends usb_ocp_base_packet_callback;
  `uvm_object_utils(usb_address_packet_callback)
  usb_address_observer address_observer;

  // Preserve the inherited ended-packet reconstruction and publication.
  function new(string name = "usb_address_packet_callback");
    super.new(name);
  endfunction

  // Address fields need not be decoded at start; correlate the native object at end.
  virtual function void usb_20_tx_packet_started(svt_usb_link_monitor link_mon, svt_usb_packet pkt);
    if (address_observer == null) `uvm_fatal("USB_ADDRESS_MON", "Missing TX-start observer")
    address_observer.record_tx_start(pkt);
  endfunction
endclass
