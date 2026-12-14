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

// Collision-free enumeration epochs; parking metadata never excludes address7f.
class usb_address_env_cfg extends usb_env_cfg;
  `uvm_object_utils(usb_address_env_cfg)
  int unsigned epoch;
  bit final_reset;
  time scenario_timeout = 1s;
  logic [31:0] setup_offset = 32'h100;
  logic [31:0] ep0_out_offset = 32'h140;
  logic [31:0] ep0_in_offset = 32'h180;
  // Sequence coordination only; the passive observer independently sees reset.
  bit terminal_upstream_reset;
  uvm_event terminal_upstream_done;

  // Initialize the first complete three-entity assignment.
  function new(string name = "usb_address_env_cfg");
    super.new(name);
    terminal_upstream_done = new("terminal_upstream_done");
    select_epoch(0);
  endfunction

  // Return the original four requested bit-pattern addresses.
  function bit [6:0] pattern(int unsigned index);
    case (index % 4)
      0: return 7'h01;
      1: return 7'h2a;
      2: return 7'h55;
      3: return 7'h7f;
      default: begin
        `uvm_fatal("USB_ADDRESS_CFG", "Unexpected address-pattern selector")
        return 0;
      end
    endcase
  endfunction

  // Select a full epoch before stimulus; no DUT state is predicted from intent.
  function void select_epoch(int unsigned index);
    if (index >= 4) `uvm_fatal("USB_ADDRESS_CFG", "The address profile requires exactly four epochs")
    epoch = index;
    device_address = pattern(index);
    `uvm_info("USB_ADDRESS_CFG", $sformatf("Selected epoch=%0d hub=%02h DEV0=%02h DEV1=%02h",
      epoch, device_address, pattern(epoch + 1), pattern(epoch + 2)), UVM_LOW)
  endfunction

  // Preserve the shared per-controller routing API without arithmetic overflow.
  virtual function bit [6:0] init_device_address(int unsigned index);
    if (index > 1) `uvm_fatal("USB_ADDRESS_CFG", "Only DEV0 and DEV1 are configured")
    return pattern(epoch + index + 1);
  endfunction

  // Unused native slots must not share default address or a requested pattern.
  virtual function bit [6:0] init_parked_address(int unsigned index);
    return 7'(125 + index);
  endfunction

  // Independent validated addresses do not use the default base-plus-two limit.
  virtual function string init_address_allocation_error();
    return "";
  endfunction

  // Compare the derived epoch/lifetime policy as well as the common fixture.
  virtual function bit do_compare(uvm_object rhs, uvm_comparer comparer);
    usb_address_env_cfg source;
    if (!$cast(source, rhs)) return 0;
    return super.do_compare(rhs, comparer) && epoch == source.epoch &&
      final_reset == source.final_reset && terminal_upstream_reset == source.terminal_upstream_reset &&
      scenario_timeout == source.scenario_timeout &&
      setup_offset === source.setup_offset && ep0_out_offset === source.ep0_out_offset && ep0_in_offset === source.ep0_in_offset;
  endfunction

  // Retain derived scheduling policy when the environment/VIP clones configuration.
  virtual function void do_copy(uvm_object rhs);
    usb_address_env_cfg source;
    super.do_copy(rhs);
    if (!$cast(source, rhs)) `uvm_fatal("USB_ADDRESS_CFG", "Address configuration copy has the wrong type")
    epoch = source.epoch;
    final_reset = source.final_reset;
    scenario_timeout = source.scenario_timeout;
    setup_offset = source.setup_offset;
    ep0_out_offset = source.ep0_out_offset;
    ep0_in_offset = source.ep0_in_offset;
    terminal_upstream_reset = source.terminal_upstream_reset;
    terminal_upstream_done = source.terminal_upstream_done;
  endfunction
endclass
