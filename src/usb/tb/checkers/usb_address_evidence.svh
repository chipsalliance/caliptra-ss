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

// Owned, checked observations for coverage and other passive analysis consumers.
class usb_address_evidence extends uvm_sequence_item;
  `uvm_object_utils(usb_address_evidence)
  typedef enum {ASSIGNED, IDENTITY, STATE, SILENCE, RESET, DEFAULT_IDENTITY, STORAGE, EPOCH} kind_e;
  kind_e kind;
  int unsigned slot;
  logic [6:0] address;
  logic [20:0] addresses;
  int unsigned entry;
  bit final_epoch;
  bit before_new_setup;

  // Factory-create evidence rather than retain mutable native objects.
  function new(string name = "usb_address_evidence");
    super.new(name);
  endfunction
endclass
