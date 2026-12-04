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

// One load's lifetime/count record; reset invalidates the same object held by its consumer.
class usb_hub_image_result extends uvm_object;
  `uvm_object_utils(usb_hub_image_result)

  longint unsigned identity;
  longint unsigned reset_epoch;
  int unsigned written;
  int unsigned matched;
  int unsigned frontdoor_matched;
  usb_hub_image_init_mode_e transport;
  usb_hub_image_verify_mode_e verification;
  bit valid;
  string detail;

  // Construct an invalid record; only a fully checked current-epoch load can validate it.
  function new(string name = "usb_hub_image_result");
    super.new(name);
  endfunction
endclass
