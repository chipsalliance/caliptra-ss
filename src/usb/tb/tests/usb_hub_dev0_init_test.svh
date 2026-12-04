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

// Exact-DEV0 hub profile retains the shared entry/default/requirements flow.
class usb_hub_dev0_init_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_dev0_init_test)

  // Construct the shared HS/FS exact-DEV0 profile.
  function new(string name = "usb_hub_dev0_init_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Both required and allowed masks become DEV0 only.
  virtual function bit [1:0] scenario_devices();
    return 2'b01;
  endfunction
endclass
