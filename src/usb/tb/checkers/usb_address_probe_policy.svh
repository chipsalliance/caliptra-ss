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

// Scope expected native timeout reporting to one deliberately unowned EP0 address.
class usb_address_probe_policy extends uvm_report_catcher;
  `uvm_object_utils(usb_address_probe_policy)
  bit active;
  bit [6:0] address;
  int unsigned slot;
  int unsigned timeout_reports;
  int unsigned sent_setup_tokens;
  int unsigned received_packets;
  bit recovery_valid;
  string host_path;
  uvm_event observed_done;

  // Construct a factory-replaceable report policy; passive checking proves silence.
  function new(string name = "usb_address_probe_policy");
    super.new(name);
    observed_done = new("observed_done");
  endfunction

  // Preserve every unrelated VIP check and severity, including unexpected responses.
  virtual function action_e catch();
    string native_id;
    native_id = $sformatf("register_fail:PROTOCOL TRANSACTOR:IN-LINE:device_response_timeout_check_Dev%0d_EP0", address);
    if (active && sent_setup_tokens != 0 && get_client() != null &&
        (get_client().get_full_name() == host_path || uvm_is_match({host_path, ".*"}, get_client().get_full_name())) &&
        get_severity() == UVM_ERROR && get_id() == native_id) begin
      timeout_reports++;
      set_id("USB_ADDRESS_EXPECTED_SILENCE");
      set_message({"Expected timeout at deliberately unowned old address; passive checker verifies no DUT response: ", get_message()});
      set_severity(UVM_INFO);
      set_action(UVM_DISPLAY);
    end
    return THROW;
  endfunction
endclass
