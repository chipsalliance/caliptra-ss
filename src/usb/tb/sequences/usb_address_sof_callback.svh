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

// Observe one documented SOF command's actual execution without changing VIP reports or service data.
class usb_address_sof_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_address_sof_callback)
  int expected_command;
  int unsigned completions;
  uvm_event ended;

  // The host companion owns this short-lived observation scope.
  function new(string name = "usb_address_sof_callback");
    super.new(name);
    ended = new("ended");
    completions = 0;
  endfunction

  // A native ended callback is execution proof; it is not inferred from sequence.start returning.
  virtual function void protocol_service_ended(svt_usb_protocol component, svt_usb_protocol_service protocol_service);
    if (protocol_service == null) `uvm_fatal("USB_ADDRESS_SOF", "Null native service completion")
    if (protocol_service.service_type === svt_usb_protocol_service::SOF &&
        int'(protocol_service.protocol_20_command_type) === expected_command) begin
      if (!(protocol_service.status inside {svt_sequence_item::INITIAL,svt_sequence_item::ACCEPT}) || completions != 0)
        `uvm_fatal("USB_ADDRESS_SOF", "Duplicate or unsuccessful native SOF command completion")
      completions++;
      ended.trigger();
    end
  endfunction
endclass
