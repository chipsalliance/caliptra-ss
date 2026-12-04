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

// Start/stop only native SOFs at joined bulk boundaries; do not reset/re-enumerate or replace the native lifecycle.
class usb_address_sof_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_address_sof_seq)
  bit turn_on;
  time service_timeout = USB_DEFAULT_LINK_TIMEOUT;
  protected usb_address_sof_callback callback;
  protected bit callback_active;

  // Construct the reusable native service companion through the factory.
  function new(string name = "usb_address_sof_seq");
    super.new(name);
  endfunction

  // Restore callback ownership on both normal completion and explicit sequence cancellation.
  protected function void remove_observer();
    if (callback_active) begin
      uvm_callbacks#(svt_usb_protocol,svt_usb_protocol_callback)::delete(host_agent.prot, callback);
      callback_active = 0;
    end
  endfunction

  // Never leave an observer attached if an outer bounded operation cancels this companion.
  virtual function void do_kill();
    remove_observer();
    super.do_kill();
  endfunction

  // Native completion and the caller's reconfiguration deadline bound every transition; no report suppression is installed.
  task body();
    svt_usb_protocol_service_base_sequence service_sequence;
    bit joined;
    realtime deadline;

    completed = 0;
    joined = 0;
    resolve_host_context(1'b1);
    if (!(shared_status.link_usb_20_state === svt_usb_types::ENABLED) || service_timeout === 0)
      `uvm_fatal("USB_ADDRESS_SOF", "Address epochs require an enabled native link and finite SOF service bound")
    if (turn_on) service_sequence = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("native_sof_on");
    else service_sequence = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("native_sof_off");
    callback = usb_address_sof_callback::type_id::create("sof_callback");
    callback.expected_command = turn_on ? int'(svt_usb_protocol_service::USB_20_SOF_ON) : int'(svt_usb_protocol_service::USB_20_SOF_OFF);
    uvm_callbacks#(svt_usb_protocol,svt_usb_protocol_callback)::add(host_agent.prot, callback);
    callback_active = 1;
    deadline = $realtime + service_timeout;
    `uvm_info("USB_ADDRESS_SOF", $sformatf("Submitting native SOF_%s; awaiting actual execution", turn_on ? "ON" : "OFF"), UVM_LOW)
    fork
      begin
        fork
          begin
            service_sequence.start(p_sequencer.prot_service_sequencer);
            callback.ended.wait_on();
            joined = callback.completions === 1 && usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin
            #(service_timeout);
            service_sequence.kill();
          end
        join_any
        disable fork;
      end
    join
    remove_observer();
    if (!joined) `uvm_fatal("USB_ADDRESS_SOF", "Native SOF command did not execute before its deadline")
    completed = 1;
    `uvm_info("USB_ADDRESS_SOF", $sformatf("Native SOF_%s execution and companion join completed",
      turn_on ? "ON" : "OFF"), UVM_LOW)
  endtask
endclass
