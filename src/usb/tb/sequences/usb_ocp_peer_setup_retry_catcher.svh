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

class usb_ocp_peer_setup_retry_catcher extends uvm_report_catcher;
  `uvm_object_utils(usb_ocp_peer_setup_retry_catcher)
  usb_ocp_peer_setup_retry_callback control;
  uvm_report_object link_reporter;
  bit badcrc_report_seen, link_timeout_seen;
  localparam string EXPECTED_MESSAGE =
    "Description: Check if the received packet contains any protocol errors. - Received a packet with protocol errors -RANDOM_ERROR_GROUP:PID_CHECK_ERROR during Control Setup Stage.";

  function new(string name = "usb_ocp_peer_setup_retry_catcher");
    super.new(name);
  endfunction

  function void ocp_catch_badcrc();
    usb_ocp_peer_service_callback service;
    string timeout_id, packet_id, message;
    service = control.service;
    if (service == null || service.mode != "hold_badcrc" ||
        !service.badcrc_injected || control.setup_tokens != 2 ||
        get_severity() != UVM_ERROR)
      return;
    timeout_id = $sformatf(
      "register_fail:PROTOCOL TRANSACTOR:IN-LINE:device_response_timeout_check_Dev%0d_EP0",
      control.address);
    packet_id = $sformatf(
      "register_fail:PROTOCOL TRANSACTOR:IN-LINE:packet_error_check_Dev%0d_EP0",
      control.address);
    message = get_message();
    // Waive only the timeouts for the selected CRC-bad DATA0: after any later
    // non-SOF host packet the silence window is closed and timeouts are real.
    if (get_client() == control.expected_reporter && get_id() == timeout_id &&
        service.wire_state == usb_ocp_peer_service_callback::WAIT_SILENCE &&
        !service.silence_closed && !service.badcrc_timeout_seen) begin
      service.badcrc_timeout_seen = 1;
      set_id("OCP_PEER_BADCRC_EXPECTED_TIMEOUT");
    end else if (get_client() == link_reporter && !link_timeout_seen &&
        service.wire_state == usb_ocp_peer_service_callback::WAIT_SILENCE &&
        !service.silence_closed &&
        get_id() == "register_fail:LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check" &&
        uvm_is_match("*Response packet not received within the expiry of End to End Delay*",
                     message)) begin
      link_timeout_seen = 1;
      set_id("OCP_PEER_BADCRC_EXPECTED_LINK_TIMEOUT");
    end else if (!badcrc_report_seen && get_client() == control.expected_reporter &&
        get_id() == packet_id &&
        (uvm_is_match("*-RANDOM_ERROR_GROUP:CRC16_VALUE_ERROR during Control Setup Stage.",message) ||
         uvm_is_match("*-RANDOM_ERROR_GROUP:CRC16_ERROR during Control Setup Stage.",message) ||
         uvm_is_match("*-RANDOM_ERROR_GROUP:CRC_ERROR during Control Setup Stage.",message))) begin
      badcrc_report_seen = 1;
      set_id("OCP_PEER_BADCRC_EXPECTED_CRC");
    end else return;
    set_message($sformatf("Selected DEV1 SETUP attempt=2: %s",message));
    set_severity(UVM_INFO);
    set_action(UVM_DISPLAY);
  endfunction

  virtual function action_e catch();
    string native_id;
    if (control != null && control.configured && !control.checked && control.setup_tokens == 2) begin
      ocp_catch_badcrc();
      return THROW;
    end
    if (control == null || !control.configured || control.checked ||
        !control.expected_error_armed || !control.injection_confirmed ||
        control.expected_errors != 0 || control.rejected_acks != 1 ||
        control.setup_tokens != 1 || control.native_transfer == null ||
        control.injected_packet == null ||
        control.injected_packet.pid_name != svt_usb_packet::ACK ||
        get_client() != control.expected_reporter)
      return THROW;
    native_id = $sformatf(
      "register_fail:PROTOCOL TRANSACTOR:IN-LINE:packet_error_check_Dev%0d_EP0",
      control.address);
    if (get_severity() != UVM_ERROR || get_id() != native_id ||
        get_message() != EXPECTED_MESSAGE)
      return THROW;
    control.expected_errors++;
    control.expected_error_armed = 0;
    set_id("OCP_SETUP_RETRY_EXPECTED_PID");
    set_message("Selected SETUP ACK receive-side PID injection observed exactly once");
    set_severity(UVM_INFO);
    set_action(UVM_DISPLAY);
    return THROW;
  endfunction
endclass
