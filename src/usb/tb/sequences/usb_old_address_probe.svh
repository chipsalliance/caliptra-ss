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

// Demotes one exact VIP error ID while a window is active and counts it, so the
// caller can require the VIP's own evidence instead of hiding it.
class usb_old_address_expected_error extends uvm_report_catcher;
  `uvm_object_utils(usb_old_address_expected_error)
  string expected_id;
  bit active;
  int unsigned count;

  function new(string name = "usb_old_address_expected_error");
    super.new(name);
  endfunction

  virtual function action_e catch();
    if (active && get_severity() == UVM_ERROR && get_id() == expected_id) begin
      count++;
      set_severity(UVM_INFO);
      set_message({"Expected for raw-packet probe: ", get_message()});
    end
    return THROW;
  endfunction
endclass

// USB 2.0 9.2.6.3: once the new address is committed, the device must not respond to
// tokens sent to its old address. Sends SETUP + DATA0 to the address with SOFs
// paused and requires DUT UTMI TXValid to stay low. A device that still decodes
// the address must ACK the SETUP (8.5.3). Raw packets need no VIP device record.
class usb_old_address_probe extends uvm_object;
  `uvm_object_utils(usb_old_address_probe)
  // Exceeds the HS/FS handshake response window; observation only.
  localparam time SILENCE_INTERVAL = 20us;
  localparam string NO_RESPONSE_ID = "register_fail:LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check";
  // Longer than one FS frame, so a host transmission (at least the next SOF) is seen.
  localparam time IDLE_WAIT_LIMIT = 2ms;
  // The SVT host reports a device answer to the raw probe as an unroutable packet.
  localparam string UNROUTED_ID = "register_fail:PROTOCOL TRANSACTOR:IN-LINE:rx_packet_routed_check";

  function new(string name = "usb_old_address_probe");
    super.new(name);
  endfunction

  static function usb_old_address_expected_error expect_vip_error(string id);
    usb_old_address_expected_error catcher;
    catcher = usb_old_address_expected_error::type_id::create("expected_vip_error");
    catcher.expected_id = id;
    catcher.active = 1'b1;
    uvm_report_cb::add(null, catcher);
    return catcher;
  endfunction

  // The VIP does not report every expected-timeout instance (seen: 6 of 10 probes in
  // one run), so the probe treats it as optional evidence; packet wait_end proves transmission.
  static function void require_vip_error(usb_old_address_expected_error catcher, string label, bit required = 1'b1);
    catcher.active = 1'b0;
    uvm_report_cb::delete(null, catcher);
    if (required && catcher.count == 0) begin
      `uvm_error("USB_OLD_ADDR", $sformatf("%s: expected VIP evidence %s was not reported", label, catcher.expected_id))
    end
  endfunction

  // An SOF service issued in the time step the host link starts transmitting an SOF
  // leaves native SOF generation stopped even after SOF_ON, so no later transfer is
  // scheduled. With the host link status, issue SOF_OFF right after a transmission.
  task wait_for_host_idle(svt_usb_status status);
    if (status == null) begin
      return;
    end
    // The outer fork isolates disable fork from the caller's own background threads.
    fork
      begin
        fork
          begin
            wait (status.link_usb_20_state === svt_usb_types::TRANSMIT);
            wait (status.link_usb_20_state === svt_usb_types::ENABLED);
          end
          begin
            #(IDLE_WAIT_LIMIT);
            `uvm_fatal("USB_OLD_ADDR", $sformatf("Host link did not finish a transmission within %0t before the probe", IDLE_WAIT_LIMIT))
          end
        join_any
        disable fork;
      end
    join
  endtask

  // usb2_behavior: usb2 functionality that explains a response (see usb_utmi_silence_checker).
  task run(svt_usb_virtual_sequencer seqr, virtual svt_usb_if vif, bit [6:0] address,
           svt_usb_types::speed_enum speed, uvm_sequence_base parent = null, svt_usb_status status = null,
           string usb2_behavior = "");
    usb_old_address_packet_seq packet_sequence;
    usb_utmi_silence_checker silence_observer;
    svt_usb_protocol_service_20_sof_off_sequence sof_off_sequence;
    svt_usb_protocol_service_20_sof_on_sequence sof_on_sequence;
    uvm_action saved_sequencer_warning_action;
    usb_old_address_expected_error no_response;
    usb_old_address_expected_error known_answer;
    if (seqr == null || vif == null) begin
      `uvm_fatal("USB_OLD_ADDR", "Old-address probe requires the host virtual sequencer and the DUT UTMI interface")
    end
    saved_sequencer_warning_action = seqr.prot_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    seqr.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    wait_for_host_idle(status);
    sof_off_sequence = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("probe_sof_off");
    sof_off_sequence.start(seqr.prot_service_sequencer);
    // Let any already-started SOF finish before the probe.
    #1us;
    silence_observer = usb_utmi_silence_checker::type_id::create("silence_observer");
    silence_observer.usb2_behavior = usb2_behavior;
    silence_observer.start_window(vif, $sformatf("Old address %02h SETUP", address));
    no_response = expect_vip_error(NO_RESPONSE_ID);
    // A response explained by usb2 functionality is reported once by the silence checker
    // (usb2_known_behavior); the SVT host's own report of that answer is then expected.
    if (usb2_behavior != "" && !$test$plusargs("usb_strict_usb2_behavior")) known_answer = expect_vip_error(UNROUTED_ID);
    packet_sequence = usb_old_address_packet_seq::type_id::create("old_address_packet");
    packet_sequence.device_address = address;
    packet_sequence.speed = speed;
    packet_sequence.start(seqr.usb_20_pkt_sequencer, parent);
    #(SILENCE_INTERVAL);
    silence_observer.finish_window();
    require_vip_error(no_response, $sformatf("Old-address %02h probe", address), 1'b0);
    if (known_answer != null) require_vip_error(known_answer, $sformatf("Address %02h probe (%s)", address, usb2_behavior), 1'b0);
    sof_on_sequence = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("probe_sof_on");
    sof_on_sequence.start(seqr.prot_service_sequencer);
    seqr.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_sequencer_warning_action);
    `uvm_info("USB_OLD_ADDR", $sformatf("DUT stayed silent for %0t after SETUP to old address %02h (VIP no-response reports=%0d)",
      SILENCE_INTERVAL, address, no_response.count), UVM_LOW)
  endtask

  // Inverse of run(): sends the same raw SETUP + DATA0 to an address and requires
  // the DUT to answer (UTMI TXValid high within the window). The SVT host reports
  // the answer to the raw packet as unroutable; that report is expected.
  task run_expect_answer(svt_usb_virtual_sequencer seqr, virtual svt_usb_if vif, bit [6:0] address,
                         svt_usb_types::speed_enum speed, uvm_sequence_base parent = null, svt_usb_status status = null);
    usb_old_address_packet_seq packet_sequence;
    svt_usb_protocol_service_20_sof_off_sequence sof_off_sequence;
    svt_usb_protocol_service_20_sof_on_sequence sof_on_sequence;
    uvm_action saved_sequencer_warning_action;
    usb_old_address_expected_error answer;
    bit answered;
    if (seqr == null || vif == null) begin
      `uvm_fatal("USB_OLD_ADDR", "Address probe requires the host virtual sequencer and the DUT UTMI interface")
    end
    saved_sequencer_warning_action = seqr.prot_service_sequencer.get_report_action(UVM_WARNING, "Sequencer");
    seqr.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", UVM_NO_ACTION);
    wait_for_host_idle(status);
    sof_off_sequence = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("probe_sof_off");
    sof_off_sequence.start(seqr.prot_service_sequencer);
    #1us;
    answered = 1'b0;
    answer = expect_vip_error(UNROUTED_ID);
    fork
      begin
        fork
          begin
            wait (vif.utmi_dut_mac_if.TXValid === 1'b1);
            answered = 1'b1;
          end
          #(SILENCE_INTERVAL);
        join_any
        disable fork;
      end
      begin
        packet_sequence = usb_old_address_packet_seq::type_id::create("address_packet");
        packet_sequence.device_address = address;
        packet_sequence.speed = speed;
        packet_sequence.start(seqr.usb_20_pkt_sequencer, parent);
      end
    join
    #(SILENCE_INTERVAL);
    require_vip_error(answer, $sformatf("Address %02h probe", address), 1'b0);
    sof_on_sequence = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("probe_sof_on");
    sof_on_sequence.start(seqr.prot_service_sequencer);
    seqr.prot_service_sequencer.set_report_severity_id_action(UVM_WARNING, "Sequencer", saved_sequencer_warning_action);
    if (!answered) begin
      `uvm_error("USB_OLD_ADDR", $sformatf("DUT did not answer the SETUP to address %02h within %0t", address, SILENCE_INTERVAL))
    end else begin
      `uvm_info("USB_OLD_ADDR", $sformatf("DUT answered the SETUP to address %02h (VIP unrouted-answer reports=%0d)", address, answer.count), UVM_LOW)
    end
  endtask
endclass
