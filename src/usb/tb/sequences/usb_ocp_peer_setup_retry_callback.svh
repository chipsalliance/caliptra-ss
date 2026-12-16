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

class usb_ocp_peer_setup_retry_callback extends svt_usb_protocol_20_host_rx_pid_check_error;
  `uvm_object_utils(usb_ocp_peer_setup_retry_callback)
  localparam time SETUP_RETRY_GAP = 32us;
  // Bounded deferral covering the modeled firmware's pre-arm SRAM writes.
  localparam time WRITE_PREARM_OUT_DELAY = 5us;
  // USB 2.0 8.3.1/Table 8-1: ACK PID 0010 has complement 1101.
  localparam bit [3:0] ACK_PID_CHECK = 4'b1101;
  bit configured;
  bit checked;
  bit pending_setup;
  bit immediate_retry;
  usb_ocp_peer_service_callback service;
  logic [6:0] address;
  int unsigned setup_tokens;
  int unsigned rejected_acks;
  svt_usb_transfer native_transfer;
  svt_usb_transfer replace_transfer;
  uvm_report_object expected_reporter;
  svt_usb_packet injected_packet;
  bit expected_error_armed;
  bit injection_confirmed;
  int selected_transaction_ix = -1;
  int unsigned expected_errors;
  string extra_pid_mode;
  int unsigned extra_pid_injections;
  svt_usb_packet_exception_list clean_exceptions, badcrc_exceptions;

  function new(string name = "usb_ocp_peer_setup_retry_callback");
    super.new(name);
  endfunction

  function bit ocp_is_replace_mode();
    return service != null && service.request_mode == "replace";
  endfunction

  function int unsigned ocp_get_expected_setup_tokens();
    if (service != null) return service.ocp_get_final_attempt();
    return extra_pid_mode == "repeat" ? 3 : 2;
  endfunction

  function void ocp_check_setup_context(svt_usb_transfer transfer, int unsigned attempt);
    bit context_ok;
    if (transfer == null)
      `uvm_fatal("OCP_SETUP_RETRY",$sformatf(
        "Peer SETUP attempt=%0d has no native control transfer context",attempt))
    context_ok = (transfer.xfer_type == svt_usb_transfer::CONTROL_TRANSFER &&
                  transfer.device_address === address && transfer.endpoint_number == 0);
    if (service != null && service.request_mode == "write") begin
      context_ok &=
        (transfer.setup_data_bmrequesttype_dir == svt_usb_types::HOST_TO_DEVICE &&
         transfer.setup_data_bmrequesttype_type == svt_usb_types::VENDOR &&
         transfer.setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_DEVICE &&
         transfer.setup_data_brequest == usb_ocp_peer_service_callback::VENDOR_WRITE_BREQUEST &&
         transfer.setup_data_w_value == 0 && transfer.setup_data_w_index == 0 &&
         transfer.setup_data_w_length == 8);
    end else if (ocp_is_replace_mode() && attempt >= 2) begin
      context_ok &=
        (transfer.setup_data_bmrequesttype_dir == svt_usb_types::DEVICE_TO_HOST &&
         transfer.setup_data_bmrequesttype_type == svt_usb_types::STANDARD &&
         transfer.setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_DEVICE &&
         transfer.setup_data_brequest == svt_usb_types::GET_DESCRIPTOR &&
         transfer.setup_data_w_value == 16'h0100 && transfer.setup_data_w_index == 0 &&
         transfer.setup_data_w_length == 18);
    end else begin
      context_ok &=
        (transfer.setup_data_bmrequesttype_dir == svt_usb_types::DEVICE_TO_HOST &&
         transfer.setup_data_bmrequesttype_type == svt_usb_types::STANDARD &&
         transfer.setup_data_bmrequesttype_recipient == svt_usb_types::BMREQ_DEVICE &&
         transfer.setup_data_brequest == svt_usb_types::GET_CONFIGURATION &&
         transfer.setup_data_w_value == 0 && transfer.setup_data_w_index == 0 &&
         transfer.setup_data_w_length == 1);
    end
    if (!context_ok)
      `uvm_fatal("OCP_SETUP_RETRY",$sformatf(
        "Peer SETUP attempt=%0d lacks the selected native control context (request=%s)",
        attempt,service != null ? service.request_mode : "read"))
  endfunction

  function void ocp_configure_badcrc_data(svt_usb_packet packet);
    svt_usb_packet_exception fault;
    logic [63:0] original;
    if (setup_tokens == 3) begin
      // Remove only our CRC exception list if the native retry reuses it.
      if (packet.exception_list == badcrc_exceptions)
        packet.exception_list = clean_exceptions;
      return;
    end
    if (service.badcrc_injected || packet.get_payload_byte_count() != 8 ||
        !packet.is_pkt_error_free(0,0) || packet.payload == null ||
        packet.payload_offset < 0 || packet.payload_offset + 8 > packet.payload.data.size())
      `uvm_fatal("OCP_PEER_BADCRC", "Duplicate injection or invalid original SETUP DATA0")
    original = service.ocp_get_expected_setup_bytes(2);
    for (int i = 0; i < 8; i++)
      if (packet.payload.get_byte_val(packet.payload_offset+i) !== original[8*i+:8])
        `uvm_fatal("OCP_PEER_BADCRC",$sformatf(
          "Selected native attempt=2 payload did not match expected %s",
          service.ocp_get_setup_label(2)))
    clean_exceptions = packet.exception_list;
    badcrc_exceptions = svt_usb_packet_exception_list::type_id::create("badcrc_exceptions");
    packet.exception_list = badcrc_exceptions;
    fault = svt_usb_packet_exception::type_id::create("badcrc_fault");
    fault.xact = packet;
    fault.error_group = svt_usb_packet_exception::RANDOM_ERROR_GROUP;
    fault.error_kind = svt_usb_packet_exception::CRC_ERROR;
    fault.crc_error = svt_usb_packet_exception::CRC16_VALUE_ERROR;
    fault.mask_or_value = 32'(usb_ocp_peer_service_callback::BADCRC_VALUE);
    // The list is private to attempt 2; do not depend on VIP trace indexing.
    fault.retry_number = `SVT_USB_EXCEPTION_ALL_RETRIES;
    packet.exception_list.add_exception(fault);
    service.badcrc_injected = 1;
    `uvm_info("OCP_PEER_BADCRC",$sformatf(
      "native=%0d request=%s attempt=2 attached CRC16 exception to unmodified %s payload",
      service.ocp_get_attempt_native_id(2),service.request_mode,
      service.ocp_get_setup_label(2)),UVM_NONE)
  endfunction

  function void ocp_configure_retry(logic [6:0] target_address);
    if (configured || $isunknown(target_address) || target_address == 0)
      `uvm_fatal("OCP_SETUP_RETRY", "Retry requires one configured peer control")
    address = target_address;
    immediate_retry = $test$plusargs("usb_ocp_peer_setup_retry=immediate");
    if (service != null) service.ocp_configure_selection(address);
    configured = 1;
    `uvm_info("OCP_SETUP_RETRY",$sformatf(
      "Configured peer SETUP replay address=%0d immediate_retry=%0b",
      address,immediate_retry),UVM_NONE)
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    svt_usb_transfer expected_data_transfer;
    if (!configured || checked) return;
    if (packet == null) `uvm_fatal("OCP_SETUP_RETRY", "Null host transmit packet")
    if (service != null && service.mode == "hold_badcrc" && pending_setup &&
        setup_tokens >= 2 && packet.pid_name === svt_usb_packet::DATA0) begin
      expected_data_transfer = ocp_is_replace_mode() ? replace_transfer : native_transfer;
      if (drop || transfer != expected_data_transfer || transaction == null ||
          transaction_ix != selected_transaction_ix ||
          transaction.get_xact_type_val() !== svt_usb_types::SETUP_TRANSACTION)
        `uvm_fatal("OCP_PEER_BADCRC", "Selected DATA0 lacks its native SETUP context")
      ocp_configure_badcrc_data(packet);
    end
    if (packet.pid_name inside {svt_usb_packet::SETUP,svt_usb_packet::IN,
                               svt_usb_packet::OUT,svt_usb_packet::PING}) begin
      expected_error_armed = 0;
      pending_setup = packet.pid_name == svt_usb_packet::SETUP &&
        packet.device_address === address && packet.ept_num === 0;
      // Hold the first vendor-write data-stage OUT until firmware has pre-armed
      // EP0 OUT; a host may defer its next transaction (USB 2.0 8.5.1). An
      // unarmed NAK would switch the host to PING (8.5.1.1) before arming.
      if (service != null && service.request_mode == "write" &&
          packet.pid_name === svt_usb_packet::OUT && packet.device_address === address &&
          packet.ept_num === 0 && service.write_out_armed_ps == 0) begin
        packet.inter_pkt_usb_20_diff_source_delay = usb_vip_cfg_builder::vip_ps(WRITE_PREARM_OUT_DELAY);
        `uvm_info("OCP_PEER_WRITE",$sformatf(
          "native=%0d deferred first data-stage OUT by %0t until EP0 OUT pre-arm",
          service.native_id,WRITE_PREARM_OUT_DELAY),UVM_NONE)
      end
      if (pending_setup) begin
        if (transaction == null)
          `uvm_fatal("OCP_SETUP_RETRY", "Peer SETUP lacks native transaction context")
        expected_reporter = component;
        ocp_check_setup_context(transfer,setup_tokens+1);
        if (ocp_is_replace_mode()) begin
          if (setup_tokens == 0) native_transfer = transfer;
          else if (setup_tokens == 1) begin
            if (transfer == native_transfer)
              `uvm_fatal("OCP_PEER_REPLACE", "Replacement SETUP B reused SETUP A transfer identity")
            replace_transfer = transfer;
          end else if (transfer != replace_transfer) begin
            `uvm_fatal("OCP_PEER_REPLACE", "Replacement SETUP B retry changed native transfer identity")
          end
        end else begin
          if (native_transfer == null) native_transfer = transfer;
          else if (native_transfer != transfer)
            `uvm_fatal("OCP_SETUP_RETRY", "Peer SETUP retry changed native transfer identity")
        end
        setup_tokens++;
        selected_transaction_ix = transaction_ix;
        if (setup_tokens > ocp_get_expected_setup_tokens())
          `uvm_fatal("OCP_SETUP_RETRY", "Unexpected additional peer SETUP retry")
        if (service != null) begin
          if (drop || transaction.get_xact_type_val() !== svt_usb_types::SETUP_TRANSACTION)
            `uvm_fatal("OCP_PEER_WIRE", "Paired SETUP is dropped or lacks native SETUP context")
          service.ocp_configure_attempt(transfer.get_inst_id(),transaction_ix,setup_tokens);
          if (setup_tokens == 2 && !ocp_is_replace_mode()) begin
            if (!service.anchor_sof_seen)
              packet.inter_pkt_usb_20_diff_source_delay = service.ocp_get_retry_delay_ps();
            else begin
              real sof_gap_ps;
              sof_gap_ps = service.ocp_get_sof_retry_delay_ps();
              if (sof_gap_ps > 0) packet.inter_pkt_usb_20_same_source_delay = sof_gap_ps;
            end
          end
        end else if (setup_tokens >= 2 && !immediate_retry) begin
          // Directed host backoff lets software service the original SETUP.
          // This tests correlation, not the minimum retry-latency boundary.
          // The longint helper is valid only during randomization.
          packet.inter_pkt_usb_20_diff_source_delay =
            usb_vip_cfg_builder::vip_ps(SETUP_RETRY_GAP);
        end
      end
    end
  endfunction

  virtual function void post_usb_20_packet_in_port_get(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet, ref bit drop);
    bit [3:0] original_pid_check;
    if (!configured || checked || !pending_setup) return;
    if (packet == null) `uvm_fatal("OCP_SETUP_RETRY", "Null host receive packet")
    if (packet.pid_name != svt_usb_packet::ACK) return;
    pending_setup = 0;
    if (ocp_is_replace_mode()) return;
    if (rejected_acks != 0) return;
    if (drop) `uvm_fatal("OCP_SETUP_RETRY", "Peer SETUP ACK was already dropped")
    if (service != null) service.ocp_check_first_ack_before_injection();
    // USB 2.0 8.3.1/8.6.4: an invalid ACK PID requires retransmission.
    // Use the VIP receive exception without discarding its completion channel.
    // The independent wire monitor retains the DUT's actual valid ACK.
    original_pid_check = packet.get_pid_check_val();
    if (original_pid_check !== ACK_PID_CHECK ||
        packet.get_pid_name_val() != svt_usb_packet::ACK)
      `uvm_fatal("OCP_SETUP_RETRY", "Selected wire ACK already contains a PID error")
    expected_reporter = component;
    injected_packet = packet;
    expected_error_armed = 1;
    super.post_usb_20_packet_in_port_get(component,chan_id,packet,drop);
    if (drop || packet.get_pid_check_val() === original_pid_check)
      `uvm_fatal("OCP_SETUP_RETRY", "VIP did not inject the selected ACK PID error")
    rejected_acks++;
    injection_confirmed = 1;
    `uvm_info("OCP_SETUP_RETRY",$sformatf(
      "Invalidated one received peer SETUP ACK PID address=%0d; canonical wire observation unchanged",
      address),UVM_NONE)
  endfunction

  virtual function void transaction_ended(svt_usb_protocol component,
      svt_usb_transfer transfer, int transaction_ix);
    if (transfer == native_transfer && transaction_ix == selected_transaction_ix)
      expected_error_armed = 0;
  endfunction

  virtual function void transfer_ended(svt_usb_protocol component,
      svt_usb_transfer transfer);
    if (transfer == native_transfer) expected_error_armed = 0;
  endfunction

  function void ocp_check_retry();
    int unsigned want_ack_errors;
    if (service != null) service.ocp_check_paired_service();
    want_ack_errors = ocp_is_replace_mode() ? 0 : 1;
    if (!configured || checked || native_transfer == null ||
        (ocp_is_replace_mode() && replace_transfer == null) ||
        setup_tokens != ocp_get_expected_setup_tokens() ||
        rejected_acks != want_ack_errors || expected_errors != want_ack_errors)
      `uvm_fatal("OCP_SETUP_RETRY",$sformatf(
        "Peer SETUP replay incomplete configured=%0b checked=%0b tokens=%0d rejected_acks=%0d expected_errors=%0d",
        configured,checked,setup_tokens,rejected_acks,expected_errors))
    expected_error_armed = 0;
    checked = 1;
    `uvm_info("OCP_SETUP_RETRY",$sformatf(
      "Peer control completed after SETUP replay address=%0d native_instance=%0d tokens=%0d rejected_acks=%0d",
      address,ocp_is_replace_mode() ? replace_transfer.get_inst_id() : native_transfer.get_inst_id(),
      setup_tokens,rejected_acks),UVM_NONE)
  endfunction
endclass
