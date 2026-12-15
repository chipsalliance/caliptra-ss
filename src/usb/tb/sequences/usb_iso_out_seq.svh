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

// Adds one SVT packet exception to the next isochronous OUT DATA packet: a CRC16
// error, or a PID_NAME field replacement (for example DATA1 at full speed).
class usb_iso_out_exception_callback extends svt_usb_protocol_callback;
  `uvm_object_utils(usb_iso_out_exception_callback)

  typedef enum {INJECT_NONE, INJECT_CRC16, INJECT_DATA1} inject_e;
  inject_e inject;
  int unsigned injected;

  function new(string name = "usb_iso_out_exception_callback");
    super.new(name);
  endfunction

  virtual function void pre_usb_20_packet_out_port_put(
      svt_usb_protocol component, int chan_id, svt_usb_packet packet,
      svt_usb_transaction transaction, int packet_ix,
      svt_usb_transfer transfer, int transaction_ix, ref bit drop);
    svt_usb_packet_exception exception;
    if (drop || inject == INJECT_NONE || packet == null || transfer == null) return;
    if (transfer.xfer_type != svt_usb_transfer::ISOCHRONOUS_OUT_TRANSFER || packet.pid_type != svt_usb_packet::DATA) return;
    exception = new();
    exception.xact = new();
    if (inject == INJECT_CRC16) begin
      exception.error_kind = svt_usb_packet_exception::CRC_ERROR;
      exception.crc_error = svt_usb_packet_exception::CRC16_ERROR;
    end else begin
      exception.error_kind = svt_usb_packet_exception::PACKET_FIELD_ERROR;
      exception.field_id = svt_usb_packet_exception::PID_NAME;
      exception.mask_or_value = 32'hB; // DATA1 PID code (USB 2.0 Table 8-1)
    end
    if (packet.exception_list == null) packet.exception_list = new();
    packet.exception_list.add_exception(exception);
    injected++;
    `uvm_info("USB_ISO_OUT", $sformatf("Injected %s on isochronous OUT %s", inject.name(), packet.get_pid_name_val().name()), UVM_LOW)
    inject = INJECT_NONE;
  endfunction
endclass

// One isochronous OUT transfer of one packet. Isochronous transfers have no
// handshake, so the host reports completion without device acknowledgement.
class usb_iso_out_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_iso_out_host_seq)

  usb_endpoint_cfg target_endpoint;
  bit [6:0] device_address;
  int unsigned payload_byte_count;
  logic [7:0] payload_base;
  string transfer_label = "ISO OUT";
  time transfer_timeout = 4ms;
  svt_usb_transfer transfer;

  function new(string name = "usb_iso_out_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_ISO_OUT_HOST";
  endfunction

  virtual task body();
    time remaining;
    bit [3:0] ep_number;

    completed = 1'b0;
    resolve_host_context();
    ep_number = 4'(target_endpoint.ep_number);
    transfer = svt_usb_transfer::type_id::create(transfer_label);
    start_timed_item(transfer, p_sequencer.xfer_sequencer, transfer_label, transfer_timeout, remaining);
    transfer.cfg = usb_cfg;
    transfer.payload.USER_DEFINED_ALGORITHM_wt = 1;
    transfer.payload.TWO_SEED_BASED_ALGORITHM_wt = 0;
    transfer.fix_anchors(device_anchor(device_address), target_endpoint.anchor_index, 0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::ISOCHRONOUS_OUT_TRANSFER;
          device_address == local::device_address;
          endpoint_number == ep_number;
          payload_intended_byte_count == local::payload_byte_count;
          inter_transfer_delay_longint == 0;
          first_isoc_transaction == 0;
          last_isoc_transaction == 1;
          force_extra_isoc == 0;
        }) begin
      `uvm_fatal(report_id(), $sformatf("Unable to randomize %s", transfer_label))
    end
    for (int unsigned index = 0; index < payload_byte_count; index++) begin
      transfer.payload.data[index] = payload_base + index;
    end
    run_owned_transfer(transfer, transfer_label, remaining);
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("%s ended: status=%s results=0x%0h", transfer_label, transfer.status.name(), transfer.results_status), UVM_LOW)
  endtask
endclass

// USB 2.0 8.5.5 isochronous OUT on DEV0 EP1 (Figure 8-41 Dev_Do_IsochO):
// "Isochronous transactions do not support a handshake phase or retry capability."
// "A full-speed device ... should be able to accept either DATA0 or DATA1 PIDs."
// "Full-speed isochronous transactions do not support toggle sequencing. High-speed
// isochronous transactions with a single transaction per microframe do not support
// toggle sequencing." Figure 8-41: a bad CRC16 -> Dev_Record_error, no response.
// Each case sends one short packet and checks the wire, the endpoint word, packet
// memory, INFO.ERR_CODE and the endpoint interrupt.
class usb_iso_out_seq extends usb_out_handshake_seq;
  `uvm_object_utils(usb_iso_out_seq)

  typedef enum {
    ISO_ACCEPT,
    ISO_ACCEPT_REPEAT_DATA0,
    ISO_NOT_ACTIVE,
    ISO_STALL_BIT,
    ISO_DISABLED,
    ISO_BAD_CRC16,
    ISO_FS_DATA1
  } iso_case_e;

  localparam int unsigned ISO_BYTES = 13;
  localparam logic [3:0] ERROR_PACKET_UNEXPECTED = 4'h3;
  localparam logic [3:0] ERROR_DATA_CRC = 4'h5;

  iso_case_e sampled_case;
  usb_iso_out_exception_callback exception_callback;
  bit full_speed;

  covergroup iso_out_cg;
    option.per_instance = 1;
    case_cp: coverpoint sampled_case;
  endgroup

  function new(string name = "usb_iso_out_seq");
    super.new(name);
    iso_out_cg = new();
  endfunction

  function usb_ep_entry_t iso_entry(bit active, bit stall, bit disabled, logic [31:0] buffer);
    iso_entry = endpoint_entry(active, stall, ep1_out.max_packet_size, buffer);
    iso_entry.ep_type = 1'b1;
    iso_entry.disabled = disabled;
  endfunction

  // Send one packet and wait until the recorder has its outcome.
  task send(iso_case_e label_case, logic [7:0] base, usb_iso_out_exception_callback::inject_e inject, output string outcome);
    usb_iso_out_host_seq host;
    realtime deadline;
    recorder.clear();
    exception_callback.inject = inject;
    host = usb_iso_out_host_seq::type_id::create(label_case.name());
    host.target_endpoint = ep1_out;
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.payload_byte_count = ISO_BYTES;
    host.payload_base = base;
    host.transfer_label = label_case.name();
    host.start(p_sequencer.host_sequencer);
    deadline = $realtime + 3ms;
    while (recorder.events.size() == 0 && $realtime < deadline) #1us;
    outcome = recorder.events.size() == 0 ? "" : recorder.events[0];
    if (recorder.events.size() != 1) fail($sformatf("%s: expected exactly one OUT and no retry (8.5.5), wire %p", label_case.name(), recorder.events));
    `uvm_info("USB_ISO_OUT", $sformatf("%s: host status=%s results=0x%0h, wire %p", label_case.name(),
      host.transfer.status.name(), host.transfer.results_status, recorder.events), UVM_LOW)
  endtask

  function void expect_outcome(iso_case_e label_case, string outcome, string expected);
    if (outcome != expected) begin
      fail($sformatf("%s: wire %s, expected %s (USB 2.0 8.5.5: no handshake phase)", label_case.name(), outcome, expected));
    end else begin
      sampled_case = label_case;
      iso_out_cg.sample();
      `uvm_info("USB_ISO_OUT", $sformatf("Covered %s: %s", label_case.name(), outcome), UVM_LOW)
    end
  endfunction

  // Accepted packet: stored, word retired by the short packet, interrupt raised.
  task check_accepted(iso_case_e label_case, logic [31:0] buffer, logic [7:0] base);
    usb_ep_entry_t entry;
    wait_for_endpoint_interrupt(ep1_out, p_sequencer.cfg.link_timeout);
    read_endpoint_entry(ep1_out, entry);
    if (entry.active !== 1'b0) fail($sformatf("%s: word not retired %s", label_case.name(), describe_entry(entry)));
    check_bytes(buffer, ISO_BYTES, base, 1'b0, {label_case.name(), " data"});
  endtask

  // Rejected packet: nothing stored, word unchanged, no interrupt.
  task check_rejected(iso_case_e label_case, usb_ep_entry_t entry, logic [31:0] buffer);
    #2us;
    check_entry(entry, label_case.name());
    check_bytes(buffer, ISO_BYTES, 0, 1'b1, {label_case.name(), " no data stored"});
    check_no_interrupt(label_case.name());
  endtask

  task log_error_code(string label);
    logic [31:0] info;
    ral_read32("INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, info);
    `uvm_info("USB_ISO_OUT", $sformatf("%s: INFO=0x%08h", label, info), UVM_LOW)
  endtask

  virtual task body();
    usb_init_seq init_sequence;
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    string outcome;

    completed = 1'b0;
    failures = 0;
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    usb_initialize_seq::start_dev0(init_sequence, m_sequencer, this);
    if (!init_sequence.completed) `uvm_fatal("USB_ISO_OUT", "Enumeration incomplete")
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    if (ep1_out.transfer_type != USB_TRANSFER_TYPE_ISOCHRONOUS) `uvm_fatal("USB_ISO_OUT", "EP1 OUT must be isochronous (+usb_periodic_type=ISO)")
    full_speed = p_sequencer.cfg.speed == USB_SPEED_FULL;
    buffer_bytes = ep1_out.max_packet_size;
    check_buffer_clear_of_endpoint_list("ISO buffer 1", BUFFER_1, buffer_bytes);
    check_buffer_clear_of_endpoint_list("ISO buffer 2", BUFFER_2, buffer_bytes);
    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null || host_agent.prot == null) begin
      `uvm_fatal("USB_ISO_OUT", "Missing SVT host agent monitors")
    end
    recorder = usb_out_handshake_recorder::type_id::create("iso_recorder");
    recorder.device_address = p_sequencer.cfg.init_device_address(0);
    recorder.endpoint_number = 1;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);
    exception_callback = usb_iso_out_exception_callback::type_id::create("iso_exception");
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(host_agent.prot, exception_callback);
    enable_endpoint_interrupt(ep1_out);
    `uvm_info("USB_ISO_OUT", $sformatf("EP1 ISO OUT max packet %0d at %s", ep1_out.max_packet_size, full_speed ? "FS" : "HS"), UVM_LOW)

    // Accepted twice with DATA0: no handshake and no toggle sequencing.
    fill_endpoint_buffer(BUFFER_1, buffer_bytes, SENTINEL);
    arm_endpoint(ep1_out, buffer_bytes, BUFFER_1, armed);
    clear_status();
    send(ISO_ACCEPT, 8'h11, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_ACCEPT, outcome, "OUT:DATA0:NONE");
    check_accepted(ISO_ACCEPT, BUFFER_1, 8'h11);
    fill_endpoint_buffer(BUFFER_2, buffer_bytes, SENTINEL);
    arm_endpoint(ep1_out, buffer_bytes, BUFFER_2, armed);
    clear_status();
    send(ISO_ACCEPT_REPEAT_DATA0, 8'h22, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_ACCEPT_REPEAT_DATA0, outcome, "OUT:DATA0:NONE");
    check_accepted(ISO_ACCEPT_REPEAT_DATA0, BUFFER_2, 8'h22);

    // No buffer: no NAK.
    fill_endpoint_buffer(BUFFER_1, buffer_bytes, SENTINEL);
    entry = iso_entry(1'b0, 1'b0, 1'b0, BUFFER_1);
    write_endpoint_entry(ep1_out, entry);
    clear_status();
    send(ISO_NOT_ACTIVE, 8'h33, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_NOT_ACTIVE, outcome, "OUT:DATA0:NONE");
    check_rejected(ISO_NOT_ACTIVE, entry, BUFFER_1);
    check_error_code(ERROR_PACKET_UNEXPECTED, "ISO_NOT_ACTIVE");

    // Stall bit set: no STALL handshake on an isochronous transaction.
    entry = iso_entry(1'b0, 1'b1, 1'b0, BUFFER_1);
    write_endpoint_entry(ep1_out, entry);
    clear_status();
    send(ISO_STALL_BIT, 8'h44, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_STALL_BIT, outcome, "OUT:DATA0:NONE");
    check_rejected(ISO_STALL_BIT, entry, BUFFER_1);
    log_error_code("ISO_STALL_BIT");

    // Disabled endpoint: no response.
    entry = iso_entry(1'b0, 1'b0, 1'b1, BUFFER_1);
    write_endpoint_entry(ep1_out, entry);
    clear_status();
    send(ISO_DISABLED, 8'h55, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_DISABLED, outcome, "OUT:DATA0:NONE");
    check_rejected(ISO_DISABLED, entry, BUFFER_1);
    log_error_code("ISO_DISABLED");

    // Corrupted CRC16: no response, error recorded, no retry; the next packet is accepted.
    arm_endpoint(ep1_out, buffer_bytes, BUFFER_1, armed);
    clear_status();
    send(ISO_BAD_CRC16, 8'h66, usb_iso_out_exception_callback::INJECT_CRC16, outcome);
    if (exception_callback.injected != 1) fail("ISO_BAD_CRC16: CRC16 exception was not injected");
    expect_outcome(ISO_BAD_CRC16, outcome, "OUT:DATA0:NONE");
    #2us;
    check_error_code(ERROR_DATA_CRC, "ISO_BAD_CRC16");
    read_endpoint_entry(ep1_out, entry);
    `uvm_info("USB_ISO_OUT", $sformatf("ISO_BAD_CRC16: word after the corrupted packet %s", describe_entry(entry)), UVM_LOW)
    // USB 2.0 does not define what a device does with the buffer after Dev_Record_error; log it.
    if (entry.active !== 1'b1) begin
      `uvm_info("USB_ISO_OUT", "ISO_BAD_CRC16: the corrupted packet retired the buffer; re-arming", UVM_LOW)
      arm_endpoint(ep1_out, buffer_bytes, BUFFER_1, armed);
    end
    clear_status();
    send(ISO_ACCEPT, 8'h77, usb_iso_out_exception_callback::INJECT_NONE, outcome);
    expect_outcome(ISO_ACCEPT, outcome, "OUT:DATA0:NONE");
    check_accepted(ISO_ACCEPT, BUFFER_1, 8'h77);

    // Full speed: DATA1 should be accepted (8.5.5 note).
    if (full_speed) begin
      fill_endpoint_buffer(BUFFER_2, buffer_bytes, SENTINEL);
      arm_endpoint(ep1_out, buffer_bytes, BUFFER_2, armed);
      clear_status();
      send(ISO_FS_DATA1, 8'h88, usb_iso_out_exception_callback::INJECT_DATA1, outcome);
      expect_outcome(ISO_FS_DATA1, outcome, "OUT:DATA1:NONE");
      check_accepted(ISO_FS_DATA1, BUFFER_2, 8'h88);
    end

    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(host_agent.prot, exception_callback);
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    completed = 1'b1;
    `uvm_info("USB_ISO_OUT", $sformatf("Isochronous OUT walk finished with %0d failed checks", failures), UVM_LOW)
  endtask
endclass
