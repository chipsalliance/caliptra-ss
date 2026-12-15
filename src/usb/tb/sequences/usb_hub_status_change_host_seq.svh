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
//
// Hub Status Change endpoint (EP1 IN) behavior (USB 2.0 11.12.1, 11.12.3, 11.12.4,
// Figure 11-22). Runs after hub INIT with both devices.
//   - 11.12.1: "If no hub or port status change bits are set, then the hub returns
//     an NAK when the Status Change endpoint is polled."
//   - 11.12.4: "Any time the Status Change endpoint is polled ... and any of the
//     Status Changed bits are non-zero, the Hub and Port Status Change Bitmap is
//     returned." Bit 0 is the hub, bit N is port N; one byte for two ports.
//   - 11.12.3: clearing the change acknowledges it, "so future data transfers to
//     the Status Change endpoint do not report the previous event".
// Steps: drain any earlier armed report; no change -> NAK; C_PORT_RESET on port 1
// -> 02h, still 02h while not cleared; cleared -> NAK; change then clear without
// polling -> NAK; changes on ports 1 and 2 -> 06h; cleared -> NAK.
// The usb2 uArch (Status-Change Detection, chipsalliance/usb2#187) documents
// that a report armed while a change bit was set stays armed until it is read.
// If the host clears the last change bit first, the read returns a one-byte
// 00h bitmap ("the same meaning as a NAK"), and EP1 IN then returns NAK until
// the next change. Where a change was just cleared, the test accepts NAK or
// one 00h report followed by NAK. Any other bitmap is a failure.
class usb_hub_status_change_host_seq extends usb_hub_port_enable_host_seq;
  `uvm_object_utils(usb_hub_status_change_host_seq)

  usb_hub_test_mode_recorder recorder;
  time frame_period;

  function new(string name = "usb_hub_status_change_host_seq");
    super.new(name);
  endfunction

  task abort_ep1(string label);
    svt_usb_protocol_service_abort_current_transfer_sequence abort_sequence;

    abort_sequence = svt_usb_protocol_service_abort_current_transfer_sequence::type_id::create({label, "_abort"});
    abort_sequence.dev_add = topology.device_address;
    abort_sequence.ep_number = 1;
    abort_sequence.dir_seq = svt_usb_types::IN;
    abort_sequence.force_immd_abrt = 1'b0;
    abort_sequence.start(p_sequencer.prot_service_sequencer);
  endtask

  // One interrupt IN poll of EP1. Returns naked = 1 if the first answer was NAK
  // (the transfer is then aborted), else the returned bitmap byte.
  task poll_ep1(string label, output bit naked, output byte unsigned bitmap);
    svt_usb_transfer transfer;
    uvm_sequence_item response;
    int unsigned naks_before;
    int unsigned data_before;
    realtime deadline;

    naked = 1'b0;
    bitmap = 8'h00;
    // usb_app_hw_hub arms EP1 at SOF (Figure 11-23 samples change bits per frame).
    #(2 * frame_period);
    naks_before = recorder.naks(1);
    data_before = recorder.data(1);
    transfer = svt_usb_transfer::type_id::create(label);
    fork
      begin
        start_item(transfer, -1, p_sequencer.xfer_sequencer);
        transfer.cfg = usb_cfg;
        transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
        if (!transfer.randomize() with {
              xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
              device_address == topology.device_address;
              endpoint_number == 1;
              payload_intended_byte_count == 1;
              aligned_transfer_ends_with_zero_length == 0;
              start_uframe_bus_interval == -1;
              end_uframe_bus_interval == -1;
            }) begin
          `uvm_fatal("USB_HUB_SCE", $sformatf("Unable to randomize %s", label))
        end
        finish_item(transfer);
        get_response(response, transfer.get_transaction_id());
      end
      begin
        deadline = $realtime + 8 * frame_period;
        // A wait on a function call is not sensitive to the recorder state.
        while (recorder.naks(1) == naks_before && recorder.data(1) == data_before && $realtime < deadline) begin
          #100ns;
        end
        if (recorder.data(1) == data_before) begin
          if (recorder.naks(1) == naks_before) begin
            `uvm_fatal("USB_HUB_SCE", $sformatf("%s: no answer to EP1 IN within %0t", label, 8 * frame_period))
          end
          naked = 1'b1;
          abort_ep1(label);
        end
      end
    join
    if (!naked) begin
      if (transfer.status !== svt_sequence_item::ACCEPT || transfer.completed_payload_bytes() != 1 || transfer.payload == null) begin
        `uvm_fatal("USB_HUB_SCE", $sformatf("%s: EP1 IN returned status=%s bytes=%0d", label, transfer.status.name(), transfer.completed_payload_bytes()))
      end
      bitmap = transfer.payload.data[0];
    end
    `uvm_info("USB_HUB_SCE", $sformatf("%s: EP1 IN -> %s", label, naked ? "NAK" : $sformatf("bitmap %02h", bitmap)), UVM_LOW)
  endtask

  // No change bit is set: EP1 IN must NAK. allow_cleared_report accepts one
  // documented 00h report first (chipsalliance/usb2#187); the next poll must NAK.
  task expect_nak(string label, string rule, bit allow_cleared_report = 1'b0);
    bit naked;
    byte unsigned bitmap;

    poll_ep1(label, naked, bitmap);
    if (!naked && allow_cleared_report && bitmap === 8'h00) begin
      `uvm_info("USB_HUB_SCE", $sformatf("%s: 00h report armed before the clear (documented, chipsalliance/usb2#187)", label), UVM_LOW)
      poll_ep1({label, "_AFTER_00H"}, naked, bitmap);
    end
    if (!naked) begin
      `uvm_fatal("USB_HUB_SCE", $sformatf("%s: %s requires NAK; observed bitmap %02h", label, rule, bitmap))
    end
  endtask

  task expect_bitmap(byte unsigned expected, string label);
    bit naked;
    byte unsigned bitmap;

    poll_ep1(label, naked, bitmap);
    if (naked || bitmap !== expected) begin
      `uvm_fatal("USB_HUB_SCE", $sformatf("%s: expected bitmap %02h (11.12.4), observed %s", label, expected, naked ? "NAK" : $sformatf("%02h", bitmap)))
    end
  endtask

  // SetPortFeature(PORT_RESET) and wait for Enabled with C_PORT_RESET.
  task reset_port_number(int unsigned port, string label);
    bit [15:0] status;
    bit [15:0] change;
    realtime deadline;

    set_port_feature(port, PORT_RESET, label);
    deadline = $realtime + topology.link_timeout;
    do begin
      #(usb_cfg.tdrst * 1ps);
      read_port(port, {label, "_POLL"}, status, change);
    end while (!(status[4] === 1'b0 && status[1] === 1'b1 && change[4] === 1'b1) && $realtime < deadline);
    if ($realtime >= deadline) begin
      `uvm_fatal("USB_HUB_SCE", $sformatf("%s: port %0d reset did not complete", label, port))
    end
  endtask

  virtual task body();
    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    if (topology.active_devices !== 2'b11) begin
      `uvm_fatal("USB_HUB_SCE", "The status change scenario needs both devices (+usb_active_devices=3)")
    end
    frame_period = topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us;
    recorder = usb_hub_test_mode_recorder::type_id::create("status_change_recorder");
    recorder.device_address = topology.device_address;
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);

    check_port(1, "PORT1_INITIAL", 1, 1, 0, 0);
    check_port(2, "PORT2_INITIAL", 1, 1, 0, 0);
    // INIT cleared its port changes without reading EP1.
    expect_nak("POLL_AFTER_INIT", "11.12.1 no change", 1'b1);
    expect_nak("POLL_NO_CHANGE", "11.12.1 no change");

    reset_port_number(1, "PORT1_RESET");
    expect_bitmap(8'h02, "POLL_PORT1_RESET_CHANGE");
    expect_bitmap(8'h02, "POLL_PORT1_RESET_CHANGE_AGAIN");
    clear_port_feature(1, C_PORT_RESET, "PORT1_CLEAR_C_PORT_RESET");
    check_port(1, "PORT1_AFTER_CLEAR", 1, 1, 0, 0);
    expect_nak("POLL_AFTER_CLEAR", "11.12.1/11.12.3 change acknowledged", 1'b1);

    reset_port_number(1, "PORT1_RESET_UNPOLLED");
    #(2 * frame_period);
    clear_port_feature(1, C_PORT_RESET, "PORT1_CLEAR_UNPOLLED");
    check_port(1, "PORT1_AFTER_UNPOLLED_CLEAR", 1, 1, 0, 0);
    expect_nak("POLL_AFTER_UNPOLLED_CLEAR", "11.12.1/11.12.3 change acknowledged before any poll", 1'b1);

    reset_port_number(1, "PORT1_RESET_BOTH");
    reset_port_number(2, "PORT2_RESET_BOTH");
    expect_bitmap(8'h06, "POLL_PORTS_1_2_CHANGE");
    clear_port_feature(1, C_PORT_RESET, "PORT1_CLEAR_BOTH");
    expect_bitmap(8'h04, "POLL_PORT2_CHANGE_ONLY");
    clear_port_feature(2, C_PORT_RESET, "PORT2_CLEAR_BOTH");
    expect_nak("POLL_ALL_CLEARED", "11.12.1 no change", 1'b1);
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);

    completed = validated_transfer_count > 0;
    `uvm_info("USB_HUB_SCE", $sformatf("Hub status change endpoint checks complete: transfers=%0d", validated_transfer_count), UVM_LOW)
  endtask
endclass
