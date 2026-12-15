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

// USB 2.0 11.12.1/11.12.2/11.12.4 hub Status Change endpoint (EP1 IN):
// - No change bit set: the poll is NAKed (11.12.1). The probe ends with the SVT
//   abort_current_transfer service after the first NAK.
// - Change bits set: one byte, bit 0 hub, bit N port N, bits 3-7 zero (11.12.4).
// - The bitmap repeats on every poll until software clears the change (11.12.2).
// C_PORT_RESET (SVT SetPortFeature(PORT_RESET)) creates the port changes.
// The usb2 uArch (Status-Change Detection, chipsalliance/usb2#187) documents that
// a report armed while a change bit was set stays armed until it is read; if the
// last change was cleared first, the read returns 00h and EP1 IN then NAKs. After
// a clear, a poll accepts NAK or one 00h report followed by NAK.
// Base class of usb_hub_data_toggle_host_seq; usb_hub_status_feature_test (status_change)
// is the Status Change endpoint test.
class usb_hub_status_change_poll_host_seq extends usb_hub_port_reset_host_seq;
  `uvm_object_utils(usb_hub_status_change_poll_host_seq)

  function new(string name = "usb_hub_status_change_poll_host_seq");
    super.new(name);
  endfunction

  function time frame_period();
    return topology.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us;
  endfunction

  // One EP1 IN interrupt transfer for one byte, scheduled for the next (micro)frame.
  task start_poll(svt_usb_transfer transfer, string label, output time remaining);
    int microframe;
    start_timed_item(transfer, p_sequencer.xfer_sequencer, label, 8 * frame_period() + topology.control_transfer_timeout, remaining);
    microframe = (shared_status.local_host_status.micro_frame_count + (topology.speed == USB_SPEED_FULL ? 1 : 2)) & 'h3fff;
    transfer.cfg = usb_cfg;
    transfer.reasonable_start_uframe_bus_interval.constraint_mode(0);
    if (!transfer.randomize() with {
          xfer_type == svt_usb_transfer::INTERRUPT_IN_TRANSFER;
          device_address == topology.device_address;
          endpoint_number == 1;
          payload_intended_byte_count == 1;
          aligned_transfer_ends_with_zero_length == 0;
          start_uframe_bus_interval == microframe;
          end_uframe_bus_interval == -1;
          schedule_priority == 99;
        }) begin
      `uvm_fatal("USB_HUB_STATUS_CHANGE", $sformatf("Unable to randomize %s", label))
    end
  endtask

  // Poll once with a change pending; compare the whole byte.
  task expect_bitmap(byte unsigned expected, string label);
    svt_usb_transfer transfer;
    time remaining;
    byte unsigned bitmap;

    // usb_app_hw_hub loads the bitmap into EP1 IN at SOF (Figure 11-23).
    #(2 * frame_period());
    transfer = svt_usb_transfer::type_id::create(label);
    start_poll(transfer, label, remaining);
    run_owned_transfer(transfer, label, remaining);
    checks++;
    if (!(transfer.status === svt_sequence_item::ACCEPT) || transfer.completed_payload_bytes() !== 1 || transfer.payload == null) begin
      failures++;
      `uvm_error("USB_HUB_STATUS_CHANGE", $sformatf("%s: no one-byte bitmap: status=%s results=%h bytes=%0d",
        label, transfer.status.name(), transfer.results_status, transfer.completed_payload_bytes()))
      return;
    end
    bitmap = transfer.payload.data[0];
    if (bitmap !== expected) begin
      failures++;
      `uvm_error("USB_HUB_STATUS_CHANGE", $sformatf("%s: bitmap=%02h expected %02h", label, bitmap, expected))
    end else begin
      `uvm_info("USB_HUB_STATUS_CHANGE", $sformatf("%s: bitmap=%02h", label, bitmap), UVM_LOW)
    end
  endtask

  // Poll with no change pending: the first handshake must be NAK; then abort the poll.
  // allow_cleared_report accepts one documented 00h report first (chipsalliance/usb2#187).
  task expect_nak(string label, bit allow_cleared_report = 1'b0);
    svt_usb_transfer transfer;
    svt_usb_protocol_service_abort_current_transfer_sequence abort_sequence;
    process observer;
    time remaining;
    bit nak_observed;
    string first_pid;

    #(2 * frame_period());
    nak_observed = 1'b0;
    first_pid = "none";
    transfer = svt_usb_transfer::type_id::create(label);
    fork
      begin
        uvm_object rx_object;
        svt_usb_packet rx_packet;
        observer = process::self();
        host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(rx_object);
        if ($cast(rx_packet, rx_object)) begin
          first_pid = rx_packet.get_pid_name_val() === svt_usb_packet::NAK ? "NAK" : "not NAK";
          nak_observed = rx_packet.get_pid_name_val() === svt_usb_packet::NAK;
        end
        if (nak_observed) begin
          abort_sequence = svt_usb_protocol_service_abort_current_transfer_sequence::type_id::create("abort_status_change_poll");
          abort_sequence.dev_add = topology.device_address;
          abort_sequence.ep_number = 1;
          abort_sequence.dir_seq = svt_usb_types::IN;
          abort_sequence.force_immd_abrt = 1'b0;
          abort_sequence.start(p_sequencer.prot_service_sequencer);
        end
      end
    join_none
    wait (observer != null);
    start_poll(transfer, label, remaining);
    run_owned_transfer(transfer, label, remaining);
    if (observer.status() != process::FINISHED) begin
      observer.kill();
    end
    checks++;
    if (allow_cleared_report && !nak_observed && transfer.status === svt_sequence_item::ACCEPT &&
        transfer.completed_payload_bytes() == 1 && transfer.payload != null && transfer.payload.data[0] === 8'h00) begin
      `uvm_info("USB_HUB_STATUS_CHANGE", $sformatf("%s: 00h report armed before the clear (documented, chipsalliance/usb2#187)", label), UVM_LOW)
      expect_nak({label, " after 00h report"});
      return;
    end
    if (!nak_observed || transfer.status !== svt_sequence_item::ABORTED) begin
      failures++;
      `uvm_error("USB_HUB_STATUS_CHANGE", $sformatf("%s: first handshake %s, poll status=%s bytes=%0d data=%02h (expected NAK)",
        label, first_pid, transfer.status.name(), transfer.completed_payload_bytes(),
        transfer.payload != null && transfer.completed_payload_bytes() > 0 ? transfer.payload.data[0] : 8'h00))
    end else begin
      `uvm_info("USB_HUB_STATUS_CHANGE", $sformatf("%s: NAK, poll aborted", label), UVM_LOW)
    end
  endtask

  virtual task body();
    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0] || !topology.active_devices[1]) begin
      `uvm_fatal("USB_HUB_STATUS_CHANGE", "Status change checks require the hub topology with DEV0 and DEV1 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    for (int unsigned port = 1; port <= 2; port++) begin
      expect_port(port, 16'h0000, 16'h0000, 16'hffff, 16'h0000, "No change after initialization");
    end
    expect_nak("No change pending", 1'b1);

    set_port_feature(PORT_RESET, 2);
    expect_bitmap(8'h04, "C_PORT_RESET port 2");
    expect_bitmap(8'h04, "C_PORT_RESET port 2, second poll");
    expect_bitmap(8'h04, "C_PORT_RESET port 2, third poll");
    set_port_feature(PORT_RESET, 1);
    expect_bitmap(8'h06, "C_PORT_RESET ports 1 and 2");
    clear_port_feature(C_PORT_RESET, 2);
    expect_bitmap(8'h02, "C_PORT_RESET port 1 after port 2 cleared");
    clear_port_feature(C_PORT_RESET, 1);
    expect_nak("All changes cleared", 1'b1);
    for (int unsigned port = 1; port <= 2; port++) begin
      expect_port(port, 16'h0000, 16'h0000, 16'hffff, 16'h0000, "No change at end");
    end

    `uvm_info("USB_HUB_STATUS_CHANGE", $sformatf("%0d status change checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass
