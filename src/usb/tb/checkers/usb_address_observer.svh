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

// Reuse owned USB/AXI snapshots and native reset completion, without OCP queues.
class usb_address_observer extends usb_ocp_observer;
  `uvm_component_utils(usb_address_observer)
  svt_usb_link native_link;
  usb_address_probe_policy probe;
  int unsigned reset_count;
  uvm_analysis_port #(usb_ocp_event) setter_ap;
  protected realtime tx_started_at[int unsigned];

  // Construct the passive analysis-only specialization.
  function new(string name = "usb_address_observer", uvm_component parent = null);
    super.new(name, parent);
    stream_only = 1;
    setter_ap = new("setter_ap", this);
  endfunction

  // Capture native packet-start time before the full token address is available.
  function void record_tx_start(svt_usb_packet pkt);
    if (pkt == null || tx_started_at.num() >= QUEUE_LIMIT) `uvm_fatal("USB_ADDRESS_MON", "Missing/bounded TX packet-start context")
    tx_started_at[pkt.get_inst_id()] = $realtime;
  endfunction

  // Join packet-start metadata to the actual ended token used for recovery checking.
  virtual function void ocp_configure_packet_snapshot(svt_usb_packet pkt, usb_ocp_event item, logic host_tx);
    if (!host_tx) return;
    if (tx_started_at.exists(pkt.get_inst_id())) begin
      item.packet_started_at = tx_started_at[pkt.get_inst_id()];
      tx_started_at.delete(pkt.get_inst_id());
    end else if (item.pid === svt_usb_packet::SETUP) begin
      `uvm_fatal("USB_ADDRESS_MON", "SETUP packet ended without native TX-start timing evidence")
    end
  endfunction

  // Publish complete immutable snapshots before waking any stimulus pacing waiter.
  virtual function void ocp_publish_snapshot(usb_ocp_event item);
    super.ocp_publish_snapshot(item);
    if (item.kind == usb_ocp_event::USB_TRANSFER && item.setup[1] === 5) setter_ap.write(item);
    if (item.kind == usb_ocp_event::USB_TRANSFER && item.expected_device_timeout) probe.observed_done.trigger();
    if (item.kind == usb_ocp_event::USB_TRANSFER && (transfer_count == 1 || transfer_count % 64 == 0)) begin
      `uvm_info("USB_ADDRESS_MON", $sformatf("Observed transfer milestone: completed=%0d slot=%0d address=%02h",
        transfer_count, item.device_slot, item.address), UVM_LOW)
    end
  endfunction

  // Preserve the actual native transfer while qualifying a deliberately silent probe.
  virtual function void ocp_configure_transfer_snapshot(svt_usb_transfer xfer, usb_ocp_event item);
    if (probe != null && probe.active && xfer.device_address === probe.address && xfer.endpoint_number === 0) begin
      item.expected_device_timeout = 1;
      item.device_slot = probe.slot;
    end
  endfunction

  // Observe actual reset completion; submitting a service does not establish reset.
  virtual task run_phase(uvm_phase phase);
    if (native_link == null || native_link.NOTIFY_PROTOCOL_RESET_COMPLETED == null || native_link.NOTIFY_DRIVING_PROTOCOL_RESET == null) begin
      `uvm_fatal("USB_ADDRESS_MON", "Native USB2 reset-completion observation is required")
    end
    `uvm_info("USB_ADDRESS_MON", "Passive USB/AXI stream active; waiting for native upstream reset completions", UVM_LOW)
    fork
      forever begin
        usb_ocp_event item;
        native_link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_on();
        item = usb_ocp_event::type_id::create("observed_upstream_reset_start");
        item.kind = usb_ocp_event::USB_RESET;
        ocp_publish_snapshot(item);
        `uvm_info("USB_ADDRESS_MON", "Observed upstream reset drive; control domains invalidated before recovery", UVM_LOW)
        native_link.NOTIFY_DRIVING_PROTOCOL_RESET.wait_off();
      end
      forever begin
        usb_ocp_event item;
        native_link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
        item = usb_ocp_event::type_id::create("observed_upstream_reset_end");
        item.kind = usb_ocp_event::USB_RESET;
        item.reset_complete = 1;
        reset_count++;
        // Reset completion retires any truncated non-control packet metadata.
        tx_started_at.delete();
        ocp_publish_snapshot(item);
        `uvm_info("USB_ADDRESS_MON", $sformatf("Observed upstream reset completion=%0d; stream resynchronized", reset_count), UVM_LOW)
      end
    join
  endtask

  // Drain belongs to the producer; consumers do not call across component roles.
  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (!ocp_check_drained()) `uvm_error("USB_ADDRESS_MON", "USB/AXI observation ledger did not drain")
    `uvm_info("USB_ADDRESS_MON", $sformatf("Final stream totals: transfers=%0d packets=%0d upstream_resets=%0d drained=%b",
      transfer_count, packet_count, reset_count, ocp_check_drained()), UVM_LOW)
  endfunction
endclass
