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
// Hub downstream port enable / disable / reset rules (USB 2.0 11.5.1.3-11.5.1.6,
// 11.24.2.2, 11.24.2.7.1.2, 11.24.2.7.1.3, 11.24.2.7.2.2, 11.24.2.13, 11.12.4).
// Runs after hub INIT with DEV0 only: port 1 is connected and enabled, port 2 is
// disconnected.
//   Disconnected port 2
//   - SetPortFeature(PORT_RESET): no Resetting state (11.5.1.5), so PORT_ENABLE
//     and C_PORT_RESET stay 0.
//   - SetPortFeature(PORT_ENABLE) / (PORT_SUSPEND): PORT_ENABLE and PORT_SUSPEND
//     stay 0 (11.24.2.7.1.2, 11.24.2.7.1.3).
//   Connected port 1
//   - ClearPortFeature(PORT_ENABLE): port Disabled (11.5.1.4); C_PORT_ENABLE is
//     not set by a software disable (11.24.2.7.2.2).
//   - SetPortFeature(PORT_SUSPEND) while disabled: PORT_SUSPEND stays 0 (11.24.2.7.1.3).
//   - SetPortFeature(PORT_ENABLE) while disabled: PORT_ENABLE "may be set only as
//     a result of a SetPortFeature(PORT_RESET) request" (11.24.2.7.1.2), so it
//     stays 0. A hub that sets it is a deviation.
//   - SetPortFeature(PORT_RESET): Resetting then Enabled with C_PORT_RESET = 1
//     (11.24.2.13), reported in the status-change bitmap (11.12.4), cleared by
//     ClearPortFeature(C_PORT_RESET).
// Deviations are logged; with strict = 1 they are fatal at the end.
class usb_hub_port_enable_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_port_enable_host_seq)

  localparam int unsigned CONNECTED_PORT = 1;
  localparam int unsigned DISCONNECTED_PORT = 2;
  localparam bit [15:0] PORT_ENABLE = 1;
  localparam bit [15:0] PORT_SUSPEND = 2;
  localparam bit [15:0] PORT_RESET = 4;
  localparam bit [15:0] C_PORT_RESET = 20;

  bit strict;
  string deviations[$];

  function new(string name = "usb_hub_port_enable_host_seq");
    super.new(name);
  endfunction

  task set_port_feature(int unsigned port, bit [15:0] selector, string label);
    byte unsigned empty[$];

    hub_control(8'h23, 3, selector, 16'(port), 0, topology.device_address, label, empty);
  endtask

  task clear_port_feature(int unsigned port, bit [15:0] selector, string label);
    byte unsigned empty[$];

    hub_control(8'h23, 1, selector, 16'(port), 0, topology.device_address, label, empty);
  endtask

  // GetPortStatus, returned as {wPortChange, wPortStatus}.
  task read_port(int unsigned port, string label, output bit [15:0] status, output bit [15:0] change);
    get_port_status(port);
    if (discovered_payload.size() != 4) begin
      `uvm_fatal("USB_HUB_PORT", $sformatf("%s: GetPortStatus returned %0d bytes", label, discovered_payload.size()))
    end
    status = {discovered_payload[1], discovered_payload[0]};
    change = {discovered_payload[3], discovered_payload[2]};
    `uvm_info("USB_HUB_PORT", $sformatf("%s: port %0d wPortStatus=%04h wPortChange=%04h", label, port, status, change), UVM_LOW)
  endtask

  // Required port bits; a mismatch is fatal.
  task check_port(int unsigned port, string label, bit connection, bit enable, bit suspend, bit c_reset);
    bit [15:0] status;
    bit [15:0] change;

    read_port(port, label, status, change);
    if (status[0] !== connection || status[1] !== enable || status[2] !== suspend || status[4] !== 1'b0 ||
        change[1] !== 1'b0 || change[2] !== 1'b0 || change[4] !== c_reset) begin
      `uvm_fatal("USB_HUB_PORT", $sformatf(
        "%s: port %0d expected CONNECTION=%0b ENABLE=%0b SUSPEND=%0b RESET=0 C_ENABLE=0 C_SUSPEND=0 C_RESET=%0b, got wPortStatus=%04h wPortChange=%04h",
        label, port, connection, enable, suspend, c_reset, status, change))
    end
  endtask

  // SetPortFeature(PORT_RESET) on the connected port, wait for Enabled.
  task reset_connected_port(string label);
    bit [15:0] status;
    bit [15:0] change;
    realtime deadline;

    set_port_feature(CONNECTED_PORT, PORT_RESET, label);
    deadline = $realtime + topology.link_timeout;
    do begin
      #(usb_cfg.tdrst * 1ps);
      read_port(CONNECTED_PORT, {label, "_POLL"}, status, change);
      if (status[4] === 1'b0 && status[1] === 1'b1 && change[4] === 1'b1) begin
        break;
      end
    end while ($realtime < deadline);
    if ($realtime >= deadline) begin
      `uvm_fatal("USB_HUB_PORT", $sformatf("%s: port %0d reset did not complete", label, CONNECTED_PORT))
    end
  endtask

  virtual task body();
    bit [15:0] status;
    bit [15:0] change;

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    if (topology.active_devices !== 2'b01) begin
      `uvm_fatal("USB_HUB_PORT", "The port enable scenario needs DEV0 only (+usb_active_devices=1)")
    end

    // Disconnected port 2.
    check_port(DISCONNECTED_PORT, "DISCONNECTED_INITIAL", 0, 0, 0, 0);
    set_port_feature(DISCONNECTED_PORT, PORT_RESET, "DISCONNECTED_SET_PORT_RESET");
    #(usb_cfg.tdrst * 1ps);
    check_port(DISCONNECTED_PORT, "DISCONNECTED_AFTER_PORT_RESET", 0, 0, 0, 0);
    set_port_feature(DISCONNECTED_PORT, PORT_ENABLE, "DISCONNECTED_SET_PORT_ENABLE");
    check_port(DISCONNECTED_PORT, "DISCONNECTED_AFTER_PORT_ENABLE", 0, 0, 0, 0);
    set_port_feature(DISCONNECTED_PORT, PORT_SUSPEND, "DISCONNECTED_SET_PORT_SUSPEND");
    check_port(DISCONNECTED_PORT, "DISCONNECTED_AFTER_PORT_SUSPEND", 0, 0, 0, 0);

    // Connected port 1: Enabled -> Disabled.
    check_port(CONNECTED_PORT, "CONNECTED_INITIAL", 1, 1, 0, 0);
    clear_port_feature(CONNECTED_PORT, PORT_ENABLE, "CONNECTED_CLEAR_PORT_ENABLE");
    check_port(CONNECTED_PORT, "CONNECTED_DISABLED", 1, 0, 0, 0);
    set_port_feature(CONNECTED_PORT, PORT_SUSPEND, "DISABLED_SET_PORT_SUSPEND");
    check_port(CONNECTED_PORT, "DISABLED_AFTER_PORT_SUSPEND", 1, 0, 0, 0);

    // 11.24.2.7.1.2: only PORT_RESET may set PORT_ENABLE.
    set_port_feature(CONNECTED_PORT, PORT_ENABLE, "DISABLED_SET_PORT_ENABLE");
    read_port(CONNECTED_PORT, "DISABLED_AFTER_PORT_ENABLE", status, change);
    if (status[1] !== 1'b0 || change[4] !== 1'b0) begin
      deviations.push_back($sformatf("SetPortFeature(PORT_ENABLE) on disabled port %0d: 11.24.2.7.1.2 PORT_ENABLE may be set only by PORT_RESET; observed wPortStatus=%04h wPortChange=%04h",
        CONNECTED_PORT, status, change));
      `uvm_info("USB_HUB_PORT", {"DEVIATION ", deviations[$]}, UVM_LOW)
      clear_port_feature(CONNECTED_PORT, PORT_ENABLE, "DISABLED_CLEAR_PORT_ENABLE_AGAIN");
      check_port(CONNECTED_PORT, "CONNECTED_DISABLED_AGAIN", 1, 0, 0, 0);
    end

    // Disabled -> Resetting -> Enabled.
    reset_connected_port("CONNECTED_SET_PORT_RESET");
    check_port(CONNECTED_PORT, "CONNECTED_AFTER_PORT_RESET", 1, 1, 0, 1);
    poll_status_change(CONNECTED_PORT, "HUB_STATUS_CHANGE_PORT_RESET");
    clear_port_feature(CONNECTED_PORT, C_PORT_RESET, "CONNECTED_CLEAR_C_PORT_RESET");
    check_port(CONNECTED_PORT, "CONNECTED_FINAL", 1, 1, 0, 0);
    check_port(DISCONNECTED_PORT, "DISCONNECTED_FINAL", 0, 0, 0, 0);

    foreach (deviations[i]) begin
      `uvm_info("USB_HUB_PORT", $sformatf("Deviation %0d: %s", i, deviations[i]), UVM_LOW)
    end
    if (strict && deviations.size() != 0) begin
      `uvm_fatal("USB_HUB_PORT", $sformatf("%0d port enable deviations (see DEVIATION messages)", deviations.size()))
    end
    completed = validated_transfer_count > 0;
    `uvm_info("USB_HUB_PORT", $sformatf("Hub port enable checks complete: transfers=%0d deviations=%0d",
      validated_transfer_count, deviations.size()), UVM_LOW)
  endtask
endclass
