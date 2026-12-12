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

// Hub downstream port power control after INIT (both ports enabled):
// - USB 2.0 11.11: "the hub must support the Powered-off state for all ports".
// - 11.24.2.2: ClearPortFeature(PORT_POWER) places the port in the Powered-off state;
//   clearing a feature that is already cleared is a no-operation; ClearPortFeature
//   (PORT_ENABLE) on a Powered-off port is a no-operation.
// - 11.24.2.7.1.1/.2/.6, 11.24.2.7.2.1: in Powered-off, PORT_POWER, PORT_CONNECTION,
//   PORT_ENABLE and C_PORT_CONNECTION read 0.
// - 11.24.2.13: SetPortFeature(PORT_POWER) sets PORT_POWER; the attached device is then
//   detected (PORT_CONNECTION and C_PORT_CONNECTION set, port still disabled).
// - 11.5.1.2: SetConfiguration() with a non-zero value places every port in Powered-off.
// - 11.5.1.2: in Powered-off the port transmitters/receivers are disabled, so the
//   embedded device on that port must not answer (checked last, on UTMI).
class usb_hub_port_power_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_port_power_host_seq)

  typedef enum {ACT_CLEAR_POWER, ACT_CLEAR_POWER_AGAIN, ACT_CLEAR_ENABLE_OFF, ACT_SET_POWER,
                ACT_RESET_AFTER_POWER, ACT_SET_CONFIGURATION, ACT_ISOLATED} action_e;
  localparam int unsigned PORT_POWER_FEATURE = 8;
  localparam int unsigned PORT_ENABLE_FEATURE = 1;

  virtual svt_usb_if mac_if;
  int unsigned status_checks;
  int unsigned status_failures;
  action_e sampled_action;
  int unsigned sampled_port;

  covergroup port_power_cg;
    option.per_instance = 1;
    action_cp: coverpoint sampled_action;
    port_cp: coverpoint sampled_port { bins port1 = {1}; bins port2 = {2}; }
  endgroup

  function new(string name = "usb_hub_port_power_host_seq");
    super.new(name);
    port_power_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_PORT_POWER";
  endfunction

  function void sample(action_e action, int unsigned port);
    sampled_action = action;
    sampled_port = port;
    port_power_cg.sample();
  endfunction

  // GetPortStatus and compare wPortStatus bits 8 (POWER), 0 (CONNECTION), 1 (ENABLE)
  // and wPortChange bit 0 (C_PORT_CONNECTION). A mismatch is an error, not fatal,
  // so every rule is reported. Checks of the Powered-off state pass known_bug.
  task check_port(int unsigned port, bit power, bit connection, bit enable, bit c_connection, string label,
                  string known_bug = "");
    bit [15:0] status;
    bit [15:0] change;
    get_port_status(port);
    status = {discovered_payload[1], discovered_payload[0]};
    change = {discovered_payload[3], discovered_payload[2]};
    status_checks++;
    if (status[8] !== power || status[0] !== connection || status[1] !== enable || change[0] !== c_connection) begin
      string message;
      message = $sformatf(
        "%s: port %0d wPortStatus=%04h wPortChange=%04h: POWER=%0b CONNECTION=%0b ENABLE=%0b C_CONNECTION=%0b, expected %0b %0b %0b %0b",
        label, port, status, change, status[8], status[0], status[1], change[0], power, connection, enable, c_connection);
      if (known_bug == "") begin
        status_failures++;
        `uvm_error("USB_HUB_PORT_POWER", message)
      end else if (usb_known_rtl_bug("USB_HUB_PORT_POWER", known_bug, message)) begin
        status_failures++;
      end
    end else begin
      `uvm_info("USB_HUB_PORT_POWER", $sformatf("%s: port %0d wPortStatus=%04h wPortChange=%04h as expected",
        label, port, status, change), UVM_LOW)
    end
  endtask

  task port_feature(bit set, int unsigned feature, int unsigned port, string label);
    byte unsigned empty[$];
    hub_control(8'h23, set ? 3 : 1, 16'(feature), 16'(port), 0, topology.device_address, label, empty);
  endtask

  // chipsalliance/usb2#181: PORT_POWER is a no-op and there is no Powered-off state.
  localparam string POWER_BUG = "chipsalliance/usb2#181";

  virtual task body();
    byte unsigned empty[$];
    byte unsigned expected[$];
    byte unsigned configuration;
    bit [6:0] dev0_address;  // DEV0 is at address 0 after the re-admission PORT_RESET
    usb_old_address_probe probe;
    completed = 0;
    status_checks = 0;
    status_failures = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || mac_if == null ||
        topology.active_devices !== 2'b11) begin
      `uvm_fatal("USB_HUB_PORT_POWER", "Port power scenario requires the hub, both children, and the DUT UTMI interface")
    end
    if (topology.phy_if == USB_PHY_ULPI) `uvm_fatal("USB_HUB_PORT_POWER", "UTMI observation is required; ULPI is not supported")
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    dev0_address = 0;
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_CONFIGURATION", empty, 1);
    configuration = discovered_payload[0];

    // After INIT both ports are powered, connected and enabled.
    check_port(1, 1, 1, 1, 0, "INIT_PORT1");
    check_port(2, 1, 1, 1, 0, "INIT_PORT2");

    // ClearPortFeature(PORT_POWER) on port 1 only.
    port_feature(0, PORT_POWER_FEATURE, 1, "CLEAR_PORT_POWER_1");
    check_port(1, 0, 0, 0, 0, "POWERED_OFF_PORT1", POWER_BUG);
    check_port(2, 1, 1, 1, 0, "UNTOUCHED_PORT2");
    sample(ACT_CLEAR_POWER, 1);

    // Clearing an already cleared feature, and PORT_ENABLE on a Powered-off port: no-ops.
    port_feature(0, PORT_POWER_FEATURE, 1, "CLEAR_PORT_POWER_1_AGAIN");
    check_port(1, 0, 0, 0, 0, "STILL_POWERED_OFF_PORT1", POWER_BUG);
    sample(ACT_CLEAR_POWER_AGAIN, 1);
    port_feature(0, PORT_ENABLE_FEATURE, 1, "CLEAR_PORT_ENABLE_POWERED_OFF_1");
    check_port(1, 0, 0, 0, 0, "ENABLE_NOOP_PORT1", POWER_BUG);
    sample(ACT_CLEAR_ENABLE_OFF, 1);

    // SetPortFeature(PORT_POWER): the attached embedded device is detected again.
    port_feature(1, PORT_POWER_FEATURE, 1, "SET_PORT_POWER_1");
    #(usb_cfg.tattdb * 1ps);
    check_port(1, 1, 1, 0, 1, "POWERED_ON_PORT1", POWER_BUG);
    sample(ACT_SET_POWER, 1);
    // Normal admission (PORT_POWER, clear C_PORT_CONNECTION, PORT_RESET) re-enables it.
    port_index = 0;
    reset_port();
    check_port(1, 1, 1, 1, 0, "READMITTED_PORT1");
    sample(ACT_RESET_AFTER_POWER, 1);

    // SetConfiguration(0) then SetConfiguration(n): every port is Powered-off (11.5.1.2).
    hub_control(0, 9, 0, 0, 0, topology.device_address, "HUB_DECONFIGURE", empty);
    hub_control(0, 9, {8'b0, configuration}, 0, 0, topology.device_address, "HUB_RECONFIGURE", empty);
    expected = '{configuration};
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_RECONFIGURED", expected);
    check_port(1, 0, 0, 0, 0, "SET_CONFIGURATION_PORT1", POWER_BUG);
    check_port(2, 0, 0, 0, 0, "SET_CONFIGURATION_PORT2", POWER_BUG);
    sample(ACT_SET_CONFIGURATION, 1);
    sample(ACT_SET_CONFIGURATION, 2);

    // Port 1 Powered-off again: its device must not see bus traffic (11.5.1.2).
    port_feature(1, PORT_POWER_FEATURE, 1, "SET_PORT_POWER_1_FOR_ISOLATION");
    port_feature(0, PORT_POWER_FEATURE, 1, "CLEAR_PORT_POWER_1_FOR_ISOLATION");
    check_port(1, 0, 0, 0, 0, "ISOLATION_PORT1", POWER_BUG);
    `uvm_info("USB_HUB_PORT_POWER", $sformatf("Status checks=%0d failures=%0d; probing DEV0 address %02h on Powered-off port 1",
      status_checks, status_failures, dev0_address), UVM_LOW)
    probe = usb_old_address_probe::type_id::create("powered_off_probe");
    probe.run(p_sequencer, mac_if, dev0_address, topology.speed == USB_SPEED_FULL ? svt_usb_types::FS : svt_usb_types::HS, this, null,
              POWER_BUG);
    sample(ACT_ISOLATED, 1);

    `uvm_info("USB_HUB_PORT_POWER", $sformatf("Port power scenario complete: status checks=%0d failures=%0d coverage=%0.1f%%",
      status_checks, status_failures, port_power_cg.get_inst_coverage()), UVM_LOW)
    completed = 1;
  endtask
endclass
