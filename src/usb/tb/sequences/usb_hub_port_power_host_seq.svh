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

// Hub downstream port power requests after INIT (both ports enabled).
// USB 2.0 11.11 requires a Powered-off state, and 11.24.2.2, 11.24.2.13 and
// 11.5.1.2 define how ClearPortFeature(PORT_POWER), SetPortFeature(PORT_POWER)
// and SetConfiguration() enter and leave it. The usb2 uArch (Hub Class
// State-Changing Requests, chipsalliance/usb2#181) documents that this hub
// has no Powered-off state: "The ports are always powered and have no
// Powered-off state. The Hub completes SET_FEATURE(PORT_POWER) and
// CLEAR_FEATURE(PORT_POWER) and makes no change. wPortStatus.PORT_POWER always
// reads 1. SET_CONFIGURATION does not change port power." The test checks this
// documented behavior:
// - Clear/SetPortFeature(PORT_POWER) on each port complete, and both ports
//   keep POWER = 1, CONNECTION = 1, ENABLE = 1 and C_PORT_CONNECTION = 0.
// - SetConfiguration(0) then SetConfiguration(n) to the hub keeps POWER = 1 and
//   CONNECTION = 1 on both ports.
class usb_hub_port_power_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_port_power_host_seq)

  typedef enum {ACT_CLEAR_POWER, ACT_CLEAR_POWER_AGAIN, ACT_SET_POWER, ACT_SET_CONFIGURATION} action_e;
  localparam int unsigned PORT_POWER_FEATURE = 8;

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

  // GetPortStatus and compare wPortStatus bits 8 (POWER), 0 (CONNECTION) and,
  // when check_enable = 1, 1 (ENABLE) and wPortChange bit 0 (C_PORT_CONNECTION).
  // A mismatch is an error, not fatal, so every check is reported.
  task check_port(int unsigned port, string label, bit check_enable = 1'b1);
    bit [15:0] status;
    bit [15:0] change;
    get_port_status(port);
    status = {discovered_payload[1], discovered_payload[0]};
    change = {discovered_payload[3], discovered_payload[2]};
    status_checks++;
    if (status[8] !== 1'b1 || status[0] !== 1'b1 || (check_enable && (status[1] !== 1'b1 || change[0] !== 1'b0))) begin
      status_failures++;
      `uvm_error("USB_HUB_PORT_POWER", $sformatf(
        "%s: port %0d wPortStatus=%04h wPortChange=%04h: POWER=%0b CONNECTION=%0b ENABLE=%0b C_CONNECTION=%0b, expected 1 1%s",
        label, port, status, change, status[8], status[0], status[1], change[0], check_enable ? " 1 0" : ""))
    end else begin
      `uvm_info("USB_HUB_PORT_POWER", $sformatf("%s: port %0d wPortStatus=%04h wPortChange=%04h as expected",
        label, port, status, change), UVM_LOW)
    end
  endtask

  task port_feature(bit set, int unsigned feature, int unsigned port, string label);
    byte unsigned empty[$];
    hub_control(8'h23, set ? 3 : 1, 16'(feature), 16'(port), 0, topology.device_address, label, empty);
  endtask

  virtual task body();
    byte unsigned empty[$];
    byte unsigned expected[$];
    byte unsigned configuration;
    completed = 0;
    status_checks = 0;
    status_failures = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || topology.active_devices !== 2'b11) begin
      `uvm_fatal("USB_HUB_PORT_POWER", "Port power scenario requires the hub and both children")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_CONFIGURATION", empty, 1);
    configuration = discovered_payload[0];

    check_port(1, "INIT_PORT1");
    check_port(2, "INIT_PORT2");

    for (int unsigned port = 1; port <= 2; port++) begin
      port_feature(0, PORT_POWER_FEATURE, port, $sformatf("CLEAR_PORT_POWER_%0d", port));
      check_port(1, $sformatf("PORT1_AFTER_CLEAR_PORT_POWER_%0d", port));
      check_port(2, $sformatf("PORT2_AFTER_CLEAR_PORT_POWER_%0d", port));
      sample(ACT_CLEAR_POWER, port);
      port_feature(0, PORT_POWER_FEATURE, port, $sformatf("CLEAR_PORT_POWER_%0d_AGAIN", port));
      check_port(port, $sformatf("PORT%0d_AFTER_CLEAR_PORT_POWER_AGAIN", port));
      sample(ACT_CLEAR_POWER_AGAIN, port);
      port_feature(1, PORT_POWER_FEATURE, port, $sformatf("SET_PORT_POWER_%0d", port));
      #(usb_cfg.tattdb * 1ps);
      check_port(port, $sformatf("PORT%0d_AFTER_SET_PORT_POWER", port));
      sample(ACT_SET_POWER, port);
    end

    hub_control(0, 9, 0, 0, 0, topology.device_address, "HUB_DECONFIGURE", empty);
    hub_control(0, 9, {8'b0, configuration}, 0, 0, topology.device_address, "HUB_RECONFIGURE", empty);
    expected = '{configuration};
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, "HUB_RECONFIGURED", expected);
    check_port(1, "SET_CONFIGURATION_PORT1", 1'b0);
    check_port(2, "SET_CONFIGURATION_PORT2", 1'b0);
    sample(ACT_SET_CONFIGURATION, 1);
    sample(ACT_SET_CONFIGURATION, 2);

    `uvm_info("USB_HUB_PORT_POWER", $sformatf("Port power scenario complete: status checks=%0d failures=%0d coverage=%0.1f%%",
      status_checks, status_failures, port_power_cg.get_inst_coverage()), UVM_LOW)
    completed = 1;
  endtask
endclass
