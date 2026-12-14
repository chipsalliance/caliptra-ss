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
// Hub configuration state and the standard requests that depend on it
// (USB 2.0 9.4.1, 9.4.2, 9.4.4, 9.4.5, 9.4.7, 9.4.9, 9.4.10):
//   Configured state
//   - GetConfiguration returns 1; GetInterface(0) returns alternate setting 0
//     (Programmer's Guide 3.2.5.1, request code 0x06).
//   - SetConfiguration(2) is a Request Error and keeps configuration 1.
//   - 9.4.5: "The Halt feature is reset to zero after either a SetConfiguration()
//     or SetInterface() request even if the requested configuration or interface
//     is the same": halt EP 0x81, SetConfiguration(1), GetStatus(0x81) = 0.
//   Address state (SetConfiguration(0))
//   - GetConfiguration returns 0; GetStatus(device) and GetStatus(EP0) complete.
//   - GetStatus(interface), GetStatus(EP 0x81) and Set/ClearFeature(ENDPOINT_HALT,
//     0x81) are Request Errors.
//   GetInterface / SetInterface responses are only logged: Table 11-14 (as changed
//   by the December 2000 errata) defines them as Standard only for a multiple-TT
//   hub at high speed; this hub is single TT (bDeviceProtocol 1 or 0).
//   Back to Configured: SetConfiguration(1), GetConfiguration = 1, EP 0x81 not halted.
// The hub must accept each request that is valid. A request that the spec makes
// a Request Error but the hub completes, or a halt that is not reset, is a
// deviation: it is logged and, with strict = 1, fatal at the end.
class usb_hub_config_state_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_config_state_host_seq)

  byte unsigned self_powered_status = byte'(!$test$plusargs("usb_bus_powered"));

  bit strict;
  string deviations[$];

  function new(string name = "usb_hub_config_state_host_seq");
    super.new(name);
  endfunction

  function void deviation(string label, string rule, string observed);
    string text;

    text = $sformatf("%s: %s; observed %s", label, rule, observed);
    deviations.push_back(text);
    `uvm_info("USB_HUB_CONFIG", {"DEVIATION ", text}, UVM_LOW)
  endfunction

  // A request the spec makes a Request Error in the current state.
  task expect_request_error(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value,
                            bit [15:0] index, bit [15:0] length, string label, string rule);
    bit stalled;
    string outcome;

    `uvm_info("USB_HUB_CONFIG", $sformatf("%s: expect STALL (%s)", label, rule), UVM_LOW)
    run_request(bmrequesttype, request, value, index, length, label, stalled, outcome);
    if (!stalled) begin
      deviation(label, {rule, " requires a STALL (request rejected)"}, $sformatf("%s data=%p", outcome, last_payload));
    end
  endtask

  // A request whose hub response is not defined (Table 11-14): log the outcome only.
  task probe_undefined(byte unsigned bmrequesttype, byte unsigned request, bit [15:0] value,
                       bit [15:0] index, bit [15:0] length, string label);
    bit stalled;
    string outcome;

    run_request(bmrequesttype, request, value, index, length, label, stalled, outcome);
    `uvm_info("USB_HUB_CONFIG", $sformatf("%s (not defined for a single-TT hub, Table 11-14): %s data=%p",
      label, stalled ? "STALL" : outcome, last_payload), UVM_LOW)
  endtask

  task get_configuration(byte unsigned value, string label);
    hub_control(8'h80, 8, 0, 0, 1, topology.device_address, label, '{value});
  endtask

  task set_configuration(byte unsigned value, string label);
    byte unsigned empty[$];

    hub_control(8'h00, 9, 16'(value), 0, 0, topology.device_address, label, empty);
  endtask

  // GetStatus(EP 0x81) without a fixed expectation: returns the Halt bit.
  task read_ep81_halt(string label, output bit halted);
    bit stalled;
    string outcome;

    run_request(8'h82, 0, 0, 16'h0081, 2, label, stalled, outcome);
    if (stalled || last_payload.size() != 2 || last_payload[1] != 8'h00 || last_payload[0][7:1] != 7'h00) begin
      `uvm_fatal("USB_HUB_CONFIG", $sformatf("%s: expected two status bytes, got %s data=%p", label, outcome, last_payload))
    end
    halted = last_payload[0][0];
    `uvm_info("USB_HUB_CONFIG", $sformatf("%s: EP 0x81 Halt=%0b", label, halted), UVM_LOW)
  endtask

  // Leave EP 0x81 not halted, whatever an earlier deviation did.
  task restore_ep81(string label);
    byte unsigned empty[$];
    bit halted;

    read_ep81_halt({label, "_STATUS"}, halted);
    if (halted) begin
      hub_control(8'h02, 1, 0, 16'h0081, 0, topology.device_address, {label, "_CLEAR_HALT"}, empty);
    end
  endtask

  virtual task body();
    byte unsigned empty[$];
    byte unsigned zero_status[$];
    bit halted;

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    zero_status = '{8'h00, 8'h00};

    // Configured state.
    get_configuration(1, "GET_CONFIGURATION_CONFIGURED");
    hub_control(8'h81, 10, 0, 0, 1, topology.device_address, "GET_INTERFACE_0_CONFIGURED", '{8'h00});
    probe_undefined(8'h81, 10, 0, 1, 1, "GET_INTERFACE_1_CONFIGURED");
    probe_undefined(8'h01, 11, 1, 0, 0, "SET_INTERFACE_0_ALT_1_CONFIGURED");
    probe_undefined(8'h01, 11, 0, 0, 0, "SET_INTERFACE_0_ALT_0_CONFIGURED");
    hub_control_stall(8'h00, 9, 2, 0, 0, "SET_CONFIGURATION_2_CONFIGURED");
    get_configuration(1, "GET_CONFIGURATION_AFTER_BAD_SET");

    // 9.4.5: SetConfiguration resets Halt, even for the current configuration.
    hub_control(8'h02, 3, 0, 16'h0081, 0, topology.device_address, "SET_EP81_HALT_CONFIGURED", empty);
    read_ep81_halt("GET_EP81_STATUS_HALTED", halted);
    if (!halted) begin
      `uvm_fatal("USB_HUB_CONFIG", "SetFeature(ENDPOINT_HALT, 0x81) did not set Halt")
    end
    set_configuration(1, "SET_CONFIGURATION_1_SAME");
    read_ep81_halt("GET_EP81_STATUS_AFTER_SET_CONFIGURATION", halted);
    if (halted) begin
      deviation("GET_EP81_STATUS_AFTER_SET_CONFIGURATION", "9.4.5 Halt is reset to zero after SetConfiguration()", "Halt=1");
    end
    restore_ep81("RESTORE_EP81_CONFIGURED");

    // Address state.
    set_configuration(0, "SET_CONFIGURATION_0");
    get_configuration(0, "GET_CONFIGURATION_ADDRESS");
    hub_control(8'h80, 0, 0, 0, 2, topology.device_address, "GET_DEVICE_STATUS_ADDRESS", '{self_powered_status, 8'h00});
    hub_control(8'h82, 0, 0, 16'h0000, 2, topology.device_address, "GET_EP00_STATUS_ADDRESS", zero_status);
    hub_control(8'h82, 0, 0, 16'h0080, 2, topology.device_address, "GET_EP80_STATUS_ADDRESS", zero_status);
    probe_undefined(8'h81, 10, 0, 0, 1, "GET_INTERFACE_0_ADDRESS");
    probe_undefined(8'h01, 11, 0, 0, 0, "SET_INTERFACE_0_ADDRESS");
    expect_request_error(8'h81, 0, 0, 0, 2, "GET_INTERFACE_0_STATUS_ADDRESS", "9.4.5 Address state");
    expect_request_error(8'h82, 0, 0, 16'h0081, 2, "GET_EP81_STATUS_ADDRESS", "9.4.5 Address state");
    expect_request_error(8'h02, 3, 0, 16'h0081, 0, "SET_EP81_HALT_ADDRESS", "9.4.9 Address state");
    expect_request_error(8'h02, 1, 0, 16'h0081, 0, "CLEAR_EP81_HALT_ADDRESS", "9.4.1 Address state");
    get_configuration(0, "GET_CONFIGURATION_ADDRESS_FINAL");

    // Back to Configured.
    set_configuration(1, "SET_CONFIGURATION_1_FROM_ADDRESS");
    get_configuration(1, "GET_CONFIGURATION_RECONFIGURED");
    hub_control(8'h81, 10, 0, 0, 1, topology.device_address, "GET_INTERFACE_0_RECONFIGURED", '{8'h00});
    read_ep81_halt("GET_EP81_STATUS_RECONFIGURED", halted);
    if (halted) begin
      deviation("GET_EP81_STATUS_RECONFIGURED", "9.4.5 Halt is reset to zero after SetConfiguration()", "Halt=1");
    end
    restore_ep81("RESTORE_EP81_FINAL");

    foreach (deviations[i]) begin
      `uvm_info("USB_HUB_CONFIG", $sformatf("Deviation %0d: %s", i, deviations[i]), UVM_LOW)
    end
    if (strict && deviations.size() != 0) begin
      `uvm_fatal("USB_HUB_CONFIG", $sformatf("%0d configuration-state deviations (see DEVIATION messages)", deviations.size()))
    end
    completed = validated_transfer_count > 0 && stall_checks >= 1;
    `uvm_info("USB_HUB_CONFIG", $sformatf("Hub configuration-state checks complete: transfers=%0d stalls=%0d deviations=%0d",
      validated_transfer_count, stall_checks, deviations.size()), UVM_LOW)
  endtask
endclass
