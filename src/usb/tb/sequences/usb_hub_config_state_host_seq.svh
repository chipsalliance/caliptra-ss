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
//   - USB 2.0 9.4.5 and 9.4.9 make GetStatus(interface), GetStatus(EP 0x81) and
//     Set/ClearFeature(ENDPOINT_HALT, 0x81) Request Errors here. The usb2 uArch
//     (Standard Control Request to Hub EP0, chipsalliance/usb2#185) documents
//     that the hub completes them; the test checks the documented behavior:
//     GetStatus(interface 0) = 0000h, SetFeature(ENDPOINT_HALT, 0x81) sets Halt,
//     and ClearFeature(ENDPOINT_HALT, 0x81) clears it.
//   GetInterface / SetInterface responses are only logged: Table 11-14 (as changed
//   by the December 2000 errata) defines them as Standard only for a multiple-TT
//   hub at high speed; this hub is single TT (bDeviceProtocol 1 or 0).
//   Back to Configured: SetConfiguration(1), GetConfiguration = 1, EP 0x81 not halted.
// The hub must accept each request that is valid.
class usb_hub_config_state_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_config_state_host_seq)

  byte unsigned self_powered_status = byte'(!$test$plusargs("usb_bus_powered"));

  function new(string name = "usb_hub_config_state_host_seq");
    super.new(name);
  endfunction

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

  // Leave EP 0x81 not halted, whatever an earlier failed check left.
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
      `uvm_error("USB_HUB_CONFIG", "GET_EP81_STATUS_AFTER_SET_CONFIGURATION: 9.4.5 Halt is reset to zero after SetConfiguration(); observed Halt=1")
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
    // Documented hub behavior in the Address state (chipsalliance/usb2#185).
    hub_control(8'h81, 0, 0, 0, 2, topology.device_address, "GET_INTERFACE_0_STATUS_ADDRESS", zero_status);
    hub_control(8'h82, 0, 0, 16'h0081, 2, topology.device_address, "GET_EP81_STATUS_ADDRESS", zero_status);
    hub_control(8'h02, 3, 0, 16'h0081, 0, topology.device_address, "SET_EP81_HALT_ADDRESS", empty);
    read_ep81_halt("GET_EP81_STATUS_ADDRESS_AFTER_SET_HALT", halted);
    // usb2 uArch: the handler does not use the configuration state for standard
    // requests, and SET_FEATURE(Endpoint) sets the endpoint STALL.
    if (!halted) begin
      `uvm_error("USB_HUB_CONFIG", "SET_EP81_HALT_ADDRESS: SetFeature(ENDPOINT_HALT, 0x81) completed but did not set Halt")
    end
    hub_control(8'h02, 1, 0, 16'h0081, 0, topology.device_address, "CLEAR_EP81_HALT_ADDRESS", empty);
    hub_control(8'h82, 0, 0, 16'h0081, 2, topology.device_address, "GET_EP81_STATUS_ADDRESS_AFTER_CLEAR_HALT", zero_status);
    get_configuration(0, "GET_CONFIGURATION_ADDRESS_FINAL");

    // Back to Configured.
    set_configuration(1, "SET_CONFIGURATION_1_FROM_ADDRESS");
    get_configuration(1, "GET_CONFIGURATION_RECONFIGURED");
    hub_control(8'h81, 10, 0, 0, 1, topology.device_address, "GET_INTERFACE_0_RECONFIGURED", '{8'h00});
    read_ep81_halt("GET_EP81_STATUS_RECONFIGURED", halted);
    if (halted) begin
      `uvm_error("USB_HUB_CONFIG", "GET_EP81_STATUS_RECONFIGURED: 9.4.5 Halt is reset to zero after SetConfiguration(); observed Halt=1")
    end
    restore_ep81("RESTORE_EP81_FINAL");

    completed = validated_transfer_count > 0 && stall_checks >= 1;
    `uvm_info("USB_HUB_CONFIG", $sformatf("Hub configuration-state checks complete: transfers=%0d stalls=%0d",
      validated_transfer_count, stall_checks), UVM_LOW)
  endtask
endclass
