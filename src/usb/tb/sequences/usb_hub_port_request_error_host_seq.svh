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
// Port-recipient hub class Request Errors (USB 2.0 11.24.2.2 ClearPortFeature,
// 11.24.2.7 GetPortStatus, 11.24.2.13 SetPortFeature): a request is a Request
// Error (STALL) if wValue is not a Table 11-17 port selector or if wIndex
// names a port that does not exist. The hub has ports 1 and 2; port 0 does
// not exist. After every STALL, GetPortStatus of both real ports must still
// complete with the same status (USB 2.0 8.5.3.4; no side effect).
// The wIndex = 0 cases are logged as deviations; strict = 1 makes them fatal
// (chipsalliance/usb2#177).
class usb_hub_port_request_error_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_port_request_error_host_seq)

  bit strict;
  byte unsigned port_status[2][$];
  string port_zero_deviations;

  function new(string name = "usb_hub_port_request_error_host_seq");
    super.new(name);
  endfunction

  task snapshot_ports(string label);
    for (int unsigned port = 1; port <= 2; port++) begin
      get_port_status(port);
      port_status[port - 1] = discovered_payload;
    end
    `uvm_info("USB_HUB_STATUS", $sformatf("%s: port 1 status %p, port 2 status %p", label, port_status[0], port_status[1]), UVM_LOW)
  endtask

  // Both ports must report exactly the snapshot taken before the error cases.
  task check_ports_unchanged(string label);
    byte unsigned empty[$];

    for (int unsigned port = 1; port <= 2; port++) begin
      hub_control(8'ha3, 0, 0, 16'(port), 4, topology.device_address, $sformatf("%s_PORT%0d", label, port), port_status[port - 1]);
    end
  endtask

  virtual task body();
    bit [15:0] bad_ports[$];
    bit [15:0] bad_selectors[$];

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    snapshot_ports("PORT_STATUS_BEFORE");

    // Ports that do not exist: 3, 4, 255 (and wIndex high byte set for GetPortStatus).
    bad_ports = '{16'd3, 16'd4, 16'd255};
    foreach (bad_ports[i]) begin
      hub_control_stall(8'ha3, 0, 0, bad_ports[i], 4, $sformatf("GET_PORT_STATUS_PORT_%0d", bad_ports[i]));
      hub_control_stall(8'h23, 1, 16, bad_ports[i], 0, $sformatf("CLEAR_C_PORT_CONNECTION_PORT_%0d", bad_ports[i]));
      hub_control_stall(8'h23, 3, 8, bad_ports[i], 0, $sformatf("SET_PORT_POWER_PORT_%0d", bad_ports[i]));
      check_ports_unchanged($sformatf("PORT_STATUS_AFTER_BAD_PORT_%0d", bad_ports[i]));
    end
    hub_control_stall(8'ha3, 0, 0, 16'h0101, 4, "GET_PORT_STATUS_WINDEX_0101");

    // Selectors 5-7, 11-15 and 24-31 are not in Table 11-17.
    bad_selectors = '{16'd5, 16'd7, 16'd11, 16'd15, 16'd24, 16'd31};
    foreach (bad_selectors[i]) begin
      hub_control_stall(8'h23, 1, bad_selectors[i], 1, 0, $sformatf("CLEAR_PORT_FEATURE_SELECTOR_%0d", bad_selectors[i]));
      hub_control_stall(8'h23, 3, bad_selectors[i], 2, 0, $sformatf("SET_PORT_FEATURE_SELECTOR_%0d", bad_selectors[i]));
    end
    hub_control_stall(8'ha3, 0, 1, 1, 4, "GET_PORT_STATUS_NONZERO_WVALUE");
    check_ports_unchanged("PORT_STATUS_AFTER_BAD_SELECTORS");

    begin
      bit stalled;
      string outcome;
      string failures;

      // Port 0 does not exist; a port-recipient request to it is a Request
      // Error. All three are sent so one run reports each outcome.
      run_request(8'ha3, 0, 0, 0, 4, "GET_PORT_STATUS_PORT_0", stalled, outcome);
      if (!stalled) begin
        failures = {failures, " GET_PORT_STATUS_PORT_0: ", outcome, ";"};
      end
      run_request(8'h23, 1, 16, 0, 0, "CLEAR_C_PORT_CONNECTION_PORT_0", stalled, outcome);
      if (!stalled) begin
        failures = {failures, " CLEAR_C_PORT_CONNECTION_PORT_0: ", outcome, ";"};
      end
      run_request(8'h23, 3, 8, 0, 0, "SET_PORT_POWER_PORT_0", stalled, outcome);
      if (!stalled) begin
        failures = {failures, " SET_PORT_POWER_PORT_0: ", outcome, ";"};
      end
      check_ports_unchanged("PORT_STATUS_AFTER_PORT_0");
      if (failures != "") begin
        port_zero_deviations = failures;
        `uvm_info("USB_HUB_STATUS", {"DEVIATION port 0 requests were not STALLed:", failures}, UVM_LOW)
        if (strict) begin
          `uvm_fatal("USB_HUB_STATUS", $sformatf("Port 0 requests were not STALLed:%s", failures))
        end
      end
    end

    completed = validated_transfer_count > 0 && stall_checks > 0;
    `uvm_info("USB_HUB_STATUS", $sformatf("Port request checks complete: transfers=%0d stalls=%0d port0 deviations=%0b",
      validated_transfer_count, stall_checks, port_zero_deviations != ""), UVM_LOW)
  endtask
endclass
