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

// SetAndTestPortFeature(PORT_L1) and GetPortStatus on a hub downstream port
// (LPM ECN 4.10.3 and LPM errata). SetAndTest returns a one-byte completion code
// (00H Success, 10H NYET, 30H STALL).
class usb_lpm_hub_port_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_lpm_hub_port_host_seq)

  // LPM errata Table 11-16: SET_AND_TEST is bRequest 12. LPM ECN Table 4-7: PORT_L1 = 10.
  localparam byte unsigned SET_AND_TEST = 8'd12;
  localparam bit [15:0] PORT_L1 = 16'd10;

  typedef enum {SET_AND_TEST_L1, GET_PORT_STATUS} port_op_e;
  port_op_e port_op = SET_AND_TEST_L1;
  int unsigned port = 1;
  bit [3:0] lpm_hird;
  bit [6:0] child_address;
  bit remote_wake;
  byte unsigned expected_status;
  // GET_PORT_STATUS result (USB 2.0 11.24.2.7; LPM ECN Tables 4-9 and 4-10: bit 5 is PORT_L1 / C_PORT_L1).
  bit [15:0] port_status;
  bit [15:0] port_change;

  function new(string name = "usb_lpm_hub_port_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    byte unsigned expected[$];

    completed = 0;
    validated_transfer_count = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || port < 1 || port > 2) begin
      `uvm_fatal("USB_LPM_HUB_PORT", "Hub port LPM requests require hub topology, a control endpoint and port 1 or 2")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    case (port_op)
      SET_AND_TEST_L1: begin
        expected.push_back(expected_status);
        hub_control(8'ha3, SET_AND_TEST, PORT_L1, {remote_wake, child_address, lpm_hird, 4'(port)}, 1, topology.device_address,
                    $sformatf("SET_AND_TEST_PORT_L1_P%0d_HIRD%0d", port, lpm_hird), expected);
      end
      GET_PORT_STATUS: begin
        get_port_status(port);
        port_status = {discovered_payload[1], discovered_payload[0]};
        port_change = {discovered_payload[3], discovered_payload[2]};
      end
      default: begin
        `uvm_fatal("USB_LPM_HUB_PORT", "Unknown port operation")
      end
    endcase
    completed = validated_transfer_count > 0;
    if (!completed) begin
      `uvm_fatal("USB_LPM_HUB_PORT", "Hub port operation returned without checked USB traffic")
    end
  endtask
endclass
