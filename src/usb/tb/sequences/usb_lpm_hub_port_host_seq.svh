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

// Downstream-port L1 through the hub (LPM ECN 4.10.3 and LPM errata):
// SetAndTestPortFeature(PORT_L1) returns a one-byte completion code
// (00H Success, 10H NYET, 30H STALL). ClearPortFeature(PORT_L1) exits L1.
class usb_lpm_hub_port_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_lpm_hub_port_host_seq)

  // LPM errata Table 11-16: SET_AND_TEST is bRequest 12. LPM ECN Table 4-7: PORT_L1 = 10, C_PORT_L1 = 23.
  localparam byte unsigned SET_AND_TEST = 8'd12;
  localparam bit [15:0] PORT_L1 = 16'd10;
  localparam bit [15:0] C_PORT_L1 = 16'd23;
  // USB 2.0 Table 11-17.
  localparam bit [15:0] PORT_ENABLE = 16'd1;

  typedef enum {SET_AND_TEST_L1, CLEAR_PORT_L1, CLEAR_C_PORT_L1, DISABLE_PORT, GET_PORT_STATUS} port_op_e;
  port_op_e port_op = SET_AND_TEST_L1;
  int unsigned port = 1;
  bit [3:0] lpm_hird;
  bit [6:0] child_address;
  bit remote_wake;
  byte unsigned expected_status;
  // 0: SET_AND_TEST_L1 does not compare the completion code; it is returned in observed_status.
  bit check_status = 1'b1;
  byte unsigned observed_status;
  // GET_PORT_STATUS result (USB 2.0 11.24.2.7; LPM ECN Tables 4-9 and 4-10: bit 5 is PORT_L1 / C_PORT_L1).
  bit [15:0] port_status;
  bit [15:0] port_change;
  // CLEAR_PORT_L1 also clears C_PORT_L1 unless this is 0 (leaves a hub status change pending).
  bit clear_change = 1'b1;
  // CLEAR_PORT_L1 wIndex[7:4] (LPM ECN Table 4-8: same HIRD as the SetAndTest).
  bit [3:0] clear_hird;

  function new(string name = "usb_lpm_hub_port_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    byte unsigned expected[$];
    byte unsigned empty[$];

    completed = 0;
    validated_transfer_count = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || port < 1 || port > 2) begin
      `uvm_fatal("USB_LPM_HUB_PORT", "Hub port L1 requires hub topology, a control endpoint and port 1 or 2")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    case (port_op)
      SET_AND_TEST_L1: begin
        if (check_status) begin
          expected.push_back(expected_status);
        end
        hub_control(8'ha3, SET_AND_TEST, PORT_L1, {remote_wake, child_address, lpm_hird, 4'(port)}, 1, topology.device_address,
                    $sformatf("SET_AND_TEST_PORT_L1_P%0d_HIRD%0d", port, lpm_hird), expected, !check_status);
        if (!check_status) begin
          observed_status = discovered_payload[0];
        end
      end
      CLEAR_PORT_L1: begin
        hub_control(8'h23, 1, PORT_L1, {8'h00, clear_hird, 4'(port)}, 0, topology.device_address, $sformatf("CLEAR_PORT_L1_P%0d_HIRD%0d", port, clear_hird), empty);
        if (clear_change) begin
          hub_control(8'h23, 1, C_PORT_L1, 16'(port), 0, topology.device_address, $sformatf("CLEAR_C_PORT_L1_P%0d", port), empty);
        end
      end
      DISABLE_PORT: begin
        hub_control(8'h23, 1, PORT_ENABLE, 16'(port), 0, topology.device_address, $sformatf("CLEAR_PORT_ENABLE_P%0d", port), empty);
      end
      GET_PORT_STATUS: begin
        get_port_status(port);
        port_status = {discovered_payload[1], discovered_payload[0]};
        port_change = {discovered_payload[3], discovered_payload[2]};
      end
      CLEAR_C_PORT_L1: begin
        hub_control(8'h23, 1, C_PORT_L1, 16'(port), 0, topology.device_address, $sformatf("CLEAR_C_PORT_L1_P%0d", port), empty);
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
