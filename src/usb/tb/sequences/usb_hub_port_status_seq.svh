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

// USB 2.0 11.24.2.7 GetPortStatus on the configured hub (SVT has no class
// GetPortStatus sequence; hub_control and usb_unsupported_request_host_seq):
// - wPortStatus after enumeration: connection, enable, power, speed; suspend,
//   over-current, reset, low-speed, test, indicator and reserved bits zero.
//   wPortChange zero. Disconnected port: power only (speed bits have no meaning).
// - Request Error: wValue not zero.
// - wLength not four: the SETUP-match table never compares wLength (usb2#162,
//   kept by design per USB 2.0 9.3.5). Default: accepted with min(wLength, 4)
//   bytes of port status. +usb_hub_check_wlength: Request Error (11.24.2.7).
class usb_hub_port_status_host_seq extends usb_hub_port_reset_host_seq;
  `uvm_object_utils(usb_hub_port_status_host_seq)

  localparam int unsigned POWER = 8;
  localparam int unsigned WRONG_LENGTHS[5] = '{0, 2, 3, 5, 8};

  function new(string name = "usb_hub_port_status_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    bit [15:0] enabled_status;
    bit check_wlength;
    byte unsigned status_bytes[4];

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0]) begin
      `uvm_fatal("USB_HUB_PORT_STATUS", "Port status checks require the hub topology with DEV0 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    enabled_status = 16'(1 << CONNECTION) | 16'(1 << ENABLE) | 16'(1 << POWER) |
                     (topology.speed == USB_SPEED_HIGH ? 16'(1 << HIGH_SPEED) : 16'h0000);

    for (int unsigned port = 1; port <= 2; port++) begin
      if (topology.active_devices[port - 1]) begin
        expect_port(port, 16'hffff, enabled_status, 16'hffff, 16'h0000, "Enumerated");
      end else begin
        // 11.24.2.7.1.7/11.24.2.7.1.8: speed bits have meaning only when enabled.
        expect_port(port, ~(16'(1 << HIGH_SPEED) | 16'(1 << LOW_SPEED)), 16'(1 << POWER), 16'hffff, 16'h0000, "Disconnected");
      end
    end

    invalid_port(1'b1, 8'd0, 16'h0001, 1, 4, "GetPortStatus wValue 1");
    check_wlength = $test$plusargs("usb_hub_check_wlength");
    status_bytes = '{enabled_status[7:0], enabled_status[15:8], 8'h00, 8'h00};
    foreach (WRONG_LENGTHS[i]) begin
      if (check_wlength) begin
        invalid_port(1'b1, 8'd0, 16'h0000, 1, WRONG_LENGTHS[i], $sformatf("GetPortStatus wLength %0d", WRONG_LENGTHS[i]));
      end else begin
        byte unsigned expected[$];
        for (int unsigned b = 0; b < WRONG_LENGTHS[i] && b < 4; b++) begin
          expected.push_back(status_bytes[b]);
        end
        // run_control_transfer fails the test on a byte count or data mismatch.
        hub_control(8'ha3, 0, 0, 16'd1, 16'(WRONG_LENGTHS[i]), topology.device_address, $sformatf("GetPortStatus wLength %0d", WRONG_LENGTHS[i]), expected);
        checks++;
        `uvm_info("USB_HUB_PORT_STATUS", $sformatf("GetPortStatus wLength %0d: accepted, %0d bytes (USB 2.0 9.3.5)", WRONG_LENGTHS[i], expected.size()), UVM_LOW)
      end
    end
    expect_port(1, 16'hffff, enabled_status, 16'hffff, 16'h0000, "After STALLs");

    `uvm_info("USB_HUB_PORT_STATUS", $sformatf("%0d port status checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the port status checks.
class usb_hub_port_status_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_port_status_seq)

  bit completed;

  function new(string name = "usb_hub_port_status_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_port_status_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_PORT_STATUS", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_PORT_STATUS", "Hub initialization incomplete")
    end
    host = usb_hub_port_status_host_seq::type_id::create("hub_port_status");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
