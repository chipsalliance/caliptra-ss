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

// USB 2.0 11.24.2.13 / 11.24.2.7.1.9 SetPortFeature(PORT_TEST) on the hub:
// - "A port PORT_TEST request is only valid to a port that is in the Disabled,
//   Disconnected, or Suspended states. If the port is not in one of these
//   states, the hub must respond with a request error."
// - 11.24.2.13 sequence: suspend every enabled port (SVT SetPortFeature(PORT_SUSPEND)),
//   then SetPortFeature(PORT_TEST) to one port; wPortStatus PORT_TEST (bit 11) = 1.
// The hub stays in test mode at the end (exit needs a hub reset), so this is the last step.
// Known hub deviation usb2#179 (logged; +usb_hub_strict fails).
class usb_hub_port_test_host_seq extends usb_hub_port_indicator_host_seq;
  `uvm_object_utils(usb_hub_port_test_host_seq)

  localparam bit [15:0] PORT_TEST = 16'd21;
  localparam int unsigned TEST = 11;
  localparam byte unsigned TEST_J = 8'h01;

  function new(string name = "usb_hub_port_test_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    bit [15:0] enabled_status;
    bit stalled;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled || !topology.active_devices[0] || !topology.active_devices[1]) begin
      `uvm_fatal("USB_HUB_PORT_TEST", "Port test checks require the hub topology with DEV0 and DEV1 active")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    enabled_status = 16'(1 << CONNECTION) | 16'(1 << ENABLE) | 16'h0100 |
                     (topology.speed == USB_SPEED_HIGH ? 16'(1 << HIGH_SPEED) : 16'h0000);

    expect_port(1, 16'hffff, enabled_status, 16'hffff, 16'h0000, "Enabled before PORT_TEST");
    port_request(8'd3, PORT_TEST, {TEST_J, 8'h01}, stalled);
    checks++;
    if (!stalled) begin
      known_deviation("USB_HUB_PORT_TEST", "usb2#179", "SetPortFeature(PORT_TEST, Test_J) to enabled port 1 accepted, expected STALL");
    end else begin
      `uvm_info("USB_HUB_PORT_TEST", "SetPortFeature(PORT_TEST, Test_J) to enabled port 1: STALL as expected", UVM_LOW)
    end
    expect_port(1, 16'(1 << TEST), 16'h0000, 16'h0000, 16'h0000, "Enabled port 1 not in test mode");

    for (int unsigned port = 1; port <= 2; port++) begin
      set_port_feature(PORT_SUSPEND, port);
      expect_port(port, 16'(1 << SUSPEND), 16'(1 << SUSPEND), 16'h0000, 16'h0000, "Suspended before PORT_TEST");
    end
    port_request(8'd3, PORT_TEST, {TEST_J, 8'h02}, stalled);
    check(!stalled, $sformatf("SetPortFeature(PORT_TEST, Test_J) to suspended port 2 %s", stalled ? "STALLed (expected accepted)" : "accepted"));
    expect_port(2, 16'(1 << TEST), 16'(1 << TEST), 16'h0000, 16'h0000, "PORT_TEST status after SetPortFeature(PORT_TEST)", "usb2#179");

    `uvm_info("USB_HUB_PORT_TEST", $sformatf("%0d port test checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the PORT_TEST checks.
class usb_hub_port_test_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_port_test_seq)

  bit completed;

  function new(string name = "usb_hub_port_test_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_port_test_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_PORT_TEST", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_PORT_TEST", "Hub initialization incomplete")
    end
    host = usb_hub_port_test_host_seq::type_id::create("hub_port_test");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
