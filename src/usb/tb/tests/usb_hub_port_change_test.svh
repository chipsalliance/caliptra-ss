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
// USB 2.0 11.24.2.2, 11.24.2.7.2 and 11.12.4: port change bits on port 2 (DEV1).
//   - DEV1 soft-disconnect (firmware clears DEVCMDSTAT.DCON) sets C_PORT_CONNECTION
//     and clears PORT_CONNECTION/PORT_ENABLE; the status change endpoint reports
//     the port 2 bit. Reconnect sets C_PORT_CONNECTION again.
//   - With C_PORT_CONNECTION and C_PORT_RESET both pending, each ClearPortFeature
//     acknowledges only its own change bit.
//   - Clearing a change bit that is not set is a functional no-operation.

class usb_hub_port_change_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_port_change_host_seq)

  typedef enum {BASELINE, DISCONNECTED, RECONNECTED} step_e;

  localparam byte unsigned HUB_CLASS_OTHER_IN = 8'ha3;
  localparam byte unsigned HUB_CLASS_OTHER_OUT = 8'h23;
  localparam byte unsigned REQ_GET_STATUS = 8'h00;
  localparam byte unsigned REQ_CLEAR_FEATURE = 8'h01;
  localparam byte unsigned REQ_SET_FEATURE = 8'h03;

  localparam bit [15:0] PORT_RESET = 16'd4;
  localparam bit [15:0] C_PORT_CONNECTION = 16'd16;
  localparam bit [15:0] C_PORT_ENABLE = 16'd17;
  localparam bit [15:0] C_PORT_SUSPEND = 16'd18;
  localparam bit [15:0] C_PORT_OVER_CURRENT = 16'd19;
  localparam bit [15:0] C_PORT_RESET = 16'd20;
  localparam int unsigned PORT_RESET_BIT = 4;
  localparam int unsigned C_PORT_RESET_BIT = 20;
  localparam time RESET_POLL_LIMIT = 50ms;

  step_e step = BASELINE;
  int unsigned target_port = 2;
  bit [31:0] connected_status;
  int unsigned error_count;

  function new(string name = "usb_hub_port_change_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_HUB_PORT_CHANGE";
  endfunction

  // GetPortStatus: {wPortChange, wPortStatus}.
  task expect_status(byte unsigned request_type, bit [15:0] index, string label, output bit [31:0] status);
    byte unsigned empty[$];
    hub_control(request_type, REQ_GET_STATUS, 0, index, 4, topology.device_address, label, empty, 1);
    status = {discovered_payload[3], discovered_payload[2], discovered_payload[1], discovered_payload[0]};
  endtask

  // Hub class request without a Data stage that must complete (no STALL).
  task expect_out(byte unsigned request_type, byte unsigned request, bit [15:0] value, bit [15:0] index, bit stall, string label);
    byte unsigned empty[$];
    if (stall) `uvm_fatal(report_id(), {label, ": a STALL expectation is not supported here"})
    hub_control(request_type, request, value, index, 0, topology.device_address, label, empty);
  endtask

  task check_port(bit [31:0] expected, string label);
    bit [31:0] status;

    expect_status(HUB_CLASS_OTHER_IN, 16'(target_port), $sformatf("%s_PORT_%0d_STATUS", label, target_port), status);
    if (status !== expected) begin
      error_count++;
      `uvm_error(report_id(), $sformatf("%s: port %0d status=%08h, expected %08h", label, target_port, status, expected))
    end else begin
      `uvm_info(report_id(), $sformatf("%s: port %0d status=%08h", label, target_port, status), UVM_LOW)
    end
  endtask

  task clear_change(bit [15:0] feature, string label);
    expect_out(HUB_CLASS_OTHER_OUT, REQ_CLEAR_FEATURE, feature, 16'(target_port), 1'b0, label);
  endtask

  virtual task body();
    bit [31:0] status;
    bit [31:0] disconnected;
    realtime deadline;

    completed = 1'b0;
    error_count = 0;
    validated_transfer_count = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null) begin
      `uvm_fatal(report_id(), "Hub port-change sequence requires hub topology and the control endpoint")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1'b1);
    // Disconnected: no connection or enable; power and speed bits as when connected; C_PORT_CONNECTION.
    disconnected = (connected_status & ~32'h0000_0003) | 32'h0001_0000;

    case (step)
      BASELINE: begin
        expect_status(HUB_CLASS_OTHER_IN, 16'(target_port), "BASELINE_PORT_STATUS", connected_status);
        if (connected_status[1:0] !== 2'b11 || connected_status[31:16] !== 16'h0) begin
          `uvm_fatal(report_id(), $sformatf("Port %0d is not connected, enabled and change-free after INIT: %08h", target_port, connected_status))
        end
        // 11.24.2.2: clearing change bits that are not set is a no-op.
        clear_change(C_PORT_ENABLE, "CLEAR_C_PORT_ENABLE_NOT_SET");
        clear_change(C_PORT_SUSPEND, "CLEAR_C_PORT_SUSPEND_NOT_SET");
        clear_change(C_PORT_OVER_CURRENT, "CLEAR_C_PORT_OVER_CURRENT_NOT_SET");
        check_port(connected_status, "AFTER_NOT_SET_CLEARS");
      end
      DISCONNECTED: begin
        check_port(disconnected, "AFTER_DISCONNECT");
        // 11.12.4: the status change endpoint reports the port with a pending change.
        poll_status_change(target_port, "STATUS_CHANGE_AFTER_DISCONNECT");
        clear_change(C_PORT_CONNECTION, "CLEAR_C_PORT_CONNECTION_DISCONNECTED");
        check_port(disconnected & ~32'h0001_0000, "AFTER_CLEAR_DISCONNECT_CHANGE");
      end
      RECONNECTED: begin
        check_port((disconnected & ~32'h0001_0000) | 32'h0001_0001, "AFTER_RECONNECT");
        expect_out(HUB_CLASS_OTHER_OUT, REQ_SET_FEATURE, PORT_RESET, 16'(target_port), 1'b0, "SET_PORT_RESET");
        deadline = $realtime + RESET_POLL_LIMIT;
        do begin
          expect_status(HUB_CLASS_OTHER_IN, 16'(target_port), "RESET_POLL_PORT_STATUS", status);
        end while ((status[PORT_RESET_BIT] !== 1'b0 || status[C_PORT_RESET_BIT] !== 1'b1) && $realtime < deadline);
        // Both C_PORT_CONNECTION and C_PORT_RESET are pending; clear them one at a time.
        check_port(connected_status | 32'h0011_0000, "BOTH_CHANGES_PENDING");
        clear_change(C_PORT_RESET, "CLEAR_C_PORT_RESET_ONLY");
        check_port(connected_status | 32'h0001_0000, "AFTER_CLEAR_C_PORT_RESET");
        clear_change(C_PORT_CONNECTION, "CLEAR_C_PORT_CONNECTION_ONLY");
        check_port(connected_status, "AFTER_CLEAR_C_PORT_CONNECTION");
      end
      default: `uvm_fatal(report_id(), "Unknown port-change step")
    endcase
    completed = validated_transfer_count > 0;
    `uvm_info(report_id(), $sformatf("Port change step %s done: errors=%0d checked_transfers=%0d", step.name(), error_count, validated_transfer_count), UVM_LOW)
  endtask
endclass

class usb_hub_port_change_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_port_change_seq)

  // Covers the DEV1 connect synchronizer and the hub port connect sampling.
  localparam time CONNECT_SETTLE = 20us;

  bit completed;
  int unsigned error_count;
  bit [31:0] connected_status;

  function new(string name = "usb_hub_port_change_seq");
    super.new(name);
  endfunction

  task run_step(usb_hub_port_change_host_seq::step_e step);
    usb_hub_port_change_host_seq host_sequence;

    host_sequence = usb_hub_port_change_host_seq::type_id::create($sformatf("host_%s", step.name()));
    host_sequence.topology = p_sequencer.cfg;
    host_sequence.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host_sequence.step = step;
    host_sequence.connected_status = connected_status;
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_HUB_PORT_CHANGE", $sformatf("Port change step %s did not complete", step.name()))
    end
    connected_status = host_sequence.connected_status;
    error_count += host_sequence.error_count;
  endtask

  // Firmware soft-connect control of DEV1 (DEVCMDSTAT.DCON); DEV_EN stays set.
  task set_dev1_connect(bit connect);
    logic [31:0] command;
    logic [31:0] dcon;

    dcon = ral_field_mask(p_sequencer.reg_model.dev1_csr.DEVCMDSTAT.DCON);
    ral_read32("DEV1_DEVCMDSTAT", p_sequencer.reg_model.dev1_csr.DEVCMDSTAT, command);
    command = connect ? (command | dcon) : (command & ~dcon);
    ral_write32(connect ? "DEV1_CONNECT" : "DEV1_DISCONNECT", p_sequencer.reg_model.dev1_csr.DEVCMDSTAT, command);
    #(CONNECT_SETTLE);
  endtask

  virtual task body();
    completed = 1'b0;
    error_count = 0;
    run_step(usb_hub_port_change_host_seq::BASELINE);
    set_dev1_connect(1'b0);
    run_step(usb_hub_port_change_host_seq::DISCONNECTED);
    set_dev1_connect(1'b1);
    run_step(usb_hub_port_change_host_seq::RECONNECTED);
    completed = 1'b1;
    `uvm_info("USB_HUB_PORT_CHANGE", $sformatf("Port change checks done: errors=%0d", error_count), UVM_LOW)
  endtask
endclass

class usb_hub_port_change_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_port_change_test)

  function new(string name = "usb_hub_port_change_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // The status change endpoint (hub EP1 IN) is polled, as in the EP sweep test.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.hub_status_change_poll = 1'b1;
  endfunction

  // DEV1 on port 2 must be connected and enabled after INIT.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b11, 2'b11);
  endfunction

  task run_phase(uvm_phase phase);
    usb_hub_port_change_seq change_sequence;

    phase.raise_objection(this);
    super.run_phase(phase);
    change_sequence = usb_hub_port_change_seq::type_id::create("change_sequence", this);
    change_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_completed && change_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
