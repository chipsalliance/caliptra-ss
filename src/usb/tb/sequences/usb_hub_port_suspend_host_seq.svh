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

// Reads DEVCMDSTAT.DSUS (device suspend status) of DEV0 and DEV1 through RAL.
class usb_dev_suspend_status_seq extends usb_base_seq;
  `uvm_object_utils(usb_dev_suspend_status_seq)
  bit dsus[2];

  function new(string name = "usb_dev_suspend_status_seq");
    super.new(name);
  endfunction

  virtual task body();
    logic [31:0] value;
    ral_read32("DEV0_DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, value);
    dsus[0] = (value & ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS)) != 0;
    ral_read32("DEV1_DEVCMDSTAT", p_sequencer.reg_model.dev1_csr.DEVCMDSTAT, value);
    dsus[1] = (value & ral_field_mask(p_sequencer.reg_model.dev1_csr.DEVCMDSTAT.DSUS)) != 0;
  endtask
endclass

// Hub selective suspend and resume of a downstream port, run in phases so the test can
// read the embedded devices' suspend status between them:
// - USB 2.0 11.24.2.7.1.3: PORT_SUSPEND is set only if PORT_ENABLE is set and the hub
//   receives SetPortFeature(PORT_SUSPEND); while set, the hub does not propagate
//   downstream-directed traffic to the port; it is cleared when PORT_ENABLE is cleared.
// - USB 2.0 11.24.2.2: ClearPortFeature(PORT_SUSPEND) causes a host-initiated resume; if the
//   port is not suspended the hub should treat it as a functional no-operation.
// - USB 2.0 11.24.2.7.2.3: C_PORT_SUSPEND is set only when a resume completes
//   (Resuming -> SendEOP, Restart_S -> Transmit).
class usb_hub_port_suspend_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_port_suspend_host_seq)

  typedef enum {PHASE_SUSPEND, PHASE_RESUME, PHASE_DISABLED} phase_e;
  typedef enum {CASE_CLEAR_NOT_SUSPENDED, CASE_SUSPEND, CASE_ISOLATED, CASE_RESUME, CASE_CLEAR_CHANGE,
                CASE_SUSPEND_DISABLED_PORT, CASE_DISABLE_SUSPENDED_PORT} case_e;
  localparam int unsigned PORT_ENABLE_FEATURE = 1;
  localparam int unsigned PORT_SUSPEND_FEATURE = 2;
  localparam int unsigned C_PORT_SUSPEND_FEATURE = 18;

  phase_e phase;
  virtual svt_usb_if mac_if;
  int unsigned failures;
  case_e sampled_case;

  covergroup suspend_cg;
    option.per_instance = 1;
    case_cp: coverpoint sampled_case;
  endgroup

  function new(string name = "usb_hub_port_suspend_host_seq");
    super.new(name);
    suspend_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_SUSPEND";
  endfunction

  function void covered(case_e c);
    sampled_case = c;
    suspend_cg.sample();
  endfunction

  task port_feature(bit set, int unsigned feature, int unsigned port, string label);
    byte unsigned empty[$];
    hub_control(8'h23, set ? 3 : 1, 16'(feature), 16'(port), 0, topology.device_address, label, empty);
  endtask

  // Compare wPortStatus ENABLE (bit 1), SUSPEND (bit 2) and wPortChange C_PORT_SUSPEND (bit 2).
  // A check that hits a filed RTL bug passes known_bug (see usb_known_rtl_bug).
  task check_port(int unsigned port, bit enable, bit suspend, bit c_suspend, string label, string known_bug = "");
    bit [15:0] status;
    bit [15:0] change;
    get_port_status(port);
    status = {discovered_payload[1], discovered_payload[0]};
    change = {discovered_payload[3], discovered_payload[2]};
    if (status[1] !== enable || status[2] !== suspend || change[2] !== c_suspend) begin
      string message;
      message = $sformatf(
        "%s: port %0d wPortStatus=%04h wPortChange=%04h: ENABLE=%0b SUSPEND=%0b C_SUSPEND=%0b, expected %0b %0b %0b",
        label, port, status, change, status[1], status[2], change[2], enable, suspend, c_suspend);
      if (known_bug == "") begin
        failures++;
        `uvm_error("USB_HUB_SUSPEND", message)
      end else if (usb_known_rtl_bug("USB_HUB_SUSPEND", known_bug, message)) begin
        failures++;
      end
    end else begin
      `uvm_info("USB_HUB_SUSPEND", $sformatf("%s: port %0d wPortStatus=%04h wPortChange=%04h as expected",
        label, port, status, change), UVM_LOW)
    end
  endtask

  virtual task body();
    usb_old_address_probe probe;
    completed = 0;
    failures = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || mac_if == null ||
        topology.active_devices !== 2'b11) begin
      `uvm_fatal("USB_HUB_SUSPEND", "Port suspend scenario requires the hub, both children, and the DUT UTMI interface")
    end
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    case (phase)
      PHASE_SUSPEND: begin
        // Resume request to a port that is not suspended: no-op, no C_PORT_SUSPEND.
        check_port(2, 1, 0, 0, "PORT2_BEFORE");
        port_feature(0, PORT_SUSPEND_FEATURE, 2, "CLEAR_PORT_SUSPEND_NOT_SUSPENDED_2");
        // chipsalliance/usb2#169: C_PORT_SUSPEND is set by a resume request to a non-suspended port.
        check_port(2, 1, 0, 0, "PORT2_CLEAR_SUSPEND_NOOP", "chipsalliance/usb2#169");
        port_feature(0, C_PORT_SUSPEND_FEATURE, 2, "CLEAR_C_PORT_SUSPEND_2");
        covered(CASE_CLEAR_NOT_SUSPENDED);
        // Selective suspend of port 1 only.
        port_feature(1, PORT_SUSPEND_FEATURE, 1, "SET_PORT_SUSPEND_1");
        check_port(1, 1, 1, 0, "PORT1_SUSPENDED");
        check_port(2, 1, 0, 0, "PORT2_NOT_SUSPENDED");
        covered(CASE_SUSPEND);
      end
      PHASE_RESUME: begin
        port_feature(0, PORT_SUSPEND_FEATURE, 1, "CLEAR_PORT_SUSPEND_1");
        check_port(1, 1, 0, 1, "PORT1_RESUMED");
        covered(CASE_RESUME);
        port_feature(0, C_PORT_SUSPEND_FEATURE, 1, "CLEAR_C_PORT_SUSPEND_1");
        check_port(1, 1, 0, 0, "PORT1_CHANGE_CLEARED");
        covered(CASE_CLEAR_CHANGE);
      end
      PHASE_DISABLED: begin
        // PORT_SUSPEND cannot be set on a disabled port.
        port_feature(0, PORT_ENABLE_FEATURE, 2, "CLEAR_PORT_ENABLE_2");
        port_feature(1, PORT_SUSPEND_FEATURE, 2, "SET_PORT_SUSPEND_DISABLED_2");
        check_port(2, 0, 0, 0, "PORT2_DISABLED_NOT_SUSPENDED");
        covered(CASE_SUSPEND_DISABLED_PORT);
        // Clearing PORT_ENABLE of a suspended port clears PORT_SUSPEND.
        port_feature(1, PORT_SUSPEND_FEATURE, 1, "SET_PORT_SUSPEND_1_AGAIN");
        check_port(1, 1, 1, 0, "PORT1_SUSPENDED_AGAIN");
        port_feature(0, PORT_ENABLE_FEATURE, 1, "CLEAR_PORT_ENABLE_SUSPENDED_1");
        check_port(1, 0, 0, 0, "PORT1_DISABLED_NOT_SUSPENDED");
        covered(CASE_DISABLE_SUSPENDED_PORT);
        // Re-admit port 1 only; port 2 stays disabled so only DEV0 can own address 0.
        port_index = 0;
        reset_port();
        check_port(1, 1, 0, 0, "PORT1_READMITTED");
        check_port(2, 0, 0, 0, "PORT2_STILL_DISABLED");
        // Last: no downstream traffic to a suspended port. After re-admission DEV0 is
        // at address 0; it must not answer while port 1 is suspended.
        port_feature(1, PORT_SUSPEND_FEATURE, 1, "SET_PORT_SUSPEND_1_FOR_ISOLATION");
        check_port(1, 1, 1, 0, "PORT1_SUSPENDED_FOR_ISOLATION");
        `uvm_info("USB_HUB_SUSPEND", $sformatf("Checks before isolation probe: failures=%0d", failures), UVM_LOW)
        probe = usb_old_address_probe::type_id::create("suspended_probe");
        // chipsalliance/usb2#182: the device on a suspended port still answers host packets.
        probe.run(p_sequencer, mac_if, 0, topology.speed == USB_SPEED_FULL ? svt_usb_types::FS : svt_usb_types::HS, this, null,
                  "chipsalliance/usb2#182");
        covered(CASE_ISOLATED);
        `uvm_info("USB_HUB_SUSPEND", $sformatf("Port suspend scenario coverage=%0.1f%%", suspend_cg.get_inst_coverage()), UVM_LOW)
      end
    endcase
    `uvm_info("USB_HUB_SUSPEND", $sformatf("Phase %s complete: failures=%0d", phase.name(), failures), UVM_LOW)
    completed = 1;
  endtask
endclass
