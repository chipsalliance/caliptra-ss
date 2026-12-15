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

// USB 2.0 9.4.4 GetInterface() and 9.4.10 SetInterface() to the single-TT hub,
// with the SVT device-framework transfer sequences.
// Table 11-14 (December 2000 errata) defines GET_/SET_INTERFACE as standard only
// for a multiple-TT hub at high speed. For this single-TT hub, checks that
// Chapter 9 defines for any device are required; the rest are observed only.
class usb_hub_interface_host_seq extends usb_hub_get_status_host_seq;
  `uvm_object_utils(usb_hub_interface_host_seq)

  typedef enum {EXPECT_DATA, EXPECT_STALL, EXPECT_DATA_OR_STALL, OBSERVE} expect_e;

  function new(string name = "usb_hub_interface_host_seq");
    super.new(name);
  endfunction

  // A STALL alternative needs a STALL handshake (stalled); a request that is not
  // accepted can also abort without one (for example NAKs until the host gives up).
  protected function void judge(bit accepted, bit stalled, bit [7:0] data, expect_e expect_kind, bit [7:0] expected, string label);
    string outcome;
    outcome = accepted ? "accepted" : stalled ? "STALL" : "aborted without STALL";
    checks++;
    case (expect_kind)
      EXPECT_DATA: begin
        if (!accepted || data !== expected) begin
          failures++;
          `uvm_error("USB_HUB_INTERFACE", $sformatf("%s: expected data %02h, got %s data=%02h", label, expected, outcome, data))
        end
      end
      EXPECT_STALL: begin
        if (accepted || !stalled) begin
          failures++;
          `uvm_error("USB_HUB_INTERFACE", $sformatf("%s: expected STALL, request was %s", label, outcome))
        end
      end
      EXPECT_DATA_OR_STALL: begin
        if ((accepted && data !== expected) || (!accepted && !stalled)) begin
          failures++;
          `uvm_error("USB_HUB_INTERFACE", $sformatf("%s: %s with data %02h, expected data %02h or STALL", label, outcome, data, expected))
        end
      end
      default: begin
      end
    endcase
    `uvm_info("USB_HUB_INTERFACE", $sformatf("%s: %s%s", label, outcome,
      expect_kind == OBSERVE ? " (observed; behavior not defined for a single-TT hub)" : ""), UVM_LOW)
  endfunction

  task get_interface(bit [15:0] interface_number, expect_e expect_kind, string state);
    svt_usb_device_framework_get_interface_transfer_sequence request;
    bit accepted;
    bit stalled;
    int unsigned data;

    request = svt_usb_device_framework_get_interface_transfer_sequence::type_id::create("get_interface");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_index == interface_number;
        }) begin
      `uvm_fatal("USB_HUB_INTERFACE", "Cannot randomize VIP GetInterface")
    end
    arm_stall_recorder();
    request.start(p_sequencer.xfer_sequencer, this);
    stalled = stall_seen();
    if (!svt_config_int_db#(bit)::get(null, "", "get_interface_xfer_status", accepted)) begin
      `uvm_fatal("USB_HUB_INTERFACE", "VIP GetInterface published no status")
    end
    void'(svt_config_int_db#(int unsigned)::get(null, "", "get_interface_data", data));
    judge(accepted, stalled, data[7:0], expect_kind, 8'h00, $sformatf("%s GetInterface(%0d)", state, interface_number));
  endtask

  task set_interface(bit [15:0] interface_number, bit [15:0] alternate, expect_e expect_kind, string state);
    svt_usb_device_framework_set_interface_transfer_sequence request;
    bit accepted;
    bit stalled;

    request = svt_usb_device_framework_set_interface_transfer_sequence::type_id::create("set_interface");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == alternate;
          setup_data_w_index == interface_number;
        }) begin
      `uvm_fatal("USB_HUB_INTERFACE", "Cannot randomize VIP SetInterface")
    end
    arm_stall_recorder();
    request.start(p_sequencer.xfer_sequencer, this);
    stalled = stall_seen();
    if (!svt_config_int_db#(bit)::get(null, "", "set_interface_xfer_status", accepted)) begin
      `uvm_fatal("USB_HUB_INTERFACE", "VIP SetInterface published no status")
    end
    judge(accepted, stalled, 8'h00, expect_kind, 8'h00, $sformatf("%s SetInterface(interface %0d, alternate %0d)", state, interface_number, alternate));
  endtask

  virtual task body();
    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled) begin
      `uvm_fatal("USB_HUB_INTERFACE", "Hub interface checks require the hub topology")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    // Configured state (9.4.4, 9.4.10).
    get_interface(16'd0, EXPECT_DATA, "Configured");
    // Only a default setting: a STALL may be returned (9.4.10).
    set_interface(16'd0, 16'd0, EXPECT_DATA_OR_STALL, "Configured");
    get_interface(16'd0, EXPECT_DATA, "Configured, after SetInterface(0,0)");
    // Alternate setting 1 and interface 1 do not exist: Request Error.
    set_interface(16'd0, 16'd1, EXPECT_STALL, "Configured");
    set_interface(16'd1, 16'd0, EXPECT_STALL, "Configured");
    get_interface(16'd1, EXPECT_STALL, "Configured");
    get_interface(16'd0, EXPECT_DATA, "Configured, after STALLs");

    // Address state: Chapter 9 requires a Request Error; Table 11-14 leaves it undefined here.
    set_configuration(16'd0);
    get_interface(16'd0, OBSERVE, "Address");
    set_interface(16'd0, 16'd0, OBSERVE, "Address");
    set_configuration(16'd1);
    get_interface(16'd0, EXPECT_DATA, "Configured again");

    `uvm_info("USB_HUB_INTERFACE", $sformatf("%0d interface checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub, DEV0 and DEV1 initialization, then the hub interface checks.
class usb_hub_interface_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_interface_seq)

  bit completed;

  function new(string name = "usb_hub_interface_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_interface_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_INTERFACE", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_INTERFACE", "Hub initialization incomplete")
    end
    host = usb_hub_interface_host_seq::type_id::create("hub_interface");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
