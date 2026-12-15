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
// Standard GetStatus / DEVICE_REMOTE_WAKEUP on the configured hub (USB 2.0
// 9.4.1, 9.4.5, 9.4.9; Figures 9-4, 9-5, 9-6; Table 9-6):
//   - GetStatus(device): D0 Self Powered follows the USB_self_powered pin
//     (1 unless +usb_bus_powered is set), D1 Remote Wakeup defaults to 0.
//   - SetFeature / ClearFeature(DEVICE_REMOTE_WAKEUP) set and clear D1; repeating
//     either request has no further effect.
//   - ClearFeature of a device feature that cannot be cleared (TEST_MODE) or
//     does not exist is a Request Error.
//   - GetStatus(interface 0) and GetStatus(endpoints 0x00, 0x80, 0x81) return
//     zero; an interface or endpoint that does not exist is a Request Error.
//   - Remote Wakeup "is reset to zero when the device is reset": set it, apply
//     a native upstream bus reset, re-enumerate the hub, and require D1 = 0.
class usb_hub_device_status_host_seq extends usb_hub_status_feature_host_seq;
  `uvm_object_utils(usb_hub_device_status_host_seq)

  // USB 2.0 9.4.5: a HS device detects reset only after T_SUSPEND_DET_HS +
  // chirp; use the same 1 ms HS reset as usb_address_randomization_host_seq.
  localparam time HS_UPSTREAM_RESET = 1ms;

  bit self_powered = !$test$plusargs("usb_bus_powered");

  function new(string name = "usb_hub_device_status_host_seq");
    super.new(name);
  endfunction

  task get_device_status(bit remote_wakeup, string label);
    byte unsigned expected[$];

    expected = '{byte'({6'b0, remote_wakeup, self_powered}), 8'h00};
    hub_control(8'h80, 0, 0, 0, 2, topology.device_address, label, expected);
  endtask

  // Native VIP upstream bus reset, then re-enumerate and configure the hub.
  task reset_and_enumerate_hub();
    svt_usb_link_service_usb20_reset_sequence reset_sequence;
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_configuration next_cfg;
    real saved_tdrst;
    bit reset_completed;
    int unsigned transfers;

    saved_tdrst = usb_cfg.tdrst;
    if (topology.speed == USB_SPEED_HIGH && usb_cfg.tdrst * 1ps < HS_UPSTREAM_RESET) begin
      if (!$cast(next_cfg, usb_cfg.clone())) begin
        `uvm_fatal("USB_HUB_STATUS", "Cannot clone host configuration for HS reset")
      end
      next_cfg.tdrst = HS_UPSTREAM_RESET / 1ps;
      next_cfg.tdrst_longint = longint'(next_cfg.tdrst);
      host_agent.reconfigure(next_cfg);
      usb_cfg = next_cfg;
    end
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("reset_sof_off");
    sof_off.start(p_sequencer.prot_service_sequencer);
    reset_sequence = svt_usb_link_service_usb20_reset_sequence::type_id::create("hub_upstream_reset");
    `uvm_info("USB_HUB_STATUS", "Starting native upstream bus reset", UVM_LOW)
    fork
      begin
        fork
          begin
            fork
              begin
                host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
              end
              begin
                reset_sequence.start(p_sequencer.link_service_sequencer);
                host_agent.link.NOTIFY_PROTOCOL_RESET_COMPLETED.wait_trigger();
              end
            join_any
            reset_completed = 1;
          end
          begin
            #(topology.link_timeout + usb_cfg.tdrst * 1ps);
          end
        join_any
        disable fork;
      end
    join
    if (!reset_completed) begin
      `uvm_fatal("USB_HUB_STATUS", "Native upstream reset timed out")
    end
    if (usb_cfg.tdrst != saved_tdrst) begin
      if (!$cast(next_cfg, usb_cfg.clone())) begin
        `uvm_fatal("USB_HUB_STATUS", "Cannot clone host configuration to restore reset duration")
      end
      next_cfg.tdrst = saved_tdrst;
      next_cfg.tdrst_longint = longint'(saved_tdrst);
      host_agent.reconfigure(next_cfg);
      usb_cfg = next_cfg;
    end
    set_slot_address(0, 0);
    for (int unsigned i = 0; i < 2; i++) begin
      set_slot_address(i + 1, topology.init_parked_address(i));
    end
    resolve_host_context(1);
    #(usb_cfg.trstrcy * 1ps);
    // enumerate_hub() waits for ENABLED, restarts SOFs and checks its own 10 transfers.
    transfers = validated_transfer_count;
    validated_transfer_count = 0;
    enumerate_hub();
    validated_transfer_count += transfers;
  endtask

  virtual task body();
    byte unsigned zero_status[$];
    byte unsigned empty[$];

    completed = 0;
    stall_checks = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    zero_status = '{8'h00, 8'h00};

    get_device_status(1'b0, "GET_DEVICE_STATUS_DEFAULT");
    hub_control(8'h00, 3, 1, 0, 0, topology.device_address, "SET_DEVICE_REMOTE_WAKEUP", empty);
    get_device_status(1'b1, "GET_DEVICE_STATUS_RW_SET");
    hub_control(8'h00, 3, 1, 0, 0, topology.device_address, "SET_DEVICE_REMOTE_WAKEUP_AGAIN", empty);
    get_device_status(1'b1, "GET_DEVICE_STATUS_RW_SET_AGAIN");
    hub_control(8'h00, 1, 1, 0, 0, topology.device_address, "CLEAR_DEVICE_REMOTE_WAKEUP", empty);
    get_device_status(1'b0, "GET_DEVICE_STATUS_RW_CLEAR");
    hub_control(8'h00, 1, 1, 0, 0, topology.device_address, "CLEAR_DEVICE_REMOTE_WAKEUP_AGAIN", empty);
    get_device_status(1'b0, "GET_DEVICE_STATUS_RW_CLEAR_AGAIN");

    // Table 9-6: TEST_MODE (2) cannot be cleared; 0 is an endpoint selector; 3 is undefined.
    hub_control_stall(8'h00, 1, 2, 0, 0, "CLEAR_DEVICE_FEATURE_TEST_MODE");
    hub_control_stall(8'h00, 1, 0, 0, 0, "CLEAR_DEVICE_FEATURE_SELECTOR_0");
    hub_control_stall(8'h00, 1, 3, 0, 0, "CLEAR_DEVICE_FEATURE_SELECTOR_3");
    get_device_status(1'b0, "GET_DEVICE_STATUS_AFTER_BAD_CLEAR");

    hub_control(8'h81, 0, 0, 0, 2, topology.device_address, "GET_INTERFACE_0_STATUS", zero_status);
    hub_control_stall(8'h81, 0, 0, 1, 2, "GET_INTERFACE_1_STATUS");
    hub_control(8'h82, 0, 0, 16'h0000, 2, topology.device_address, "GET_ENDPOINT_00_STATUS", zero_status);
    hub_control(8'h82, 0, 0, 16'h0080, 2, topology.device_address, "GET_ENDPOINT_80_STATUS", zero_status);
    hub_control(8'h82, 0, 0, 16'h0081, 2, topology.device_address, "GET_ENDPOINT_81_STATUS", zero_status);
    hub_control_stall(8'h82, 0, 0, 16'h0001, 2, "GET_ENDPOINT_01_STATUS");
    hub_control_stall(8'h82, 0, 0, 16'h0082, 2, "GET_ENDPOINT_82_STATUS");

    // 9.4.5: Remote Wakeup is reset to zero when the device is reset.
    hub_control(8'h00, 3, 1, 0, 0, topology.device_address, "SET_DEVICE_REMOTE_WAKEUP_BEFORE_RESET", empty);
    get_device_status(1'b1, "GET_DEVICE_STATUS_BEFORE_RESET");
    reset_and_enumerate_hub();
    get_device_status(1'b0, "GET_DEVICE_STATUS_AFTER_RESET");

    completed = validated_transfer_count > 0 && stall_checks == 6;
    `uvm_info("USB_HUB_STATUS", $sformatf("Hub device status checks complete: transfers=%0d stalls=%0d", validated_transfer_count, stall_checks), UVM_LOW)
  endtask
endclass
