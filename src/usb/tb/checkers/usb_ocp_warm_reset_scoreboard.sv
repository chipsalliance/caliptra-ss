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

class usb_ocp_warm_reset_scoreboard extends usb_ocp_scoreboard;
  `uvm_component_utils(usb_ocp_warm_reset_scoreboard)
  // OCP Recovery 1.1 9.2: UUID occupies bytes2..17; bytes18..23 are padding.
  localparam int UUID_BYTES = 16;
  usb_ocp_warm_reset_control control;
  usb_reg_model reg_model;
  int unsigned reset_epochs;
  longint unsigned cancelled_events;
  longint unsigned cancelled_unverified_bytes;
  longint unsigned cancelled_completed_axi;
  usb_ocp_protocol_stall_model identity_model;
  usb_ocp_event reset_token;
  bit reset_context_initialized;
  bit reset_packets_cancelled;

  function new(string name = "usb_ocp_warm_reset_scoreboard", uvm_component parent = null);
    super.new(name,parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    identity_model = usb_ocp_protocol_stall_model::type_id::create("identity_evidence");
    if (!uvm_config_db#(usb_ocp_warm_reset_control)::get(this,"","warm_reset_control",control))
      `uvm_fatal("OCP_WARM_RESET", "Reset scoreboard has no owning campaign")
  endfunction

  virtual function void ocp_check_event_before(usb_ocp_event item);
    super.ocp_check_event_before(item);
    if (item.kind == usb_ocp_event::AXI_COMPLETED &&
        model.recovery_register.exists(item.axi_address))
      identity_model.ocp_capture_axi(item,model.recovery_register[item.axi_address]);
  endfunction

  virtual function void ocp_check_control(int device);
    usb_ocp_base_control c;
    c = model.control[device];
    if (device == 1 && c.setup[0] === 8'ha1) begin
      case (c.setup[2])
        OCP_CMD_DEVICE_ID: begin
          identity_model.ocp_check_identity(c.data);
          if (c.data[OCP_OFF_DID_DESC_TYPE] !== OCP_DEVICE_ID_UUID ||
              c.data[OCP_OFF_DID_VENDOR_STRING_LEN] !== 0)
            `uvm_fatal("OCP_WARM_RESET", "Firmware-programmed UUID format is invalid")
          for (int i = OCP_OFF_DID_ID_START+UUID_BYTES; i < OCP_SPEC_MIN_LEN_DEVICE_ID; i++)
            if (c.data[i] !== 0)
              `uvm_fatal("OCP_WARM_RESET", "DEVICE_ID UUID padding is nonzero")
          return;
        end
        OCP_CMD_HW_STATUS: begin
          // OCP Recovery 1.1 9.2: four fixed bytes, reserved flags and
          // an optional vendor extension whose length is reported in byte3.
          if (c.data.size() < OCP_SPEC_MIN_LEN_HW_STATUS ||
              c.data.size() > OCP_SPEC_MAX_LEN_HW_STATUS ||
              $isunknown(c.data[OCP_OFF_HW_VENDOR_LEN]) ||
              c.data[OCP_OFF_HW_VENDOR_LEN] > OCP_HW_STATUS_VENDOR_LEN_MAX ||
              c.data.size() != OCP_SPEC_MIN_LEN_HW_STATUS+c.data[OCP_OFF_HW_VENDOR_LEN] ||
              $isunknown(c.data[OCP_OFF_HW_DEV_STATUS]) ||
              (c.data[OCP_OFF_HW_DEV_STATUS] & OCP_HW_STATUS_RESERVED_MASK) !== 0)
            `uvm_fatal("OCP_WARM_RESET", "Malformed HW_STATUS discovery response")
          return;
        end
      endcase
    end
    super.ocp_check_control(device);
  endfunction

  virtual function bit ocp_check_event_admitted(usb_ocp_event item);
    bit incoming;
    if (!control.asserted || item.order < control.reset_order) return 1;
    if (item.kind == usb_ocp_event::AXI_COMPLETED)
      `uvm_fatal("OCP_WARM_RESET", "Uncancelled AXI completion after global reset")
    if (item.kind == usb_ocp_event::USB_TRANSFER) begin
      if (item.transfer_ok) begin
        if (reset_packets_cancelled && control.active_transfer != null &&
            item.vendor_instance == control.active_transfer.get_inst_id())
          `uvm_fatal("OCP_WARM_RESET", "Successful transfer lost its reset-boundary packet evidence")
        return 1;
      end
      if (!control.ocp_check_interrupted(item))
        `uvm_fatal("OCP_WARM_RESET", "Unrelated aborted transfer at reset boundary")
    end else if (item.kind == usb_ocp_event::USB_PACKET) begin
      if (item.pid == svt_usb_packet::SOF) return 1;
      if (!reset_context_initialized) begin
        reset_token = model.token;
        reset_context_initialized = 1;
      end
      if (control.active_transfer == null || item.packet_valid !== 1)
        `uvm_fatal("OCP_WARM_RESET", "Unowned or invalid packet after global reset")
      if (item.pid inside {svt_usb_packet::SETUP,svt_usb_packet::IN,
                           svt_usb_packet::OUT,svt_usb_packet::PING}) begin
        if (item.host_tx !== 1 || item.pid == svt_usb_packet::SETUP ||
            item.address !== control.active_transfer.device_address || item.endpoint !== 0)
          `uvm_fatal("OCP_WARM_RESET", "Unrelated token after global reset")
        reset_token = item;
      end else begin
        if (reset_token == null ||
            reset_token.order < control.active_start_order ||
            reset_token.address !== control.active_transfer.device_address ||
            reset_token.endpoint !== 0)
          `uvm_fatal("OCP_WARM_RESET", "Reset-tail packet lacks an owned EP0 token")
        incoming = reset_token.pid == svt_usb_packet::IN;
        if (item.pid inside {svt_usb_packet::DATA0,svt_usb_packet::DATA1}) begin
          if (item.host_tx === incoming)
            `uvm_fatal("OCP_WARM_RESET", "Reset-tail DATA has the wrong direction")
        end else if (item.pid inside {svt_usb_packet::ACK,svt_usb_packet::NAK,
                                     svt_usb_packet::NYET,svt_usb_packet::STALL}) begin
          // USB 2.0 8.4.5/8.5.1: ACK's sender depends on the token;
          // NAK/STALL are device responses and nonsplit NYET is OUT-only.
          if ((item.pid == svt_usb_packet::ACK && item.host_tx !== incoming) ||
              (item.pid != svt_usb_packet::ACK && item.host_tx !== 0) ||
              (item.pid == svt_usb_packet::NYET && reset_token.pid != svt_usb_packet::OUT))
            `uvm_fatal("OCP_WARM_RESET", "Reset-tail handshake has the wrong direction or token kind")
          reset_token = null;
        end else
          `uvm_fatal("OCP_WARM_RESET", "Unexpected packet kind after global reset")
      end
      if (item.host_tx === 0 &&
          item.pid inside {svt_usb_packet::DATA0,svt_usb_packet::DATA1,
                           svt_usb_packet::ACK,svt_usb_packet::NAK,
                           svt_usb_packet::NYET,svt_usb_packet::STALL})
        control.route_tails.push_back(item);
      reset_packets_cancelled = 1;
    end else
      `uvm_fatal("OCP_WARM_RESET", "Unexpected event after global reset")
    cancelled_events++;
    return 0;
  endfunction

  function void ocp_archive_reset_epoch();
    usb_ocp_predictor fresh;
    if (!control.asserted || !control.released || busy ||
        !observer.ocp_check_drained())
      `uvm_fatal("OCP_WARM_RESET", "Reset epoch archived before native work retired")
    control.ocp_check_reset_reports();
    cancelled_unverified_bytes += model.fifo_expected.size()+model.fifo_actual.size();
    cancelled_completed_axi += deferred_axi.size();
    `uvm_info("OCP_WARM_RESET_LEDGER", $sformatf(
      "round=%0d compared=%0d unverified_expected=%0d unverified_actual=%0d deferred_axi=%0d cancelled_events=%0d",
      control.round,model.compared_bytes,model.fifo_expected.size(),
      model.fifo_actual.size(),deferred_axi.size(),cancelled_events),UVM_NONE)
    // Neither partial DMA data nor unread FIFO bytes receive comparison credit.
    fresh = usb_ocp_predictor::type_id::create("warm_reset_epoch");
    if (reg_model == null) `uvm_fatal("OCP_WARM_RESET", "Missing reset epoch address map")
    fresh.ocp_configure_map(reg_model);
    model = fresh;
    identity_model = usb_ocp_protocol_stall_model::type_id::create("identity_evidence");
    reset_token = null;
    reset_context_initialized = 0;
    reset_packets_cancelled = 0;
    deferred_axi.delete();
    deferred_transfer_aborts.delete();
    reset_epochs++;
  endfunction
endclass
