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

class usb_ocp_unsupported_parameter_mcu_seq extends usb_ocp_base_mcu_seq;
  `uvm_object_utils(usb_ocp_unsupported_parameter_mcu_seq)
  localparam logic [7:0] RESET_PARTIAL_ACK_MASK = 8'h86;
  usb_ocp_unsupported_parameter_model parameter_model;

  function new(string name = "usb_ocp_unsupported_parameter_mcu_seq");
    super.new(name);
  endfunction

  task ocp_read_parameter_register(string name, output logic [31:0] data);
    ral_read32(name,p_sequencer.reg_model.combo.recovery.get_reg_by_name(name),data);
  endtask

  task ocp_write_parameter_register(string name, logic [31:0] data);
    ral_write32(name,p_sequencer.reg_model.combo.recovery.get_reg_by_name(name),data);
  endtask

  task ocp_do_check_parameter_services();
    logic [31:0] word;
    logic [31:0] actual;
    string name;
    while (!ocp_cfg.stop_requested) begin
      fork
        begin
          fork
            wait (parameter_model.service_requested);
            wait (ocp_cfg.stop_requested);
          join_any
          disable fork;
        end
      join
      if (ocp_cfg.stop_requested) return;
      case (parameter_model.service_operation)
        1: begin
          if (parameter_model.case_open)
            `uvm_fatal("OCP_PARAMETER_CAP", "MCU advertisement overlaps a scalar case")
          ocp_read_parameter_register("PROT_CAP_2",word);
          word[(OCP_OFF_PC_AGENT_CAPS_LO%4)*8+:16] = parameter_model.advertised_caps;
          ocp_write_parameter_register("PROT_CAP_2",word);
          ocp_read_parameter_register("PROT_CAP_2",actual);
          if (actual !== word)
            `uvm_fatal("OCP_PARAMETER_PREREQ", "MCU PROT_CAP capability write/readback failed")
          ocp_read_parameter_register("PROT_CAP_3",word);
          word[(OCP_OFF_PC_CMS_COUNT%4)*8+:8] = parameter_model.advertised_count;
          ocp_write_parameter_register("PROT_CAP_3",word);
          ocp_read_parameter_register("PROT_CAP_3",actual);
          if (actual !== word)
            `uvm_fatal("OCP_PARAMETER_PREREQ", "MCU PROT_CAP count write/readback failed")
        end
        2: begin
          if (!parameter_model.case_open || !parameter_model.native_checked)
            `uvm_fatal("OCP_PARAMETER_SNAPSHOT", "MCU snapshot precedes native scalar retirement")
          name = parameter_model.setup[2] == OCP_CMD_RECOVERY_CTRL ?
            "RECOVERY_CTRL" : "DEVICE_RESET";
          // Independent complete writable field readback, then repeated
          // non-destructive EXT DEVICE_STATUS reads. Never USB-clear the
          // protocol error on behalf of the Recovery Agent (OCP 1.1 9.1).
          repeat (2) begin
            ocp_read_parameter_register(name,actual);
            ocp_read_parameter_register("DEVICE_STATUS_0",actual);
            #($urandom_range(1,4)*1us);
          end
        end
        3: begin
          if (parameter_model.case_open)
            `uvm_fatal("OCP_PARAMETER_RECOVERY", "Firmware neutralization precedes scalar retention checks")
          // Firmware policy intentionally executes no reset/activation.
          // Explicitly initialize before the sweep; final neutralization
          // clears retained controls only AFTER their independent checks.
          ocp_write_parameter_register("DEVICE_RESET",OCP_EXT_RESET_W1C);
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[OCP_SPEC_LEN_DEVICE_RESET*8-1:0] !== 0)
            `uvm_fatal("OCP_PARAMETER_PREREQ", "Firmware RESET neutralization did not complete")
          ocp_write_parameter_register("RECOVERY_CTRL",OCP_EXT_ACTIVATE_W1C);
          ocp_read_parameter_register("RECOVERY_CTRL",actual);
          if (actual[OCP_SPEC_LEN_RECOVERY_CTRL*8-1:0] !== 0)
            `uvm_fatal("OCP_PARAMETER_PREREQ", "Firmware RECOVERY_CTRL neutralization did not complete")
        end
        4: begin
          // Host has completed the supported reset-device case. Leave its
          // request pending while changing both RW neighbors over actual AXI.
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (parameter_model.case_open || actual[23:0] !== 24'h000001)
            `uvm_fatal("OCP_RESET_W1C", "Missing USB-set device reset request")
          ocp_write_parameter_register("DEVICE_RESET",32'h0001_0f00);
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== 24'h010f01)
            `uvm_fatal("OCP_RESET_W1C", "AXI zero mask lost RESET_CTRL or failed to update RW neighbors")
          ocp_write_parameter_register("DEVICE_RESET",32'h0001_0f02);
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== 24'h010f01)
            `uvm_fatal("OCP_RESET_W1C", "Disjoint AXI mask set or cleared a reset bit")
          ocp_write_parameter_register("DEVICE_RESET",32'h0001_0f01);
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== 24'h010f00)
            `uvm_fatal("OCP_RESET_W1C", "Matching AXI acknowledgment failed or disturbed RW neighbors")
          ocp_write_parameter_register("DEVICE_RESET",32'h0001_0fff);
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== 24'h010f00)
            `uvm_fatal("OCP_RESET_W1C", "AXI write set an empty reset request")
          `uvm_info("OCP_RESET_W1C", "USB-set request and AXI acknowledgment matrix checked",UVM_LOW)
        end
        usb_ocp_unsupported_parameter_model::RESET_PARTIAL_ACK_SERVICE: begin
          logic [7:0] selector;
          logic [7:0] remaining_reset;
          selector = usb_ocp_unsupported_parameter_model::RESERVED_RESET_PARTIAL_ACK_SELECTOR;
          remaining_reset = selector & ~RESET_PARTIAL_ACK_MASK;
          // The negative USB case has finished its STALL, retention and read-clear checks.
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (parameter_model.case_open || actual[23:0] !== {16'h0000,selector})
            `uvm_fatal("OCP_RESET_PARTIAL_ACK", "Rejected multi-bit RESET_CTRL value was not retained")
          ocp_write_parameter_register("DEVICE_RESET",{24'h000000,RESET_PARTIAL_ACK_MASK});
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== {16'h0000,remaining_reset})
            `uvm_fatal("OCP_RESET_PARTIAL_ACK", "Partial W1C did not preserve the remaining RESET_CTRL bits and RW neighbors")
          ocp_write_parameter_register("DEVICE_RESET",{24'h000000,remaining_reset});
          ocp_read_parameter_register("DEVICE_RESET",actual);
          if (actual[23:0] !== 24'h000000)
            `uvm_fatal("OCP_RESET_PARTIAL_ACK", "Final W1C did not clear RESET_CTRL")
          `uvm_info("OCP_RESET_PARTIAL_ACK", $sformatf(
            "Rejected RESET_CTRL=0x%02h retained, partially cleared to 0x%02h, then fully cleared",
            selector,remaining_reset),UVM_LOW)
        end
        default: `uvm_fatal("OCP_PARAMETER_OWNER", "Unknown MCU scalar service")
      endcase
      parameter_model.service_requested = 0;
      parameter_model.service_complete = 1;
    end
  endtask

  virtual task ocp_do_check_owned_setup(logic [7:0] request_type,
      logic [7:0] request, logic [15:0] value, logic [15:0] index,
      logic [15:0] length, output bit handled);
    logic [31:0] entry;
    logic [31:0] actual;
    usb_ep_entry_t decoded;
    time deadline;
    handled = 0;
    if (request_type !== 8'h02 || request !== svt_usb_types::CLEAR_FEATURE) return;
    if (device != 1 || parameter_model == null || value !== 0 || index !== 0 || length !== 0)
      `uvm_fatal("OCP_PARAMETER_RECOVERY", "Only owned EP0 ENDPOINT_HALT clear may be serviced")
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (parameter_model.clear_generation == 0) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_PARAMETER_RECOVERY", "Firmware clear lacks independently accepted SETUP")
      #1ns;
    end
    if (!parameter_model.case_open || !parameter_model.native_checked ||
        parameter_model.snapshot_round != 1 || parameter_model.clear_services != 0)
      `uvm_fatal("OCP_PARAMETER_RECOVERY", "Firmware clear lacks native/AXI commitment and retention evidence")
    // Reuse the existing EP0 frontdoor mechanics (Programmer's Guide 4.2.2).
    // S can be changed only while A=0; never skip or clear an active buffer.
    for (int offset = 0; offset <= 8; offset += 8) begin
      read32(memory_target,endpoint_list_base()+offset,entry);
      decoded = usb_ep_entry_t'(entry);
      if ($isunknown(entry) ||
          (decoded.active !== 0 && (decoded.stall === 1 || offset == 8)))
        `uvm_fatal("OCP_PARAMETER_RECOVERY", "Cannot legally clear/rearm active or unknown EP0 entry")
      if (decoded.stall === 1) begin
        decoded.stall = 0;
        write32(memory_target,endpoint_list_base()+offset,32'(decoded));
        read32(memory_target,endpoint_list_base()+offset,actual);
        if (actual !== 32'(decoded))
          `uvm_fatal("OCP_PARAMETER_RECOVERY", "Inactive EP0 halt clear changed other entry fields")
      end
    end
    ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","EP0IN"));
    write32(memory_target,endpoint_list_base()+8,
      endpoint_entry(1'b1,1'b0,0,IN_BUFFER));
    ocp_write_command(ocp_get_mask("DEVCMDSTAT","SETUP"));
    parameter_model.clear_services++;
    serviced++;
    handled = 1;
  endtask

  task body();
    if (parameter_model == null)
      `uvm_fatal("OCP_PARAMETER_OWNER", "MCU lacks registered scalar model")
    fork
      super.body();
      ocp_do_check_parameter_services();
    join
  endtask
endclass
