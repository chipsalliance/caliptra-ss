// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_fsm_general_error_model extends usb_ocp_protocol_error_model;
  `uvm_object_utils(usb_ocp_fsm_general_error_model)
  bit mirror_edge_seen;
  bit frontdoor_seen;
  int unsigned status_errors;
  int unsigned requested_length;
  longint unsigned mirror_sample;
  longint unsigned frontdoor_order;

  function new(string name = "usb_ocp_fsm_general_error_model");
    super.new(name);
  endfunction

  function void ocp_configure_general_request(logic [6:0] addr,
      logic [7:0] iface, int unsigned max_read, int unsigned current_epoch,
      int unsigned next_generation, longint unsigned order_floor);
    if (armed || next_generation == 0 || max_read == 0 || max_read > 65535)
      `uvm_fatal("OCP_GENERAL_OWNER", "Invalid or duplicate firmware GENERAL request plan")
    // Reuse the base terminal-STALL/no-CRC/next-SETUP retirement policy.
    // IMAGE_LENGTH is its policy selector, not this row's error expectation.
    // The two virtual overrides below own IN STALL and codeff/clear-on-read.
    kind = IMAGE_LENGTH;
    address = addr;
    epoch = current_epoch;
    generation = next_generation;
    floor = order_floor;
    requested_length = max_read;
    setup = '{8'ha1,OCP_BREQUEST_XFER,OCP_CMD_PROT_CAP,0,iface,0,
              8'(max_read),8'(max_read>>8)};
    // Base native retirement bounds the aborted VIP payload container with
    // payload.size(). These bytes are a bound only, never driven or credited.
    payload.delete();
    repeat (max_read) payload.push_back(0);
    armed = 1;
  endfunction

  // Parent integration must virtualize these two base functions. Every
  // unrelated packet still uses the ordinary predictor/scoreboard checks.
  virtual function bit ocp_check_stall(int device, usb_ocp_base_control c,
      usb_ocp_event token, usb_ocp_event item, usb_ocp_event candidate);
    if (!ocp_check_owner(device,c)) return 0;
    if (!mirror_edge_seen || !setup_seen || stall_seen || c.active !== 1'b1 ||
        c.status_acked !== 1'b0 || c.data.size() != 0 ||
        token.pid != svt_usb_packet::IN || token.endpoint !== 0 ||
        token.address !== address || token.order <= setup_order ||
        item.pid != svt_usb_packet::STALL || item.host_tx !== 1'b0 ||
        item.packet_valid !== 1'b1 || item.order <= token.order)
      `uvm_fatal("OCP_GENERAL_STALL", "GENERAL requires the owned MIRROR edge and a real DATA-IN STALL before any accepted bytes")
    stall_seen = 1;
    fault_order = item.order;
    `uvm_info("OCP_GENERAL_WIRE", $sformatf(
      "addr=%0d epoch=%0d generation=%0d SETUP=%0d IN=%0d STALL=%0d mirror_sample=%0d",
      address,epoch,generation,setup_order,token.order,fault_order,mirror_sample),UVM_NONE)
    return 1;
  endfunction

  virtual function void ocp_check_status(usb_ocp_base_control c);
    logic [7:0] expected;
    if (!ocp_check_status_owned(c) || !frontdoor_seen || !mirror_edge_seen ||
        !stall_seen || !recovery_seen || status_reads >= 2 ||
        c.generation != generation+status_reads+1 ||
        c.setup[0] !== 8'ha1 || c.setup[1] !== OCP_BREQUEST_XFER ||
        c.ocp_get_value() !== 16'(OCP_CMD_DEVICE_STATUS) ||
        c.ocp_get_index() !== {8'b0,setup[4]} ||
        c.ocp_get_length() != requested_length ||
        c.data.size() != OCP_SPEC_MIN_LEN_DEVICE_STATUS)
      `uvm_fatal("OCP_GENERAL_RTC", "GENERAL read-clear lacks exact owned STATUS generations, frontdoor evidence, or STALL retirement")
    expected = (status_reads == 0) ? OCP_PROTOCOL_ERROR_GENERAL : OCP_PROTOCOL_ERROR_NONE;
    if (c.data[1] !== expected) begin
      status_errors++;
      `uvm_error("OCP_GENERAL_STATUS", $sformatf(
        "read=%0d generation=%0d code=%02h expected=%02h",
        status_reads+1,c.generation,c.data[1],expected))
    end
    status_reads++;
    `uvm_info("OCP_GENERAL_RTC", $sformatf(
      "read=%0d actual=%02h expected=%02h frontdoor_order=%0d",
      status_reads,c.data[1],expected,frontdoor_order),UVM_NONE)
  endfunction

  function void ocp_check_general_complete();
    super.ocp_check_complete();
    if (!mirror_edge_seen || !frontdoor_seen || mirror_sample == 0)
      `uvm_fatal("OCP_GENERAL_INCOMPLETE", "GENERAL lacks observed target-edge/frontdoor-write evidence")
    `uvm_info("OCP_GENERAL_RETIRE", $sformatf(
      "SETUP=%0d STALL=%0d native=%0d RTC_reads=%0d status_errors=%0d; subsequent full capabilities/image recovery remain required",
      setup_order,fault_order,native_instance,status_reads,status_errors),UVM_NONE)
  endfunction
endclass
