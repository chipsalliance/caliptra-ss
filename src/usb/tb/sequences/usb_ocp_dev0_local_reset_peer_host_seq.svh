// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_dev0_local_reset_peer_host_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_dev0_local_reset_peer_host_seq)
  localparam int unsigned DEV0_HUB_PORT = 1;
  localparam int unsigned PORT_STATUS_BYTES = 4;
  localparam int unsigned PORT_CONNECTION_BIT = 0;
  uvm_event disconnect_request;
  uvm_event dev0_disconnected;

  function new(string name = "usb_ocp_dev0_local_reset_peer_host_seq");
    super.new(name);
  endfunction

  task ocp_do_poll_check_dev0_disconnect(bit after_controls);
    bytes_t empty;
    bytes_t data;
    logic [31:0] port_status;
    time deadline;
    deadline = $time + ocp_cfg.control_transfer_timeout;
    // USB 2.0 11.24.2.7/Table 11-21: observe connection through hub GET_STATUS.
    forever begin
      if (ocp_cfg.stop_requested === 1'b1 || $time >= deadline)
        `uvm_fatal("OCP_LOCAL_RESET_PORT", "DEV0 port disconnect timeout/teardown")
      ocp_do_check_control(0,8'ha3,svt_usb_types::HUB_CLASS_GET_STATUS,0,
        16'(DEV0_HUB_PORT),16'(PORT_STATUS_BYTES),empty,data);
      if (data.size() != PORT_STATUS_BYTES)
        `uvm_fatal("OCP_LOCAL_RESET_PORT", "Hub port GET_STATUS did not return four bytes")
      port_status = {data[3],data[2],data[1],data[0]};
      if ($isunknown(port_status))
        `uvm_fatal("OCP_LOCAL_RESET_PORT", "Hub port GET_STATUS returned unknown status")
      if ($time >= deadline)
        `uvm_fatal("OCP_LOCAL_RESET_PORT", "DEV0 port disconnect timeout")
      if (port_status[PORT_CONNECTION_BIT] === 1'b0) break;
      if (after_controls)
        `uvm_fatal("OCP_LOCAL_RESET_PORT", "DEV0 connected after DEV1 controls")
      #(ocp_cfg.service_poll);
    end
    `uvm_info("OCP_LOCAL_RESET_PORT", $sformatf(
      "phase=%s port=%0d status=%08h Connection=0",
      after_controls ? "after" : "before",DEV0_HUB_PORT,port_status), UVM_NONE)
  endtask

  virtual task ocp_do_check_host_completion();
    time deadline;
    if (disconnect_request == null || dev0_disconnected == null)
      `uvm_fatal("OCP_LOCAL_RESET_PEER", "Missing owned disconnect coordination")
    super.ocp_do_check_host_completion();
    deadline = $time + ocp_cfg.control_transfer_timeout;
    ocp_do_sof(1);
    disconnect_request.trigger();
    while (!dev0_disconnected.is_on()) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_LOCAL_RESET_PEER", "DEV0 owner did not establish disconnect")
      #1us;
    end
    ocp_do_poll_check_dev0_disconnect(0);
    ocp_do_check_standard_controls(2,configuration_value[2],device_descriptor_bytes[2]);
    ocp_do_poll_check_dev0_disconnect(1);
    ocp_do_sof(0);
    `uvm_info("OCP_LOCAL_RESET_PEER", "Both DEV1 native controls completed while DEV0 remained disconnected", UVM_NONE)
  endtask
endclass
