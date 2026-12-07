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
  uvm_event disconnect_request;
  uvm_event dev0_disconnected;

  function new(string name = "usb_ocp_dev0_local_reset_peer_host_seq");
    super.new(name);
  endfunction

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
    ocp_do_check_standard_controls(2,configuration_value[2],device_descriptor_bytes[2]);
    ocp_do_sof(0);
    `uvm_info("OCP_LOCAL_RESET_PEER", "Both DEV1 native controls completed while DEV0 remained disconnected", UVM_NONE)
  endtask
endclass
