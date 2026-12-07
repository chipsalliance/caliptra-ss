// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_dev0_local_reset_peer_mcu_seq extends usb_ocp_base_mcu_seq;
  `uvm_object_utils(usb_ocp_dev0_local_reset_peer_mcu_seq)
  uvm_event disconnect_request;
  uvm_event dev0_disconnected;

  function new(string name = "usb_ocp_dev0_local_reset_peer_mcu_seq");
    super.new(name);
  endfunction

  task body();
    time deadline;
    logic [31:0] command;
    if (disconnect_request == null || dev0_disconnected == null)
      `uvm_fatal("OCP_LOCAL_RESET_PEER", "Missing owned disconnect coordination")
    deadline = $time + ocp_cfg.actor_timeout;
    fork
      super.body();
      begin
        while (!disconnect_request.is_on()) begin
          if ($time >= deadline)
            `uvm_fatal("OCP_LOCAL_RESET_PEER", "Host did not request DEV0 disconnect")
          #1us;
        end
        command_shadow &= ~ocp_get_mask("DEVCMDSTAT","DCON");
        ocp_write_command();
        ocp_read_csr("DEVCMDSTAT",command);
        if ((command & ocp_get_mask("DEVCMDSTAT","DCON")) !== 0)
          `uvm_fatal("OCP_LOCAL_RESET_PEER", "DEV0 disconnect lacks native AXI readback")
        // Reconnection needs a new port enumeration; leave DEV0 disconnected.
        dev0_disconnected.trigger();
        `uvm_info("OCP_LOCAL_RESET_PEER", "DEV0 DCON held low through native AXI", UVM_NONE)
      end
    join
  endtask
endclass
