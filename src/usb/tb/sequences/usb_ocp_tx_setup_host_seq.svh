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

class usb_ocp_tx_setup_host_seq extends usb_ocp_dev0_ep0_host_seq;
  `uvm_object_utils(usb_ocp_tx_setup_host_seq)
  usb_tx_setup_protocol_callback protocol_callback;
  usb_tx_setup_packet_callback packet_callback;

  function new(string name = "usb_ocp_tx_setup_host_seq");
    super.new(name);
  endfunction

  virtual function void ocp_configure_control_request(svt_usb_transfer tr, int device);
    super.ocp_configure_control_request(tr,device);
    if (replacing && device == 1 && tr.setup_data_bmrequesttype_dir) begin
      protocol_callback.original = tr;
    end
  endfunction

  virtual task ocp_wait_replacement_boundary(svt_usb_transfer tr);
    bit received;
    super.ocp_wait_replacement_boundary(tr);
    if (!tr.setup_data_bmrequesttype_dir) return;
    received = 0;
    fork : bounded_original_data
      begin wait (protocol_callback.data_packets != 0); received = 1; end
      begin #(ocp_cfg.control_transfer_timeout); end
    join_any
    disable bounded_original_data;
    if (!received)
      `uvm_fatal("TX_SETUP_NO_ACK", "Original IN DATA not observed before replacement watchdog")
  endtask

  virtual task ocp_wait_peer_completion(svt_usb_transfer tr, int device);
    super.ocp_wait_peer_completion(tr,device);
    if (tr == replacement_request && tr.setup_data_bmrequesttype_dir) begin
      protocol_callback.tx_setup_check_retirement();
    end
  endtask

  task body();
    resolve_host_context(1);
    protocol_callback = usb_tx_setup_protocol_callback::type_id::create("protocol_callback");
    protocol_callback.skip_no_ack = $test$plusargs("usb_tx_setup_skip_no_ack");
    packet_callback = usb_tx_setup_packet_callback::type_id::create("packet_callback");
    packet_callback.control = protocol_callback;
    if (host_agent.prot == null || host_agent.link_mon == null)
      `uvm_fatal("TX_SETUP_NO_ACK", "Missing native protocol or wire monitor")
    uvm_callbacks#(svt_usb_protocol)::add(host_agent.prot,protocol_callback);
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon,packet_callback);
    super.body();
    uvm_callbacks#(svt_usb_protocol)::delete(host_agent.prot,protocol_callback);
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon,packet_callback);
  endtask
endclass
