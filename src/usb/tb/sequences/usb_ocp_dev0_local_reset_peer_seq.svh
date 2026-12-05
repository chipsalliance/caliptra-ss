// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_dev0_local_reset_peer_seq extends usb_ocp_bringup_seq;
  `uvm_object_utils(usb_ocp_dev0_local_reset_peer_seq)
  uvm_event disconnect_request;
  uvm_event dev0_disconnected;

  function new(string name = "usb_ocp_dev0_local_reset_peer_seq");
    super.new(name);
    disconnect_request = new("disconnect_request");
    dev0_disconnected = new("dev0_disconnected");
  endfunction

  virtual function usb_ocp_base_host_seq ocp_prepare_host();
    usb_ocp_dev0_local_reset_peer_host_seq host;
    host = usb_ocp_dev0_local_reset_peer_host_seq::type_id::create("host");
    host.disconnect_request = disconnect_request;
    host.dev0_disconnected = dev0_disconnected;
    return host;
  endfunction

  virtual function usb_ocp_base_mcu_seq ocp_prepare_mcu();
    usb_ocp_dev0_local_reset_peer_mcu_seq mcu;
    mcu = usb_ocp_dev0_local_reset_peer_mcu_seq::type_id::create("mcu");
    mcu.disconnect_request = disconnect_request;
    mcu.dev0_disconnected = dev0_disconnected;
    return mcu;
  endfunction
endclass
