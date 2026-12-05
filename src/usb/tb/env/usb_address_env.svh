// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Compose native passive USB/AXI callbacks with address prediction and coverage.
class usb_address_env extends usb_env;
  `uvm_component_utils(usb_address_env)
  usb_address_observer address_observer;
  usb_address_scoreboard address_scoreboard;
  usb_address_coverage address_coverage;
  usb_address_probe_policy probe;
  usb_address_packet_callback packet_callback;
  usb_address_setter_fifo setter_fifo;
  usb_ocp_base_transfer_callback transfer_callback;
  usb_ocp_base_axi_callback axi_callback[4];

  // Keep the existing active managers/host and all their built-in checks.
  function new(string name = "usb_address_env", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  // Factory-create only the missing address-specific consumer/policy.
  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    address_observer = usb_address_observer::type_id::create("address_observer", this);
    address_scoreboard = usb_address_scoreboard::type_id::create("address_scoreboard", this);
    address_coverage = usb_address_coverage::type_id::create("address_coverage", this);
    probe = usb_address_probe_policy::type_id::create("address_probe");
    packet_callback = usb_address_packet_callback::type_id::create("address_packet_callback");
    setter_fifo = usb_address_setter_fifo::type_id::create("setter_fifo", this);
    transfer_callback = usb_ocp_base_transfer_callback::type_id::create("address_transfer_callback");
    foreach (axi_callback[i]) axi_callback[i] = usb_ocp_base_axi_callback::type_id::create($sformatf("address_axi_callback%0d", i));
    if (!$cast(address_scoreboard.cfg, cfg)) `uvm_fatal("USB_ADDRESS_ENV", "Address environment requires its typed epoch configuration")
    uvm_config_db#(usb_address_probe_policy)::set(this, "host_agent.*", "address_probe", probe);
    uvm_config_db#(usb_address_setter_fifo)::set(this, "host_agent.*", "address_setter_fifo", setter_fifo);
  endfunction

  // One authoritative monitor stream fans out through standard analysis.
  virtual function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    address_observer.native_link = host_agent.link;
    address_observer.probe = probe;
    address_scoreboard.probe = probe;
    probe.host_path = host_agent.get_full_name();
    address_observer.observed_ap.connect(address_scoreboard.analysis_export);
    address_observer.setter_ap.connect(setter_fifo.analysis_export);
    address_scoreboard.checked_ap.connect(address_coverage.analysis_export);
    address_scoreboard.command_address[0] = reg_model.combo.dev0_csr.DEVCMDSTAT.get_address(reg_model.combo.default_map);
    address_scoreboard.command_address[1] = reg_model.dev1_csr.DEVCMDSTAT.get_address(reg_model.dev1_csr.default_map);
    address_scoreboard.address_shift[0] = reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR.get_lsb_pos();
    address_scoreboard.address_shift[1] = reg_model.dev1_csr.DEVCMDSTAT.DEV_ADDR.get_lsb_pos();
    address_scoreboard.address_mask[0] = 32'h7f << address_scoreboard.address_shift[0];
    address_scoreboard.address_mask[1] = 32'h7f << address_scoreboard.address_shift[1];
    address_scoreboard.reset_mask[0] = 32'b1 << reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C.get_lsb_pos();
    address_scoreboard.reset_mask[1] = 32'b1 << reg_model.dev1_csr.DEVCMDSTAT.DRES_C.get_lsb_pos();
    packet_callback.observer = address_observer;
    packet_callback.address_observer = address_observer;
    transfer_callback.observer = address_observer;
    uvm_callbacks#(svt_usb_link_monitor, svt_usb_link_monitor_callback)::add(host_agent.link_mon, packet_callback);
    uvm_callbacks#(svt_usb_protocol_monitor, svt_usb_protocol_monitor_callback)::add(host_agent.prot_mon, transfer_callback);
    foreach (axi_callback[i]) begin
      axi_callback[i].observer = address_observer;
      axi_callback[i].manager = i;
    end
    combo_manager.add_callback(axi_callback[0]);
    dev0_memory_manager.add_callback(axi_callback[1]);
    dev1_csr_manager.add_callback(axi_callback[2]);
    dev1_memory_manager.add_callback(axi_callback[3]);
    uvm_report_cb::add(null, probe);
    `uvm_info("USB_ADDRESS_ENV", "Address passive monitor/checker/observed coverage connected; native and AXI checks retained", UVM_LOW)
  endfunction

  // Do not retain the scoped expected-silence policy beyond this environment.
  virtual function void final_phase(uvm_phase phase);
    super.final_phase(phase);
    uvm_report_cb::delete(null, probe);
  endfunction
endclass
