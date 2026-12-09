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
// Shared execution context for USB environment-level sequences.
class usb_virtual_sequencer extends uvm_sequencer #(uvm_sequence_item);
  `uvm_component_utils(usb_virtual_sequencer)

  usb_reg_model reg_model;
  // Supplies the endpoint configurations so sequences resolve endpoints by
  // protocol identity instead of embedding anchor or physical indices.
  usb_env_cfg cfg;
  // Existing public DUT-MAC UTMI boundary for scoped passive observation.
  virtual svt_usb_if usb_20_mac_if;
  usb_hub_image_access hub_image_access;
  aaxi_sequencer combo_sequencer;
  aaxi_sequencer dev0_memory_sequencer;
  aaxi_sequencer dev1_csr_sequencer;
  aaxi_sequencer dev1_memory_sequencer;
  svt_usb_virtual_sequencer host_sequencer;
  // AXI USER filter policy agents: Combo guards COMBO and DEV0 SRAM, DEV1
  // guards DEV1 CSR and DEV1 SRAM.
  usb_combo_filter_sequencer_t combo_filter_sequencer;
  usb_dev1_filter_sequencer_t dev1_filter_sequencer;
  // Typed expectations and passive DUT observation results; no direct checker method calls from stimulus.
  uvm_analysis_port#(usb_periodic_service_cmd) periodic_commands;
  uvm_tlm_analysis_fifo#(usb_periodic_traffic_item) periodic_status;

  // Construct shared TLM endpoints; only a configured periodic observer connects or consumes them.
  function new(string name = "usb_virtual_sequencer", uvm_component parent = null);
    super.new(name, parent);
    periodic_commands = new("periodic_commands", this);
    periodic_status = new("periodic_status", this);
  endfunction
endclass
