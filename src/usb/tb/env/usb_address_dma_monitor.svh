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

// Passive DMA observation never substitutes configured values for missing mixed-language signals.
class usb_address_dma_monitor extends uvm_monitor;
  `uvm_component_utils(usb_address_dma_monitor)
  localparam int unsigned IDLE_CLOCKS = 16;
  virtual usb_address_dma_if vif;
  usb_address_epoch_cfg cfg;
  uvm_analysis_port #(usb_address_dma_item) observed;

  // Construct the authoritative stream producer.
  function new(string name, uvm_component parent);
    super.new(name, parent);
    observed = new("observed", this);
  endfunction

  // Configuration and interface ownership stay with the environment.
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(usb_address_epoch_cfg)::get(this, "", "cfg", cfg) || cfg == null ||
        !uvm_config_db#(virtual usb_address_dma_if)::get(this, "", "vif", vif) || vif == null)
      `uvm_fatal("USB_ADDRESS_MON", "Missing typed address monitor configuration/interface")
  endfunction

  // Continuously check request stability and publish accepted work or fresh idle proof.
  task run_phase(uvm_phase phase);
    usb_address_dma_item t;
    logic previous_request;
    logic previous_grant;
    logic previous_write;
    logic [31:0] previous_address;
    logic previous_traffic;
    int unsigned idle_clocks;
    longint unsigned transfers;
    bit in_reset;

    if (vif == null || cfg == null) `uvm_fatal("USB_ADDRESS_MON", "Address monitor requires its configured passive interface and source")
    previous_request = 0;
    previous_grant = 0;
    previous_traffic = 0;
    idle_clocks = 0;
    transfers = 0;
    in_reset = 1;
    `uvm_info("USB_ADDRESS_MON", $sformatf("Passive DMA monitor starting: source=%0d idle_confirmation=%0d clocks", cfg.source_id, IDLE_CLOCKS), UVM_LOW)
    forever begin
      @(vif.monitor_cb);
      if (!(vif.monitor_cb.reset_n === 1'b1)) begin
        if (!in_reset) begin
          `uvm_info("USB_ADDRESS_MON", "Reset entered after observation startup; publishing invalidated epoch context", UVM_LOW)
          t = usb_address_dma_item::type_id::create("reset_observation");
          t.source_id = cfg.source_id;
          t.reset_observed = 1;
          observed.write(t);
        end
        in_reset = 1;
        previous_request = 0;
        previous_grant = 0;
        previous_traffic = 0;
        idle_clocks = 0;
        continue;
      end
      if (in_reset) begin
        in_reset = 0;
        `uvm_info("USB_ADDRESS_MON", "Reset released; actual full DMA request/grant observation is mandatory", UVM_LOW)
      end
      if ($isunknown({vif.monitor_cb.request, vif.monitor_cb.grant, vif.monitor_cb.traffic_active}))
        `uvm_fatal("USB_ADDRESS_MON", "Address observation hookup returned X/Z request/grant/traffic after reset")
      if (vif.monitor_cb.request === 1'b1 && $isunknown({vif.monitor_cb.address,vif.monitor_cb.write}))
        `uvm_fatal("USB_ADDRESS_MON", "DMA observation has unknown address/write during a real request")
      if (previous_request === 1'b1 && previous_grant === 1'b0 &&
          (!(vif.monitor_cb.request === 1'b1) || !(vif.monitor_cb.address === previous_address) ||
           !(vif.monitor_cb.write === previous_write)))
        `uvm_fatal("USB_ADDRESS_MON", "DMA request/address/write changed before its grant")
      if (vif.monitor_cb.request === 1'b1 || vif.monitor_cb.traffic_active === 1'b1) idle_clocks = 0;
      else idle_clocks++;
      if ((vif.monitor_cb.request === 1'b1 && vif.monitor_cb.grant === 1'b1) ||
          vif.monitor_cb.request !== previous_request || vif.monitor_cb.traffic_active !== previous_traffic || idle_clocks === IDLE_CLOCKS) begin
        t = usb_address_dma_item::type_id::create("dma_observation");
        t.source_id = cfg.source_id;
        t.request = vif.monitor_cb.request;
        t.grant = vif.monitor_cb.grant;
        t.write = vif.monitor_cb.write;
        t.address = vif.monitor_cb.address;
        t.list_program = vif.monitor_cb.list_program;
        t.data_program = vif.monitor_cb.data_program;
        t.physical_address = vif.monitor_cb.physical_address;
        t.memory_request = vif.monitor_cb.memory_request;
        t.memory_write = vif.monitor_cb.memory_write;
        t.traffic_active = vif.monitor_cb.traffic_active;
        t.idle_confirmed = idle_clocks === IDLE_CLOCKS;
        t.reset_observed = 0;
        observed.write(t);
        if (t.request === 1'b1 && t.grant === 1'b1) begin
          transfers++;
          if (transfers === 1 || transfers % 1024 === 0)
            `uvm_info("USB_ADDRESS_MON", $sformatf("Actual DMA progress: source=%0d accepted=%0d latest=%08h", cfg.source_id, transfers, t.address), UVM_LOW)
        end
      end
      if (idle_clocks === IDLE_CLOCKS) idle_clocks = 0;
      previous_request = vif.monitor_cb.request;
      previous_grant = vif.monitor_cb.grant;
      previous_address = vif.monitor_cb.address;
      previous_write = vif.monitor_cb.write;
      previous_traffic = vif.monitor_cb.traffic_active;
    end
  endtask
endclass
