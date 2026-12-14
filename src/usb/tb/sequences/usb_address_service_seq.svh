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

// Extend INIT for persistent software EP0/reset service across address epochs.
class usb_address_service_seq extends usb_init_seq;
  `uvm_object_utils(usb_address_service_seq)
  uvm_event connected;

  // Construct a reusable independently routed controller service.
  function new(string name = "usb_address_service_seq");
    super.new(name);
  endfunction

  // Make fixture identities distinct; passive checking discovers and retains bytes.
  virtual function void build_descriptors();
    super.build_descriptors();
    device_descriptor[10] ^= 8'(device_index + 1);
  endfunction

  // Read back actual reset storage through AXI; the passive consumer compares it.
  virtual task handle_bus_reset(logic [31:0] command);
    usb_address_env_cfg cfg;
    usb_ep_entry_t entry;
    bit reset_requested;
    bit upstream_ended;
    logic [31:0] reset_mask;
    reset_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C);
    reset_requested = (command & reset_mask) === reset_mask;
    super.handle_bus_reset(command);
    if (!$cast(cfg, p_sequencer.cfg)) `uvm_fatal("USB_ADDRESS_SERVICE", "Address service configuration is unavailable")
    if (reset_requested && cfg.final_reset && bus_reset_serviced) begin
      if (cfg.terminal_upstream_reset) begin
        // Readback after actual reset completion avoids certifying transient
        // storage while the final upstream SE0 interval is still active.
        // DRES_C can be serviced early in SE0, so bound the wait by the
        // scenario budget rather than a link timeout shorter than the reset.
        fork begin
          fork
            begin
              cfg.terminal_upstream_done.wait_on();
              upstream_ended = 1;
            end
            begin #(cfg.scenario_timeout); end
          join_any
          disable fork;
        end join
        if (!upstream_ended) `uvm_fatal("USB_ADDRESS_SERVICE", "Terminal upstream reset completion was not observed before storage readback")
      end
      read_endpoint_entry(ep0_out_endpoint, entry);
      read_endpoint_entry(ep0_out_endpoint, entry, SETUP_ENTRY_SELECT);
      read_endpoint_entry(ep0_in_endpoint, entry);
      `uvm_info("USB_ADDRESS_SERVICE",
        $sformatf("DEV%0d reset EP0 storage readback transactions retired; passive checker owns comparison", device_index), UVM_LOW)
    end
  endtask

  // Keep native ownership/reset handling in the shared INIT service, not a new driver.
  virtual task body();
    process service_process;
    if (service_stop == null || connected == null) `uvm_fatal("USB_ADDRESS_SERVICE", "Persistent service requires start/stop coordination")
    completed = 0;
    serviced_request_count = 0;
    dut_ep0_ready = new("address_ep0_ready");
    prepare_controller_service();
    `uvm_info("USB_ADDRESS_SERVICE", $sformatf("Starting DEV%0d persistent EP0/reset service; generic endpoints remain unconfigured", device_index), UVM_LOW)
    fork
      begin
        wait (service_process != null);
        connect_controller();
        connected.trigger();
      end
      begin
        service_process = process::self();
        service_ep0();
      end
    join
    completed = service_stop.is_on();
    `uvm_info("USB_ADDRESS_SERVICE", $sformatf("DEV%0d service retired: requests=%0d completed=%b",
      device_index, serviced_request_count, completed), UVM_LOW)
  endtask
endclass
