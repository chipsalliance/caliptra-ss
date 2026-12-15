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

// USB 2.0 8.3.2.1: the children use the same endpoints and differ in one address bit.
class usb_addr_field_cfg extends usb_env_cfg;
  `uvm_object_utils(usb_addr_field_cfg)

  // End at 0x28 so each bit set in the final address also went high before a reset.
  localparam int BIT_ORDER[7] = '{6, 5, 4, 3, 2, 0, 1};
  bit [6:0] delta = 7'h01 << BIT_ORDER[0];

  function new(string name = "usb_addr_field_cfg");
    super.new(name);
  endfunction

  virtual function bit [6:0] init_device_address(int unsigned index);
    return index == 0 ? 7'h2a : 7'h2a ^ delta;
  endfunction
endclass

class usb_addr_field_seq extends usb_ep_sweep_dev_seq;
  `uvm_object_utils(usb_addr_field_seq)

  covergroup addr_field_cg with function sample(bit hs, bit [6:0] difference, bit dev, bit dir_in);
    cp_speed: coverpoint hs;
    cp_difference: coverpoint difference { bins one_bit[] = {1, 2, 4, 8, 16, 32, 64}; }
    cp_device: coverpoint dev;
    cp_direction: coverpoint dir_in;
    address_selection: cross cp_speed, cp_difference, cp_device, cp_direction;
  endgroup

  function new(string name = "usb_addr_field_seq");
    super.new(name);
    addr_field_cg = new();
  endfunction

  task check_pair(usb_addr_field_cfg cfg, int unsigned bit_index);
    logic [31:0] saved_inten;
    usb_endpoint_cfg endpoint;
    bit [6:0] difference;
    string label;

    difference = cfg.init_device_address(0) ^ cfg.init_device_address(1);
    if (difference != (7'h01 << bit_index)) `uvm_fatal("USB_ADDR_FIELD", "Unexpected address pair")
    for (int dev = 0; dev < 2; dev++) begin
      device_index = dev;
      slot = cfg.init_device_anchor(dev);
      address = cfg.init_device_address(dev);
      ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_inten);
      foreach (cfg.endpoint_cfgs[i]) begin
        endpoint = cfg.endpoint_cfgs[i];
        label = $sformatf("ADDR_BIT%0d_DEV%0d_%02h_%s", bit_index, dev, address, endpoint.short_name());
        enable_endpoint_interrupt(endpoint);
        check_toggle(endpoint, 0, label);
        run_transfer(endpoint, LANE_BUFFER_BASE, 2, bit_index, label);
        check_toggle(endpoint, 0, label);
        addr_field_cg.sample(cfg.speed == USB_SPEED_HIGH, difference, dev, endpoint.direction == USB_DIRECTION_IN);
      end
      ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_inten);
    end
  endtask

  virtual task body();
    usb_addr_field_cfg cfg;
    usb_hub_init_seq init;
    usb_init_seq child;
    uvm_event stop;

    completed = 0;
    if (!$cast(cfg, p_sequencer.cfg)) `uvm_fatal("USB_ADDR_FIELD", "Address pair configuration required")
    init = usb_hub_init_seq::type_id::create("init");
    child = usb_init_seq::type_id::create("dev1_service");
    child.device_index = 1;
    child.copy_fixture_configuration(init);
    stop = new("dev1_stop");
    child.service_stop = stop;
    init.controller_initializers[1] = child;
    init.start(p_sequencer, this);
    if (!init.completed) `uvm_fatal("USB_ADDR_FIELD", "Hub INIT did not complete")

    host = usb_ep_sweep_host_seq::type_id::create("host");
    host.topology = cfg;
    host.control_endpoint = cfg.ep0_out_cfg;
    host.transfer_timeout = lane_timeout;
    fork
      host.start(p_sequencer.host_sequencer, this);
      begin
        host.ready.wait_on();
        foreach (cfg.BIT_ORDER[i]) begin
          if (i != 0) begin
            cfg.delta = 7'h01 << cfg.BIT_ORDER[i];
            child.run_host_scenario();
            if (!child.host_scenario_completed) `uvm_fatal("USB_ADDR_FIELD", "DEV1 enumeration did not complete")
          end
          check_pair(cfg, cfg.BIT_ORDER[i]);
        end
        host.stop.trigger();
      end
    join
    stop.trigger();
    wait (child.completed);
    `uvm_info("USB_ADDR_FIELD", "Both devices passed EP1 IN and OUT for all seven address bits", UVM_LOW)
    completed = 1;
  endtask
endclass
