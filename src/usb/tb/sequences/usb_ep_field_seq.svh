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

// USB 2.0 8.3.2.2 and 8.6.2: one successful bulk packet changes only
// the selected device, endpoint number and direction's sequence bit.
class usb_ep_field_seq extends usb_ep_sweep_dev_seq;
  `uvm_object_utils(usb_ep_field_seq)

  localparam logic [31:0] GENERIC_MASK = ((32'h1 << USB_DEV0_NBPHYSEP) - 1) << 2;
  logic [31:0] expected[2];

  covergroup ep_field_cg with function sample(bit hs, bit dev, int ep, bit dir_in, bit next_toggle);
    cp_speed: coverpoint hs;
    cp_device: coverpoint dev;
    cp_ep: coverpoint ep { bins configured[] = {[1:USB_DEV0_NBPHYSEP/2]}; }
    cp_direction: coverpoint dir_in;
    cp_toggle: coverpoint next_toggle;
    selected_endpoint: cross cp_speed, cp_device, cp_ep, cp_direction, cp_toggle;
  endgroup

  function new(string name = "usb_ep_field_seq");
    super.new(name);
    ep_field_cg = new();
  endfunction

  task check_maps(string label);
    logic [31:0] actual;
    foreach (expected[dev]) begin
      device_index = dev;
      ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, actual);
      if ((actual & GENERIC_MASK) !== expected[dev])
        `uvm_fatal("USB_EP_FIELD", $sformatf("%s: DEV%0d expected toggles %08h, got %08h", label, dev, expected[dev], actual & GENERIC_MASK))
    end
  endtask

  virtual task body();
    usb_hub_init_seq init;
    logic [31:0] saved_inten[2];
    usb_endpoint_cfg endpoints[$];
    string label;

    completed = 0;
    init = usb_hub_init_seq::type_id::create("init");
    init.start(p_sequencer, this);
    if (!init.completed) `uvm_fatal("USB_EP_FIELD", "Hub INIT did not complete")
    endpoints = p_sequencer.cfg.endpoint_cfgs;
    if (endpoints.size() != USB_DEV0_NBPHYSEP || USB_DEV0_NBPHYSEP != USB_DEV1_NBPHYSEP)
      `uvm_fatal("USB_EP_FIELD", "Expected all generic endpoints on both devices")

    foreach (saved_inten[dev]) begin
      device_index = dev;
      expected[dev] = 0;
      ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_inten[dev]);
      ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_inten[dev] | GENERIC_MASK);
    end
    check_maps("After INIT");
    host = usb_ep_sweep_host_seq::type_id::create("host");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = get_endpoint(0, USB_DIRECTION_OUT);
    host.transfer_timeout = lane_timeout;
    fork
      host.start(p_sequencer.host_sequencer, this);
      begin
        host.ready.wait_on();
        for (int pass = 0; pass < 2; pass++) begin
          endpoints.shuffle();
          foreach (endpoints[i]) begin
            foreach (expected[dev]) begin
              device_index = dev;
              slot = p_sequencer.cfg.init_device_anchor(dev);
              address = p_sequencer.cfg.init_device_address(dev);
              label = $sformatf("DEV%0d_%s_pass%0d", dev, endpoints[i].short_name(), pass);
              run_transfer(endpoints[i], LANE_BUFFER_BASE, 1, pass, label);
              expected[dev] ^= endpoints[i].csr_bit_mask();
              check_maps(label);
              ep_field_cg.sample(p_sequencer.cfg.speed == USB_SPEED_HIGH, dev, endpoints[i].ep_number,
                                 endpoints[i].direction == USB_DIRECTION_IN, pass == 0);
            end
          end
        end
        host.stop.trigger();
      end
    join
    foreach (saved_inten[dev]) begin
      device_index = dev;
      ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, saved_inten[dev]);
    end
    `uvm_info("USB_EP_FIELD", $sformatf("Both device toggle maps matched after %0d packets", 4 * endpoints.size()), UVM_LOW)
    completed = 1;
  endtask
endclass
