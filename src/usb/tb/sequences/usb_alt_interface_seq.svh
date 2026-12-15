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

// USB 2.0 9.6.5: selecting an alternate must not change the advertised tree.
class usb_alt_interface_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_alt_interface_host_seq)

  covergroup alternate_cg with function sample(bit hs, bit [1:0] settings);
    cp_speed: coverpoint hs;
    cp_pair: coverpoint settings;
    selections: cross cp_speed, cp_pair;
  endgroup

  covergroup tree_cg with function sample(bit hs, bit dev, bit alternate);
    cp_speed: coverpoint hs;
    cp_device: coverpoint dev;
    cp_alternate: coverpoint alternate;
    trees: cross cp_speed, cp_device, cp_alternate;
  endgroup

  function new(string name = "usb_alt_interface_host_seq");
    super.new(name);
    alternate_cg = new();
    tree_cg = new();
  endfunction

  task check_pair(bit [1:0] settings);
    byte unsigned expected[$];
    // One interface: alternate 0 uses EP0 only, alternate 1 adds EP1 IN and OUT.
    byte unsigned tree[$] = '{
      9, 2, 41, 0, 1, 1, 0, 8'h80, 50,
      9, 4, 0, 0, 0, 8'hff, 0, 0, 0,
      9, 4, 0, 1, 2, 8'hff, 0, 0, 0,
      7, 5, 8'h81, 1, 64, 0, 1,
      7, 5, 8'h01, 1, 64, 0, 1
    };
    for (int dev = 0; dev < 2; dev++) begin
      device_anchor_index = topology.init_device_anchor(dev);
      expected = '{8'(settings[dev])};
      hub_control(8'h81, 10, 0, 0, 1, topology.init_device_address(dev), $sformatf("GET_ALT_DEV%0d", dev), expected);
      hub_control(8'h80, 6, 16'h0200, 0, tree.size(), topology.init_device_address(dev), $sformatf("GET_TREE_DEV%0d", dev), tree);
      tree_cg.sample(topology.speed == USB_SPEED_HIGH, dev, settings[dev]);
    end
    alternate_cg.sample(topology.speed == USB_SPEED_HIGH, settings);
    `uvm_info("USB_ALT_INTERFACE", $sformatf("Checked both 41-byte trees and DEV1:DEV0 settings %02b", settings), UVM_LOW)
  endtask

  virtual task body();
    byte unsigned empty[$];
    bit [1:0] settings = 2'b11;
    completed = 0;
    validated_transfer_count = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    // INIT selected the populated alternate. Walk 11 -> 10 -> 00 -> 01 -> 11.
    check_pair(settings);
    repeat (2) begin
      for (int dev = 0; dev < 2; dev++) begin
        settings[dev] = !settings[dev];
        device_anchor_index = topology.init_device_anchor(dev);
        hub_control(8'h01, 11, 16'(settings[dev]), 0, 0, topology.init_device_address(dev), $sformatf("SET_ALT_DEV%0d", dev), empty);
        check_pair(settings);
      end
    end
    completed = 1;
  endtask
endclass

class usb_alt_interface_seq extends usb_hub_init_seq;
  `uvm_object_utils(usb_alt_interface_seq)

  function new(string name = "usb_alt_interface_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_alt_interface_host_seq host;
    uvm_event stop = new("stop_ep0");
    foreach (controller_initializers[dev]) begin
      usb_init_seq child = usb_init_seq::type_id::create($sformatf("dev%0d_service", dev));
      child.device_index = dev;
      child.copy_fixture_configuration(this);
      child.service_stop = stop;
      controller_initializers[dev] = child;
    end
    super.body();
    if (!completed) `uvm_fatal("USB_ALT_INTERFACE", "Hub INIT failed")
    completed = 0;
    host = usb_alt_interface_host_seq::type_id::create("host");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    stop.trigger();
    wait (controller_initializers[0].completed && controller_initializers[1].completed);
    completed = host.completed;
  endtask
endclass
