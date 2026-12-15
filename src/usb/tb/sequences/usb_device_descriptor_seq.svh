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

// Give the two software devices distinct product IDs in the standard INIT fixture.
class usb_device_descriptor_service_seq extends usb_init_seq;
  `uvm_object_utils(usb_device_descriptor_service_seq)

  function new(string name = "usb_device_descriptor_service_seq");
    super.new(name);
  endfunction

  virtual function void build_descriptors();
    super.build_descriptors();
    {device_descriptor[11], device_descriptor[10]} = device_index == 0 ? 16'h1234 : 16'h5678;
  endfunction
endclass

class usb_device_descriptor_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_device_descriptor_seq)

  covergroup device_descriptor_cg with function sample(bit hs, bit dev, int bytes);
    cp_speed: coverpoint hs;
    cp_device: coverpoint dev;
    cp_length: coverpoint bytes { bins requested[] = {[1:19], 255}; }
    reads: cross cp_speed, cp_device, cp_length;
  endgroup

  function new(string name = "usb_device_descriptor_seq");
    super.new(name);
    device_descriptor_cg = new();
  endfunction

  virtual task body();
    // USB 2.0 Table 9-8: compare the wire bytes independently of the device queue.
    byte unsigned descriptor[$] = '{18, 1, 0, 2, 0, 0, 0, 64, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1};
    byte unsigned expected[$];
    completed = 0;
    validated_transfer_count = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    for (int i = 1; i <= 20; i++) begin
      int length = i == 20 ? 255 : i;
      for (int dev = 0; dev < 2; dev++) begin
        device_anchor_index = topology.init_device_anchor(dev);
        descriptor[10] = dev == 0 ? 8'h34 : 8'h78;
        descriptor[11] = dev == 0 ? 8'h12 : 8'h56;
        expected = descriptor[0:(length < 18 ? length : 18)-1];
        hub_control(8'h80, 6, 16'h0100, 0, length, topology.init_device_address(dev),
                    $sformatf("DEV%0d_DESCRIPTOR_%0d", dev, length), expected);
        device_descriptor_cg.sample(topology.speed == USB_SPEED_HIGH, dev, length);
      end
    end
    if (validated_transfer_count != 40) `uvm_fatal("USB_DEV_DESC", "Expected 40 checked device descriptor reads")
    `uvm_info("USB_DEV_DESC", "Verified all device descriptor prefixes and longer reads for both children", UVM_LOW)
    completed = 1;
  endtask
endclass
