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

// USB 2.0 9.6.6, Table 9-13. Inspect the host's copy, not the fixture's source bytes.
class usb_ep_descriptor_seq extends usb_initialize_seq;
  `uvm_object_utils(usb_ep_descriptor_seq)

  localparam int EP_COUNT = USB_DEV0_NBPHYSEP;
  localparam int CONFIG_BYTES = 9 + 9 + 7 * EP_COUNT;
  bit [1:0] checked;

  covergroup ep_descriptor_cg with function sample(bit hs, bit dev, bit [3:0] ep, bit dir_in);
    cp_speed: coverpoint hs;
    cp_device: coverpoint dev;
    cp_number: coverpoint ep { bins configured[] = {[1:EP_COUNT/2]}; }
    cp_direction: coverpoint dir_in;
    descriptors: cross cp_speed, cp_device, cp_number, cp_direction;
  endgroup

  function new(string name = "usb_ep_descriptor_seq");
    super.new(name);
    ep_descriptor_cg = new();
  endfunction

  function void check_configuration(svt_usb_transfer xfer, int dev);
    byte unsigned data[CONFIG_BYTES];
    bit [31:0] seen;
    bit hs = p_sequencer.cfg.speed == USB_SPEED_HIGH;
    int splits = 0;

    if (xfer.payload == null || xfer.payload.byte_count != CONFIG_BYTES || xfer.setup_data_w_length != CONFIG_BYTES)
      `uvm_fatal("USB_EP_DESC", $sformatf("DEV%0d expected %0d configuration bytes", dev, CONFIG_BYTES))
    foreach (data[i]) data[i] = xfer.payload.get_byte_val(i);
    if (data[0] != 9 || data[1] != 2 || {data[3], data[2]} != CONFIG_BYTES || data[4] != 1 ||
        data[9] != 9 || data[10] != 4 || data[13] != EP_COUNT)
      `uvm_fatal("USB_EP_DESC", $sformatf("DEV%0d unexpected configuration or interface header", dev))

    // The sweep fixture has one interface and one bulk descriptor per direction.
    for (int pos = 18; pos < CONFIG_BYTES; pos += 7) begin
      byte unsigned addr = data[pos + 2];
      int ep = addr[3:0];
      int slot = 2 * ep + addr[7];
      if (data[pos] != 7 || data[pos+1] != 5 || addr[6:4] != 0 || ep == 0 || ep > EP_COUNT/2 || seen[slot])
        `uvm_fatal("USB_EP_DESC", $sformatf("DEV%0d invalid or duplicate endpoint at offset %0d: address=%02h", dev, pos, addr))
      if (data[pos+3] != 2 || {data[pos+5], data[pos+4]} != (hs ? 512 : 64) || data[pos+6] != 1)
        `uvm_fatal("USB_EP_DESC", $sformatf("DEV%0d address=%02h attributes=%02h MPS=%04h interval=%0d",
          dev, addr, data[pos+3], {data[pos+5], data[pos+4]}, data[pos+6]))
      seen[slot] = 1;
      if (pos / 64 != (pos + 6) / 64) splits++;
      ep_descriptor_cg.sample(hs, dev, ep, addr[7]);
    end
    checked[dev] = 1;
    `uvm_info("USB_EP_DESC", $sformatf("DEV%0d verified %0d bulk endpoints, %0d descriptors span EP0 packets", dev, EP_COUNT, splits), UVM_LOW)
  endfunction

  virtual task body();
    svt_usb_agent agent;
    checked = 0;
    if (!$cast(agent, p_sequencer.host_sequencer.get_parent()) || agent.prot == null)
      `uvm_fatal("USB_EP_DESC", "Missing SVT host protocol monitor")
    fork
      super.body();
      forever begin
        uvm_object item;
        svt_usb_transfer xfer;
        agent.prot.NOTIFY_USB_TRANSFER_ENDED.wait_trigger_data(item);
        if (!$cast(xfer, item) || xfer == null) `uvm_fatal("USB_EP_DESC", "Invalid SVT transfer completion")
        if (xfer.xfer_type != svt_usb_transfer::CONTROL_TRANSFER || xfer.setup_data_brequest != svt_usb_types::GET_DESCRIPTOR ||
            xfer.setup_data_w_value != 16'h0200 || xfer.setup_data_w_length == 9) continue;
        for (int dev = 0; dev < 2; dev++) begin
          if (xfer.device_address == p_sequencer.cfg.init_device_address(dev)) check_configuration(xfer, dev);
        end
      end
    join_any
    disable fork;
    if (!completed || checked != 2'b11) `uvm_fatal("USB_EP_DESC", "Both child configuration responses are required")
  endtask
endclass
