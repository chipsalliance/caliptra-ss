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

// USB 2.0 9.4.3/9.6.2/9.6.4 and 11.23.1 (Dec 2000 errata) on the hub, through
// the SVT get_descriptor transfer sequence:
// - Device_Qualifier: 10 bytes; bcdUSB, class, subclass, bMaxPacketSize0 and
//   bNumConfigurations match the device descriptor; bDeviceProtocol is the
//   other speed's value (HS operation: 0; FS operation: 1, single TT).
// - Other_Speed_Configuration: type 7, same wTotalLength and bytes as the
//   configuration descriptor except bDescriptorType and the status change
//   endpoint bInterval (other speed FS: FFh; other speed HS: 0Ch).
// - wLength shorter than the descriptor returns wLength bytes; longer returns the descriptor.
// - Runtime self-powered changes (hub CONTROL.SELF_POWERED, +usb_bus_powered)
//   rewrite bmAttributes in both descriptors (usb_hub.rdl).
class usb_hub_other_speed_host_seq extends usb_hub_port_reset_host_seq;
  `uvm_object_utils(usb_hub_other_speed_host_seq)

  localparam int unsigned CONFIG_BM_ATTRIBUTES = 7;
  localparam int unsigned ENDPOINT_BINTERVAL = 24;

  // Expected bmAttributes in both configuration descriptors; -1 = only compare them.
  int expect_bm_attributes = -1;
  bit attributes_only;

  function new(string name = "usb_hub_other_speed_host_seq");
    super.new(name);
  endfunction

  task get_descriptor(bit [15:0] value, bit [15:0] length, output byte unsigned data[$], output bit accepted);
    svt_usb_device_framework_get_descriptor_transfer_sequence request;
    request = svt_usb_device_framework_get_descriptor_transfer_sequence::type_id::create("get_descriptor");
    if (!request.randomize() with {
          device_address == topology.device_address;
          setup_data_w_value == value;
          setup_data_w_index == 16'h0000;
          setup_data_w_length == length;
        }) begin
      `uvm_fatal("USB_HUB_OTHER_SPEED", "Cannot randomize VIP GetDescriptor")
    end
    request.start(p_sequencer.xfer_sequencer, this);
    if (!svt_config_int_db#(bit)::get(null, "", "get_descriptor_xfer_status", accepted)) begin
      accepted = 1'b0;
    end
    data = {};
    foreach (request.data[i]) begin
      data.push_back(request.data[i]);
    end
  endtask

  task check(bit pass, string label);
    checks++;
    if (!pass) begin
      failures++;
      `uvm_error("USB_HUB_OTHER_SPEED", label)
    end else begin
      `uvm_info("USB_HUB_OTHER_SPEED", label, UVM_LOW)
    end
  endtask

  function string hex(byte unsigned data[$]);
    string s = "";
    foreach (data[i]) begin
      s = {s, $sformatf("%02h", data[i])};
    end
    return s;
  endfunction

  virtual task body();
    byte unsigned device[$];
    byte unsigned qualifier[$];
    byte unsigned config[$];
    byte unsigned other[$];
    byte unsigned data[$];
    bit accepted;
    bit high_speed;
    int unsigned total;

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled) begin
      `uvm_fatal("USB_HUB_OTHER_SPEED", "Other-speed descriptor checks require the hub topology")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    high_speed = topology.speed == USB_SPEED_HIGH;

    get_descriptor(16'h0200, 9, config, accepted);
    total = config.size() >= 4 ? {config[3], config[2]} : 0;
    get_descriptor(16'h0200, 16'(total), config, accepted);
    check(accepted && config.size() == total && total == 25, $sformatf("Configuration descriptor %0d bytes: %s", config.size(), hex(config)));
    get_descriptor(16'h0700, 16'(total), other, accepted);
    check(accepted && other.size() == total, $sformatf("Other_Speed_Configuration %0d bytes: %s", other.size(), hex(other)));
    if (config.size() == 25 && other.size() == 25) begin
      check(other[CONFIG_BM_ATTRIBUTES] == config[CONFIG_BM_ATTRIBUTES] &&
            (expect_bm_attributes < 0 || other[CONFIG_BM_ATTRIBUTES] == expect_bm_attributes),
            $sformatf("bmAttributes: configuration %02h, other speed %02h, expected %s", config[CONFIG_BM_ATTRIBUTES], other[CONFIG_BM_ATTRIBUTES],
            expect_bm_attributes < 0 ? "equal" : $sformatf("%02h", expect_bm_attributes)));
    end
    if (attributes_only) begin
      `uvm_info("USB_HUB_OTHER_SPEED", $sformatf("%0d other-speed checks, %0d failures", checks, failures), UVM_LOW)
      completed = failures == 0;
      return;
    end
    if (config.size() == 25 && other.size() == 25) begin
      byte unsigned expected[$];
      expected = config;
      expected[1] = 8'h07;
      // 11.23.1 with Dec 2000 errata: FS bInterval FFh, HS bInterval 0Ch.
      expected[ENDPOINT_BINTERVAL] = high_speed ? 8'hff : 8'h0c;
      check(other == expected, $sformatf("Other_Speed_Configuration vs configuration (type 7, bInterval %02h): expected %s", expected[ENDPOINT_BINTERVAL], hex(expected)));
    end

    get_descriptor(16'h0100, 18, device, accepted);
    check(accepted && device.size() == 18, $sformatf("Device descriptor: %s", hex(device)));
    get_descriptor(16'h0600, 10, qualifier, accepted);
    check(accepted && qualifier.size() == 10, $sformatf("Device_Qualifier: %s", hex(qualifier)));
    if (device.size() == 18 && qualifier.size() == 10) begin
      check(qualifier[0] == 10 && qualifier[1] == 6 && qualifier[2] == device[2] && qualifier[3] == device[3] &&
            qualifier[4] == device[4] && qualifier[5] == device[5] && qualifier[6] == (high_speed ? 8'h00 : 8'h01) &&
            qualifier[7] == 64 && qualifier[8] == device[17] && qualifier[9] == 0,
            $sformatf("Device_Qualifier fields (other speed bDeviceProtocol %0d, device bDeviceProtocol %0d)", qualifier[6], device[6]));
    end

    get_descriptor(16'h0600, 8, data, accepted);
    check(accepted && data.size() == 8 && qualifier.size() == 10 && data == qualifier[0:7], $sformatf("Device_Qualifier wLength 8: %0d bytes", data.size()));
    get_descriptor(16'h0600, 64, data, accepted);
    check(accepted && data == qualifier, $sformatf("Device_Qualifier wLength 64: %0d bytes", data.size()));
    get_descriptor(16'h0700, 9, data, accepted);
    check(accepted && data.size() == 9 && other.size() == 25 && data == other[0:8], $sformatf("Other_Speed_Configuration wLength 9: %0d bytes", data.size()));
    get_descriptor(16'h0700, 255, data, accepted);
    check(accepted && data == other, $sformatf("Other_Speed_Configuration wLength 255: %0d bytes", data.size()));

    `uvm_info("USB_HUB_OTHER_SPEED", $sformatf("%0d other-speed checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, the descriptor checks, then (with
// +usb_bus_powered) runtime self-powered changes through hub CONTROL.SELF_POWERED.
class usb_hub_other_speed_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_other_speed_seq)

  bit completed;

  function new(string name = "usb_hub_other_speed_seq");
    super.new(name);
  endfunction

  protected task run_host(int bm_attributes, bit attributes_only, ref bit ok);
    usb_hub_other_speed_host_seq host;
    host = usb_hub_other_speed_host_seq::type_id::create("hub_other_speed");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.expect_bm_attributes = bm_attributes;
    host.attributes_only = attributes_only;
    host.start(p_sequencer.host_sequencer);
    ok &= host.completed;
  endtask

  protected task set_self_powered(bit value);
    logic [31:0] control;
    logic [31:0] mask;
    mask = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.SELF_POWERED);
    ral_read32("HUB CONTROL", p_sequencer.reg_model.combo.hub.CONTROL, control);
    control = value ? (control | mask) : (control & ~mask);
    ral_write32("HUB CONTROL", p_sequencer.reg_model.combo.hub.CONTROL, control);
  endtask

  virtual task body();
    usb_initialize_seq initialization;
    bit ok;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_OTHER_SPEED", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_OTHER_SPEED", "Hub initialization incomplete")
    end
    ok = 1'b1;
    run_host(-1, 1'b0, ok);
    if ($test$plusargs("usb_bus_powered")) begin
      set_self_powered(1'b1);
      run_host(usb_hub_get_status_host_seq::SELF_POWERED_BM_ATTRIBUTES, 1'b1, ok);
      set_self_powered(1'b0);
      run_host(usb_hub_get_status_host_seq::BUS_POWERED_BM_ATTRIBUTES, 1'b1, ok);
    end
    completed = ok;
  endtask
endclass
