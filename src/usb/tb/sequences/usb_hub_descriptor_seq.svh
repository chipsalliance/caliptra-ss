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

// USB 2.0 11.24.2.5 GetHubDescriptor and 11.24.2.10 SetHubDescriptor on the
// configured hub. SVT has no hub-class descriptor transfer sequence, so the
// requests are SVT control transfers (hub_control, usb_unsupported_request_host_seq).
// - GetHubDescriptor returns min(wLength, bDescLength) bytes, also for wLength 0.
// - wValue other than 2900h or wIndex other than zero: Request Error (STALL).
// - SetHubDescriptor is optional; a hub without it STALLs the Data stage.
class usb_hub_descriptor_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_descriptor_host_seq)

  // USB 2.0 Table 11-15/11-16 and 11.23.2.1.
  localparam byte unsigned HUB_CLASS_IN = 8'ha0;
  localparam byte unsigned HUB_GET_DESCRIPTOR = 8'd6;
  localparam byte unsigned HUB_SET_DESCRIPTOR = 8'd7;
  localparam bit [15:0] HUB_DESCRIPTOR_VALUE = 16'h2900;
  localparam bit [15:0] WLENGTHS[10] = '{16'd0, 16'd1, 16'd8, 16'd9, 16'd10, 16'd63, 16'd64, 16'd65, 16'd255, 16'hffff};

  typedef struct {
    bit dir_in;
    byte unsigned request;
    bit [15:0] value;
    bit [15:0] index;
    int unsigned length;
    string cause;
  } error_case_t;

  byte unsigned expected_descriptor[$];
  int unsigned checks;

  function new(string name = "usb_hub_descriptor_host_seq");
    super.new(name);
  endfunction

  // Request Error: SVT control transfer that must end in STALL.
  task expect_request_error(error_case_t c);
    usb_unsupported_request_host_seq request;

    `uvm_info("USB_HUB_DESCRIPTOR", $sformatf("%s: bRequest=%0d wValue=%04h wIndex=%04h wLength=%0d, expect STALL", c.cause, c.request, c.value, c.index, c.length), UVM_LOW)
    request = usb_unsupported_request_host_seq::type_id::create("hub_descriptor_stall");
    request.control_endpoint = control_endpoint;
    request.device_address = topology.device_address;
    request.control_transfer_timeout = topology.control_transfer_timeout;
    request.request_direction = c.dir_in ? svt_usb_types::DEVICE_TO_HOST : svt_usb_types::HOST_TO_DEVICE;
    request.request_type = svt_usb_types::CLASS;
    request.request_recipient = svt_usb_types::BMREQ_DEVICE;
    request.unsupported_request = c.request;
    request.request_value = c.value;
    request.request_index = c.index;
    request.payload_byte_count = c.length;
    request.start(m_sequencer, this);
    if (!request.completed) begin
      `uvm_fatal("USB_HUB_DESCRIPTOR", {c.cause, ": no STALL"})
    end
    checks++;
  endtask

  virtual task body();
    byte unsigned reference[$];
    byte unsigned expected[$];
    byte unsigned no_payload[$];
    error_case_t errors[$];
    int unsigned reply_bytes;

    completed = 1'b0;
    checks = 0;
    if (topology == null || !topology.hub_enabled || expected_descriptor.size() == 0) begin
      `uvm_fatal("USB_HUB_DESCRIPTOR", "Hub descriptor checks need the hub topology and the expected descriptor")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    hub_control(HUB_CLASS_IN, HUB_GET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0000, 16'(expected_descriptor.size()),
                topology.device_address, "GetHubDescriptor_reference", expected_descriptor);
    checks++;
    foreach (WLENGTHS[i]) begin
      reply_bytes = (WLENGTHS[i] < expected_descriptor.size()) ? WLENGTHS[i] : expected_descriptor.size();
      expected.delete();
      for (int unsigned b = 0; b < reply_bytes; b++) begin
        expected.push_back(expected_descriptor[b]);
      end
      `uvm_info("USB_HUB_DESCRIPTOR", $sformatf("GetHubDescriptor wLength=%0d, expect %0d bytes", WLENGTHS[i], reply_bytes), UVM_LOW)
      hub_control(HUB_CLASS_IN, HUB_GET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0000, WLENGTHS[i],
                  topology.device_address, $sformatf("GetHubDescriptor_wLength_%0d", WLENGTHS[i]), expected);
      checks++;
    end

    errors.push_back('{1'b1, HUB_GET_DESCRIPTOR, 16'h2901, 16'h0000, 9, "GetHubDescriptor index 1"});
    errors.push_back('{1'b1, HUB_GET_DESCRIPTOR, 16'h2a00, 16'h0000, 9, "GetHubDescriptor type 2Ah"});
    errors.push_back('{1'b1, HUB_GET_DESCRIPTOR, 16'h0100, 16'h0000, 18, "GetHubDescriptor class type 01h"});
    errors.push_back('{1'b1, HUB_GET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0001, 9, "GetHubDescriptor wIndex 1"});
    errors.push_back('{1'b1, HUB_GET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0409, 9, "GetHubDescriptor wIndex 0409h"});
    errors.push_back('{1'b0, HUB_SET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0000, 9, "SetHubDescriptor (not supported)"});
    foreach (errors[i]) begin
      expect_request_error(errors[i]);
    end
    // The default control pipe still answers after the STALLs.
    hub_control(HUB_CLASS_IN, HUB_GET_DESCRIPTOR, HUB_DESCRIPTOR_VALUE, 16'h0000, 16'(expected_descriptor.size()),
                topology.device_address, "GetHubDescriptor_after_stalls", expected_descriptor);
    checks++;
    `uvm_info("USB_HUB_DESCRIPTOR", $sformatf("All %0d hub descriptor checks passed", checks), UVM_LOW)
    completed = 1'b1;
  endtask
endclass

// Hub, DEV0 and DEV1 initialization, then the hub descriptor checks.
class usb_hub_descriptor_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_descriptor_seq)

  // Hub image slot 2 is the hub descriptor (usb_hub_image::build).
  localparam int unsigned HUB_DESCRIPTOR_SLOT = 2;

  bit completed;

  function new(string name = "usb_hub_descriptor_seq");
    super.new(name);
  endfunction

  // Expected hub descriptor from an independently built hub image.
  protected function void expected_hub_descriptor(output byte unsigned descriptor[$]);
    usb_hub_image image;
    int unsigned no_csr_offsets[$];
    int unsigned base;

    image = usb_hub_image::type_id::create("expected_hub_image");
    if (!image.build(p_sequencer.cfg.speed, USB_HUB_FIFO_SIZE, no_csr_offsets) || !image.valid ||
        image.descriptor_lengths[HUB_DESCRIPTOR_SLOT] == 0) begin
      `uvm_fatal("USB_HUB_DESCRIPTOR", "Cannot build the expected hub descriptor")
    end
    base = HUB_DESCRIPTOR_SLOT * usb_hub_image::SLOT_BYTES;
    descriptor.delete();
    for (int unsigned i = 0; i < image.descriptor_lengths[HUB_DESCRIPTOR_SLOT]; i++) begin
      descriptor.push_back(image.words[(base + i) / 4][8 * ((base + i) % 4) +: 8]);
    end
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_descriptor_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_DESCRIPTOR", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_DESCRIPTOR", "Hub initialization incomplete")
    end
    host = usb_hub_descriptor_host_seq::type_id::create("hub_descriptor");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    expected_hub_descriptor(host.expected_descriptor);
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
