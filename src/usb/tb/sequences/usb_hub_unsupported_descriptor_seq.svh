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

// USB 2.0 9.4.3 / 9.6.7 GetDescriptor for descriptors the hub does not have:
// - "If a device does not support a requested descriptor, it responds with a
//   Request Error" (9.4.3): STRING (no strings), INTERFACE/ENDPOINT (not
//   directly retrievable), a non-zero index for single descriptors, other
//   types, and the hub class descriptor with a standard bmRequestType.
// - "if a device does not support string descriptors, all references to string
//   descriptors ... must be reset to zero" (9.6.7).
// Supported descriptors use the SVT get_descriptor transfer sequence; possible
// STALLs use SVT transfers (usb_unsupported_request_host_seq).
class usb_hub_unsupported_descriptor_host_seq extends usb_hub_other_speed_host_seq;
  `uvm_object_utils(usb_hub_unsupported_descriptor_host_seq)

  function new(string name = "usb_hub_unsupported_descriptor_host_seq");
    super.new(name);
  endfunction

  task expect_request_error(byte unsigned request_type, bit [15:0] value, bit [15:0] index, int unsigned length, string label);
    usb_unsupported_request_host_seq request;
    request = usb_unsupported_request_host_seq::type_id::create("get_descriptor_stall");
    request.control_endpoint = control_endpoint;
    request.device_address = topology.device_address;
    request.control_transfer_timeout = topology.control_transfer_timeout;
    request.request_direction = svt_usb_types::DEVICE_TO_HOST;
    request.request_type = svt_usb_types::setup_data_bmrequesttype_type_enum'(request_type[6:5]);
    request.request_recipient = svt_usb_types::setup_data_bmrequesttype_recipient_enum'(request_type[4:0]);
    request.unsupported_request = 8'd6;
    request.request_value = value;
    request.request_index = index;
    request.payload_byte_count = length;
    request.expect_stall_only = 1'b0;
    request.start(m_sequencer, this);
    check(request.stalled, $sformatf("%s (bmRequestType %02h wValue %04h wIndex %04h): %s", label, request_type, value, index,
          request.stalled ? "STALL as expected" : "accepted (expected STALL)"));
  endtask

  virtual task body();
    byte unsigned device[$];
    byte unsigned config[$];
    bit accepted;
    bit [15:0] unsupported_types[] = '{16'h0800, 16'h0900, 16'h0a00, 16'h0b00, 16'h1000, 16'hff00};

    completed = 1'b0;
    checks = 0;
    failures = 0;
    if (topology == null || !topology.hub_enabled) begin
      `uvm_fatal("USB_HUB_UNSUPPORTED_DESCRIPTOR", "Descriptor checks require the hub topology")
    end
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);

    get_descriptor(16'h0100, 18, device, accepted);
    get_descriptor(16'h0200, 25, config, accepted);
    if (device.size() == 18 && config.size() == 25) begin
      check(device[14] == 0 && device[15] == 0 && device[16] == 0 && config[6] == 0 && config[17] == 0,
            $sformatf("String references zero (iManufacturer %0d iProduct %0d iSerialNumber %0d iConfiguration %0d iInterface %0d)",
            device[14], device[15], device[16], config[6], config[17]));
    end else begin
      check(1'b0, "Device or configuration descriptor not read");
    end

    expect_request_error(8'h80, 16'h0300, 16'h0000, 255, "STRING index 0 (LANGID table)");
    expect_request_error(8'h80, 16'h0301, 16'h0409, 255, "STRING index 1");
    expect_request_error(8'h80, 16'h0400, 16'h0000, 9, "INTERFACE");
    expect_request_error(8'h80, 16'h0500, 16'h0000, 7, "ENDPOINT");
    expect_request_error(8'h80, 16'h0101, 16'h0000, 18, "DEVICE index 1");
    expect_request_error(8'h80, 16'h0201, 16'h0000, 9, "CONFIGURATION index 1 (one configuration)");
    expect_request_error(8'h80, 16'h0601, 16'h0000, 10, "DEVICE_QUALIFIER index 1");
    expect_request_error(8'h80, 16'h0701, 16'h0000, 9, "OTHER_SPEED_CONFIGURATION index 1");
    expect_request_error(8'h80, 16'h0f01, 16'h0000, 5, "BOS index 1");
    expect_request_error(8'h80, 16'h2900, 16'h0000, 9, "Hub descriptor with standard bmRequestType");
    foreach (unsupported_types[i]) begin
      expect_request_error(8'h80, unsupported_types[i], 16'h0000, 64, $sformatf("Descriptor type %02h", unsupported_types[i][15:8]));
    end

    get_descriptor(16'h0100, 18, device, accepted);
    check(accepted && device.size() == 18, "Device descriptor after the STALLs");
    `uvm_info("USB_HUB_UNSUPPORTED_DESCRIPTOR", $sformatf("%0d descriptor checks, %0d failures", checks, failures), UVM_LOW)
    completed = failures == 0;
  endtask
endclass

// Hub and child initialization, then the unsupported descriptor checks.
class usb_hub_unsupported_descriptor_seq extends usb_base_seq;
  `uvm_object_utils(usb_hub_unsupported_descriptor_seq)

  bit completed;

  function new(string name = "usb_hub_unsupported_descriptor_seq");
    super.new(name);
  endfunction

  virtual task body();
    usb_initialize_seq initialization;
    usb_hub_unsupported_descriptor_host_seq host;

    completed = 1'b0;
    if (!p_sequencer.cfg.hub_enabled) begin
      `uvm_fatal("USB_HUB_UNSUPPORTED_DESCRIPTOR", "Run with +usb_hub=1")
    end
    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_HUB_UNSUPPORTED_DESCRIPTOR", "Hub initialization incomplete")
    end
    host = usb_hub_unsupported_descriptor_host_seq::type_id::create("hub_unsupported_descriptor");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.start(p_sequencer.host_sequencer);
    completed = host.completed;
  endtask
endclass
