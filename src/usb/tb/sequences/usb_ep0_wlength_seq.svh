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

// GET_DESCRIPTOR(Device) with a sweep of wLength values. The device returns
// min(wLength, 18) bytes: a reply shorter than wLength ends the data stage
// (USB 2.0 5.5.3 and 8.5.3.2). Each reply must equal the first bytes of the
// 18-byte reference descriptor read first.
class usb_ep0_wlength_host_seq extends usb_init_host_seq;
  `uvm_object_utils(usb_ep0_wlength_host_seq)

  bit [15:0] wlengths[$];
  // The 18-byte descriptor read first. If prior_reference is set (DEV0
  // firmware descriptor, hub image descriptor, or the descriptor read before
  // a STALL), it must match.
  byte unsigned reference[$];
  byte unsigned prior_reference[$];

  function new(string name = "usb_ep0_wlength_host_seq");
    super.new(name);
  endfunction

  virtual task body();
    byte unsigned expected[$];
    byte unsigned no_payload[$];
    int unsigned reply_bytes;

    completed = 1'b0;
    validated_transfer_count = 0;
    if (control_endpoint == null || !control_endpoint.anchor_index_valid) begin
      `uvm_fatal("USB_EP0_WLENGTH", "An applied control endpoint is required")
    end
    resolve_host_context();
    run_control_transfer(
      svt_usb_types::DEVICE_TO_HOST, svt_usb_types::GET_DESCRIPTOR,
      {DEVICE_DESCRIPTOR_TYPE, 8'h00}, 16'h0000, 16'(DEVICE_DESCRIPTOR_LENGTH),
      device_address, 1, "GET_DESCRIPTOR_reference", no_payload, 1'b1
    );
    reference = discovered_payload;
    if (prior_reference.size() != 0 && reference != prior_reference) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Device descriptor differs from the descriptor read before")
    end
    foreach (wlengths[i]) begin
      reply_bytes = (wlengths[i] < DEVICE_DESCRIPTOR_LENGTH) ? wlengths[i] : DEVICE_DESCRIPTOR_LENGTH;
      expected = reference[0:reply_bytes-1];
      `uvm_info("USB_EP0_WLENGTH", $sformatf("GET_DESCRIPTOR(Device) addr=%0d wLength=0x%04h, expect %0d bytes", device_address, wlengths[i], reply_bytes), UVM_LOW)
      run_control_transfer(
        svt_usb_types::DEVICE_TO_HOST, svt_usb_types::GET_DESCRIPTOR,
        {DEVICE_DESCRIPTOR_TYPE, 8'h00}, 16'h0000, wlengths[i],
        device_address, i + 2, $sformatf("GET_DESCRIPTOR_wLength_%04h", wlengths[i]), expected
      );
    end
    completed = 1'b1;
  endtask
endclass

// Sends SETUP packets whose wLength sets and then clears every bit that the
// DUT stores from wLength:
// - DEV0 (bypass): usb_ocp_recovery_post_sync_arb nbytes_r[15:0] latches
//   wLength of every DEV0 EP0 SETUP.
// - Hub: usb_ep0_handler ep0_outin_nbytes[14:0] holds the hub SETUP wLength.
//   A matched request is clamped to its table length; an unmatched request
//   is STALLed (USB 2.0 9.2.7 Request Error) and keeps the full wLength.
class usb_ep0_wlength_seq extends usb_base_seq;
  `uvm_object_utils(usb_ep0_wlength_seq)

  // Short replies (1, 17, 18 = descriptor size, 19), the EP0 maxpacket
  // boundary (63, 64, 65) and wLength values that toggle bits 7..15.
  localparam bit [15:0] SWEEP[12] = '{16'h0001, 16'h0011, 16'h0012, 16'h0013, 16'h003f, 16'h0040, 16'h0041,
                                    16'h0080, 16'h7fff, 16'h8000, 16'hffff, 16'h0012};
  // Hub: unmatched vendor IN request with wLength bits 5..14 set.
  localparam byte unsigned VENDOR_REQUEST = 8'h7f;
  localparam bit [15:0] VENDOR_WLENGTH = 16'h7fe0;

  bit completed;

  function new(string name = "usb_ep0_wlength_seq");
    super.new(name);
  endfunction

  virtual task body();
    completed = 1'b0;
    // +usb_ep0_wlength_dev0 sweeps DEV0 EP0 behind the hub instead of the hub EP0.
    if (p_sequencer.cfg.hub_enabled && !$test$plusargs("usb_ep0_wlength_dev0")) begin
      run_hub();
    end else begin
      run_device();
    end
    completed = 1'b1;
    `uvm_info("USB_EP0_WLENGTH", $sformatf("All %0d wLength cases passed, hub=%0b", $size(SWEEP), p_sequencer.cfg.hub_enabled), UVM_LOW)
  endtask

  protected function usb_ep0_wlength_host_seq new_host_seq(string name, usb_endpoint_cfg control_endpoint);
    usb_ep0_wlength_host_seq host;
    host = usb_ep0_wlength_host_seq::type_id::create(name);
    host.control_endpoint = control_endpoint;
    host.device_address = p_sequencer.cfg.device_address;
    host.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    return host;
  endfunction

  // DEV0 firmware model replies to each request (usb_init_seq service_setup_request).
  protected task run_device();
    usb_init_seq init_sequence;
    usb_ep0_wlength_host_seq host;
    int unsigned request_count;

    init_sequence = usb_init_seq::type_id::create("init_sequence");
    usb_initialize_seq::start_dev0(init_sequence, m_sequencer, this);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Enumeration incomplete")
    end
    host = new_host_seq("dev0_wlength", get_endpoint(0, USB_DIRECTION_OUT));
    host.device_address = p_sequencer.cfg.init_device_address(0);
    host.device_anchor_index = p_sequencer.cfg.init_device_anchor(0);
    host.wlengths = SWEEP;
    host.prior_reference = init_sequence.device_descriptor;
    request_count = init_sequence.serviced_request_count + 1 + $size(SWEEP);
    fork
      host.start(p_sequencer.host_sequencer);
      init_sequence.service_ep0(request_count);
    join
    if (!(host.completed === 1'b1) || !(init_sequence.serviced_request_count === request_count)) begin
      `uvm_fatal("USB_EP0_WLENGTH", "DEV0 wLength sweep incomplete")
    end
  endtask

  // Expected hub device descriptor: slot 0 of an independently built hub image
  // (same factory type that initialization loads into the hub).
  protected function void expected_hub_descriptor(output byte unsigned descriptor[$]);
    usb_hub_image image;
    int unsigned no_csr_offsets[$];

    image = usb_hub_image::type_id::create("expected_hub_image");
    if (!image.build(p_sequencer.cfg.speed, USB_HUB_FIFO_SIZE, no_csr_offsets) || !image.valid ||
        image.descriptor_lengths[0] != usb_init_host_seq::DEVICE_DESCRIPTOR_LENGTH) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Cannot build the expected hub device descriptor")
    end
    descriptor.delete();
    for (int unsigned i = 0; i < usb_init_host_seq::DEVICE_DESCRIPTOR_LENGTH; i++) begin
      descriptor.push_back(image.words[i / 4][8 * (i % 4) +: 8]);
    end
  endfunction

  // The hub hardware answers its own EP0.
  protected task run_hub();
    usb_initialize_seq initialization;
    usb_ep0_wlength_host_seq host;
    usb_ep0_wlength_host_seq recovery;
    usb_unsupported_request_host_seq vendor;

    initialization = usb_initialize_seq::type_id::create("initialization");
    initialization.start(m_sequencer, this);
    if (!initialization.completed) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Hub initialization incomplete")
    end
    host = new_host_seq("hub_wlength", p_sequencer.cfg.ep0_out_cfg);
    host.wlengths = SWEEP;
    expected_hub_descriptor(host.prior_reference);
    host.start(p_sequencer.host_sequencer);
    if (!(host.completed === 1'b1)) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Hub wLength sweep incomplete")
    end
    `uvm_info("USB_EP0_WLENGTH", $sformatf("Hub vendor IN request 0x%02h wLength=0x%04h, expect STALL", VENDOR_REQUEST, VENDOR_WLENGTH), UVM_LOW)
    vendor = usb_unsupported_request_host_seq::type_id::create("hub_vendor_request");
    vendor.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    vendor.device_address = p_sequencer.cfg.device_address;
    vendor.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    vendor.request_direction = svt_usb_types::DEVICE_TO_HOST;
    vendor.request_type = svt_usb_types::VENDOR;
    vendor.unsupported_request = VENDOR_REQUEST;
    vendor.payload_byte_count = VENDOR_WLENGTH;
    vendor.start(p_sequencer.host_sequencer);
    if (!vendor.completed) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Hub vendor request did not complete with STALL")
    end
    recovery = new_host_seq("hub_after_stall", p_sequencer.cfg.ep0_out_cfg);
    recovery.wlengths = '{16'h0012};
    recovery.prior_reference = host.reference;
    recovery.start(p_sequencer.host_sequencer);
    if (!(recovery.completed === 1'b1)) begin
      `uvm_fatal("USB_EP0_WLENGTH", "Hub EP0 did not recover after STALL")
    end
  endtask
endclass
