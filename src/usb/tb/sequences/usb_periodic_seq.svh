//********************************************************************************
// SPDX-License-Identifier: Apache-2.0
//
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
//********************************************************************************

// Ordinary periodic service in both directions. Reuses EP0 enumeration,
// the native periodic host helper and shared packet-memory ownership checks.
// Deliberately excludes HS high-bandwidth partial/aborted interval semantics.
class usb_periodic_seq extends usb_packet_buffer_seq;
  `uvm_object_utils(usb_periodic_seq)

  int unsigned short_bytes = 13;
  time transfer_timeout = USB_FS_PERIODIC_TRANSFER_TIMEOUT;
  // 1: double-buffer EP1 and move every packet through buffer 1 (EPINUSE selects it).
  int unsigned buffer_select = 0;
  bit completed;

  // Construct the reusable periodic scenario.
  function new(string name = "usb_periodic_seq");
    super.new(name);
  endfunction

  // Prepare one buffer before submitting a native periodically scheduled transfer.
  task service_packet(usb_endpoint_cfg endpoint, int unsigned bytes, logic [7:0] base);
    usb_periodic_host_seq host_sequence;
    usb_ep_entry_t armed;
    logic [31:0] address;

    address = endpoint.direction == USB_DIRECTION_IN ? 32'h2000 : 32'h1000;
    prepare_packet_buffer(address, endpoint.max_packet_size, bytes, base, endpoint.direction == USB_DIRECTION_IN);
    clear_endpoint_interrupt(endpoint);
    if (buffer_select != 0) begin
      // Hardware toggles the selection after each packet; select buffer 1 again.
      ral_write32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, endpoint.csr_bit_mask());
    end
    // Keep OUT capacity above a short payload so residual ownership is checked.
    arm_endpoint(endpoint, endpoint.direction == USB_DIRECTION_OUT ? endpoint.max_packet_size : bytes, address, armed, buffer_select);
    host_sequence = usb_periodic_host_seq::type_id::create("host_sequence");
    host_sequence.target_endpoint = endpoint;
    host_sequence.speed = p_sequencer.cfg.speed;
    host_sequence.device_address = p_sequencer.cfg.init_device_address(0);
    host_sequence.payload_byte_count = bytes;
    host_sequence.payload_base = base;
    host_sequence.transfer_timeout = transfer_timeout;
    host_sequence.transfer_label = $sformatf("%s %s bytes=%0d", endpoint.transfer_type.name(), endpoint.short_name(), bytes);
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) `uvm_fatal("USB_PERIODIC", "Native periodic transfer incomplete")
    wait_for_endpoint_interrupt(endpoint, transfer_timeout);
    check_packet_retired(endpoint, armed, bytes, transfer_timeout, "Periodic packet", buffer_select);
    check_packet_buffer(address, endpoint.max_packet_size, bytes, base, endpoint.direction == USB_DIRECTION_IN, "Periodic packet");
  endtask

  // Enumerate, then cover full and odd short packets in each direction.
  virtual task body();
    usb_init_seq init_sequence;
    usb_endpoint_cfg in_endpoint;
    usb_endpoint_cfg out_endpoint;

    completed = 1'b0;
    `uvm_info("USB_PERIODIC", "Starting ordinary periodic scenario; running shared enumeration", UVM_LOW)
    init_sequence = usb_init_seq::type_id::create("init_sequence");
    usb_initialize_seq::start_dev0(init_sequence, m_sequencer, this);
    if (!init_sequence.completed) `uvm_fatal("USB_PERIODIC", "Enumeration incomplete")
    in_endpoint = get_endpoint(1, USB_DIRECTION_IN);
    out_endpoint = get_endpoint(1, USB_DIRECTION_OUT);
    if (!(in_endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) ||
        in_endpoint.transfer_type != out_endpoint.transfer_type ||
        short_bytes == 0 || short_bytes >= in_endpoint.max_packet_size || short_bytes >= out_endpoint.max_packet_size) begin
      `uvm_fatal("USB_PERIODIC", "Require ordinary periodic IN/OUT endpoints and a useful short payload")
    end
    enable_endpoint_interrupt(in_endpoint);
    enable_endpoint_interrupt(out_endpoint);
    if (buffer_select != 0) begin
      ral_write32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, in_endpoint.csr_bit_mask() | out_endpoint.csr_bit_mask());
      `uvm_info("USB_PERIODIC", "EP1 IN/OUT double-buffered; all packets use buffer 1", UVM_LOW)
    end
    service_packet(in_endpoint, in_endpoint.max_packet_size, 8'h91);
    service_packet(out_endpoint, out_endpoint.max_packet_size, 8'h21);
    service_packet(in_endpoint, short_bytes, 8'hb1);
    service_packet(out_endpoint, short_bytes, 8'h41);
    completed = 1'b1;
    `uvm_info("USB_PERIODIC", "Full/short IN and OUT packets verified under native periodic scheduling", UVM_LOW)
  endtask
endclass
