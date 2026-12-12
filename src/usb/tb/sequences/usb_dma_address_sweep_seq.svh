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
//
// DMA base-address sweep on DEV0 and DEV1 (hub topology).
//
// Epochs program EPLISTSTART / DATABUFSTART to 0, a 0x55 pattern, its
// complement, and 0 again, so every implemented base bit toggles both ways.
// DATABUFSTART implements only bits [31:17] (usbhsd.rdl DA_BUF, DALB = 17).
//
// Each move follows Programmer's Guide 4.1: firmware clears DCON and DEV_EN,
// rebuilds the endpoint list at the new base and reprograms both registers
// while the device is disconnected, then sets them again; the host resets the
// hub port and re-enumerates the device (usb_init_seq). The other device keeps
// its bases.
//
// After every move both devices run checked traffic: a multi-packet bulk OUT
// and bulk IN on EP1 (payload and descriptor writeback checked at the new
// list) and an EPSKIP of an armed EP1 OUT buffer. The previous list is filled
// with a canary that must stay unchanged, so a DMA access through a stale
// base is detected.
class usb_dma_address_sweep_seq extends usb_base_seq;
  `uvm_object_utils(usb_dma_address_sweep_seq)

  localparam int unsigned EPOCHS = 4;
  localparam logic [31:0] DATA_BUFFER_MASK = 32'hfffe_0000;
  localparam logic [31:0] CANARY = 32'h6a5a_5a5a;

  bit completed;
  int unsigned transfer_bytes = 1000;
  time device_timeout = 2ms;

  // Epoch e programs list_plan[e] / data_plan[e]; buffers use the offsets below
  // (relative to DATABUFSTART), chosen clear of EP0 (0x100-0x1bf) and of the
  // list at that epoch (packet-RAM offsets 0x0000, 0x5500, 0xaa00, 0x0000).
  // Epochs 1 and 2 add 0x10000 so the top addr_offset bit (DMA address bit 16)
  // toggles too; the packet RAM sees the same location.
  logic [31:0] list_plan[EPOCHS] = '{32'h0000_0000, 32'h5555_5500, 32'haaaa_aa00, 32'h0000_0000};
  logic [31:0] data_plan[EPOCHS] = '{32'h0000_0000, 32'h5554_0000, 32'haaaa_0000, 32'h0000_0000};
  logic [31:0] out_plan[EPOCHS] = '{32'h0000_0400, 32'h0001_d500, 32'h0001_2a40, 32'h0000_0400};
  logic [31:0] in_plan[EPOCHS] = '{32'h0000_0c00, 32'h0001_e5c0, 32'h0001_1a00, 32'h0000_0c00};
  logic [31:0] skip_plan[EPOCHS] = '{32'h0000_1400, 32'h0001_f800, 32'h0001_0800, 32'h0000_1400};

  usb_hub_init_seq hub_initialization;
  usb_init_seq controllers[2];
  usb_endpoint_cfg ep1_in;
  usb_endpoint_cfg ep1_out;

  function new(string name = "usb_dma_address_sweep_seq");
    super.new(name);
  endfunction

  function logic [7:0] payload_base(int unsigned index, int unsigned epoch, usb_direction_e direction);
    return 8'h10 + 8'(index * 8'h40) + 8'(epoch * 8'h08) + (direction == USB_DIRECTION_IN ? 8'h20 : 8'h00);
  endfunction

  task run_initialization();
    hub_initialization = usb_hub_init_seq::type_id::create("initialization", null, get_full_name());
    for (int unsigned index = 0; index < 2; index++) begin
      controllers[index] = usb_init_seq::type_id::create($sformatf("dev%0d_init", index), null, {get_full_name(), ".initialization"});
      controllers[index].device_index = index;
      controllers[index].copy_fixture_configuration(hub_initialization);
      hub_initialization.controller_initializers[index] = controllers[index];
    end
    hub_initialization.start(p_sequencer, this);
    if (!hub_initialization.completed || hub_initialization.initialized_devices !== 2'b11) begin
      `uvm_fatal("USB_DMA_SWEEP", "Hub INIT must initialize both device controllers")
    end
  endtask

  // Programmer's Guide 4.1: disconnect, move the list and both bases, then
  // reconnect; usb_init_seq rebuilds the list and the host re-enumerates.
  task move_device(int unsigned index, int unsigned epoch);
    usb_init_seq fw;
    logic [31:0] old_list;
    bit [1:0] connected;

    fw = controllers[index];
    old_list = fw.endpoint_list_base();
    `uvm_info("USB_DMA_SWEEP", $sformatf("Epoch %0d: DEV%0d disconnect; EPLISTSTART 0x%08h -> 0x%08h, DATABUFSTART 0x%08h -> 0x%08h",
      epoch, index, fw.programmed_ep_list_start(), list_plan[epoch], fw.data_buffer_start, data_plan[epoch]), UVM_LOW)
    // Programmer's Guide 4.1: clear DCON and DEV_EN together in one write.
    fw.write_devcmdstat(0);
    connected = 2'b11;
    connected[index] = 1'b0;
    #1us;
    hub_initialization.run_hub_operation(usb_hub_init_host_seq::AUDIT_PORTS, connected, connected);
    fw.ep_list_start = list_plan[epoch];
    fw.data_buffer_start = data_plan[epoch];
    // Plant the canary while disconnected, before the new list is written, so
    // it also guards the first DMA accesses of the re-enumeration.
    if (old_list != fw.endpoint_list_base()) begin
      for (int unsigned offset = 0; offset < p_sequencer.cfg.endpoint_list_bytes(); offset += 4) begin
        fw.write32(fw.device_sram_target(), old_list + offset, CANARY ^ offset);
      end
    end
    fw.start(p_sequencer, this);
    if (!fw.completed) begin
      `uvm_fatal("USB_DMA_SWEEP", $sformatf("Epoch %0d: DEV%0d re-enumeration returned incomplete", epoch, index))
    end
    hub_initialization.run_hub_operation(usb_hub_init_host_seq::AUDIT_PORTS, 2'b11, 2'b11);
    check_bases(index, epoch);
  endtask

  task check_bases(int unsigned index, int unsigned epoch);
    logic [31:0] list_value;
    logic [31:0] data_value;

    controllers[index].ral_read32("EPLISTSTART", p_sequencer.reg_model.combo.dev0_csr.EPLISTSTART, list_value);
    controllers[index].ral_read32("DATABUFSTART", p_sequencer.reg_model.combo.dev0_csr.DATABUFSTART, data_value);
    if (list_value !== list_plan[epoch] || data_value !== (data_plan[epoch] & DATA_BUFFER_MASK)) begin
      `uvm_fatal("USB_DMA_SWEEP", $sformatf("Epoch %0d: DEV%0d EPLISTSTART=0x%08h DATABUFSTART=0x%08h, expected 0x%08h 0x%08h",
        epoch, index, list_value, data_value, list_plan[epoch], data_plan[epoch] & DATA_BUFFER_MASK))
    end
  endtask

  // The previous list (if moved) must hold the canary: no DMA through a stale base.
  task check_canary(int unsigned index, logic [31:0] old_list);
    logic [31:0] word;

    for (int unsigned offset = 0; offset < p_sequencer.cfg.endpoint_list_bytes(); offset += 4) begin
      controllers[index].read32(controllers[index].device_sram_target(), old_list + offset, word);
      if (word !== (CANARY ^ offset)) begin
        `uvm_fatal("USB_DMA_SWEEP", $sformatf("DEV%0d stale list word 0x%04h changed to 0x%08h", index, old_list + offset, word))
      end
    end
  endtask

  function usb_dual_dev_ep_host_seq host_transfer(int unsigned index, usb_endpoint_cfg endpoint, int unsigned epoch, string label);
    usb_dual_dev_ep_host_seq transfer;

    transfer = usb_dual_dev_ep_host_seq::type_id::create(label);
    transfer.transfer_label = label;
    transfer.device_anchor_index = p_sequencer.cfg.init_device_anchor(index);
    transfer.device_address = p_sequencer.cfg.init_device_address(index);
    transfer.set_endpoint(endpoint);
    transfer.payload_byte_count = transfer_bytes;
    transfer.payload_base = payload_base(index, epoch, endpoint.direction);
    transfer.transfer_timeout = device_timeout;
    return transfer;
  endfunction

  // usb_dma raises INTSTAT and self-clears EPSKIP before the descriptor
  // writeback is granted, so wait for Active = 0 in the list first.
  task wait_writeback(int unsigned index, usb_endpoint_cfg endpoint, string label);
    usb_ep_entry_t active_mask;
    logic [31:0] observed;

    active_mask = '0;
    active_mask.active = 1'b1;
    controllers[index].poll_csr_bits(.label(label), .register_handle(null), .mask(active_mask), .want_set(1'b0),
      .timeout(device_timeout), .final_value(observed), .endpoint(endpoint));
  endtask

  // The writeback at the current list must match the armed word with
  // Active = 0, NBytes = 0 and the offset advanced by the bytes moved in
  // 64-byte units (Programmer's Guide 4.2.3), so a corrupted offset bit
  // (including DMA address bit 16, which packet RAM masks) is detected. The
  // host transfer ends on its own handshake, before the DUT writeback.
  task check_retired(int unsigned index, usb_endpoint_cfg endpoint, usb_ep_entry_t armed, string label);
    usb_ep_entry_t expected;

    expected = armed;
    expected.active = 1'b0;
    expected.nbytes = 0;
    expected.buffer_offset += (transfer_bytes + 63) / 64;
    controllers[index].wait_for_endpoint_interrupt(endpoint, device_timeout);
    wait_writeback(index, endpoint, {label, " writeback"});
    controllers[index].check_endpoint_entry_writeback(endpoint, expected,
      $sformatf("%s writeback at list 0x%04h", label, controllers[index].endpoint_list_base()));
  endtask

  task traffic(int unsigned index, int unsigned epoch);
    usb_init_seq fw;
    usb_dual_dev_ep_host_seq transfer;
    usb_ep_entry_t out_entry;
    usb_ep_entry_t in_entry;
    usb_ep_entry_t skip_entry;
    logic [7:0] base;
    logic [31:0] word;
    string label;

    fw = controllers[index];
    label = $sformatf("Epoch %0d DEV%0d", epoch, index);
    fw.check_buffer_clear_of_endpoint_list("OUT", out_plan[epoch], transfer_bytes);
    fw.check_buffer_clear_of_endpoint_list("IN", in_plan[epoch], transfer_bytes);
    fw.check_buffer_clear_of_endpoint_list("Skip", skip_plan[epoch], 64);

    fw.fill_endpoint_buffer(out_plan[epoch], transfer_bytes, 32'hdede_dede);
    fw.arm_endpoint(ep1_out, transfer_bytes, out_plan[epoch], out_entry);
    transfer = host_transfer(index, ep1_out, epoch, {label, " bulk OUT"});
    transfer.start(p_sequencer.host_sequencer);
    check_retired(index, ep1_out, out_entry, {label, " bulk OUT"});
    base = payload_base(index, epoch, USB_DIRECTION_OUT);
    for (int unsigned offset = 0; offset < transfer_bytes; offset += 4) begin
      fw.read32(fw.device_sram_target(), fw.buffer_address(out_plan[epoch] + offset), word);
      for (int unsigned lane = 0; lane < 4 && offset + lane < transfer_bytes; lane++) begin
        if (word[8 * lane +: 8] !== usb_dual_dev_ep_host_seq::stream_byte(base, offset + lane)) begin
          `uvm_fatal("USB_DMA_SWEEP", $sformatf("%s bulk OUT byte %0d is 0x%02h, expected 0x%02h", label, offset + lane,
            word[8 * lane +: 8], usb_dual_dev_ep_host_seq::stream_byte(base, offset + lane)))
        end
      end
    end

    base = payload_base(index, epoch, USB_DIRECTION_IN);
    for (int unsigned offset = 0; offset < transfer_bytes; offset += 4) begin
      word = 0;
      for (int unsigned lane = 0; lane < 4 && offset + lane < transfer_bytes; lane++) begin
        word[8 * lane +: 8] = usb_dual_dev_ep_host_seq::stream_byte(base, offset + lane);
      end
      fw.write32(fw.device_sram_target(), fw.buffer_address(in_plan[epoch] + offset), word);
    end
    fw.arm_endpoint(ep1_in, transfer_bytes, in_plan[epoch], in_entry);
    transfer = host_transfer(index, ep1_in, epoch, {label, " bulk IN"});
    transfer.start(p_sequencer.host_sequencer);
    check_retired(index, ep1_in, in_entry, {label, " bulk IN"});

    // EPSKIP reads the list through its own base mux (dma_ep_skip_list_start)
    // and clears only Active (usb_dma.m.vhdl skip writeback).
    fw.arm_endpoint(ep1_out, 64, skip_plan[epoch], skip_entry);
    fw.request_endpoint_skip(ep1_out);
    fw.wait_for_endpoint_skip_clear(ep1_out, device_timeout);
    fw.wait_for_endpoint_interrupt(ep1_out, device_timeout);
    wait_writeback(index, ep1_out, {label, " EPSKIP writeback"});
    skip_entry.active = 1'b0;
    fw.check_endpoint_entry_writeback(ep1_out, skip_entry, $sformatf("%s EPSKIP writeback at list 0x%04h", label, fw.endpoint_list_base()));
    `uvm_info("USB_DMA_SWEEP", $sformatf("%s traffic checked at list 0x%08h, data 0x%08h", label, fw.programmed_ep_list_start(), fw.data_buffer_start), UVM_LOW)
  endtask

  virtual task body();
    logic [31:0] old_list[2];

    completed = 0;
    run_initialization();
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    for (int unsigned index = 0; index < 2; index++) begin
      check_bases(index, 0);
      traffic(index, 0);
    end
    for (int unsigned epoch = 1; epoch < EPOCHS; epoch++) begin
      for (int unsigned index = 0; index < 2; index++) begin
        old_list[index] = controllers[index].endpoint_list_base();
        move_device(index, epoch);
        for (int unsigned peer = 0; peer <= index; peer++) begin
          traffic(peer, epoch);
        end
        if (index == 0) begin
          traffic(1, epoch - 1);
        end
      end
      for (int unsigned index = 0; index < 2; index++) begin
        if (old_list[index] != controllers[index].endpoint_list_base()) begin
          check_canary(index, old_list[index]);
        end
      end
    end
    completed = 1;
    `uvm_info("USB_DMA_SWEEP", "DMA base sweep complete: both devices returned to EPLISTSTART = DATABUFSTART = 0", UVM_LOW)
  endtask
endclass
