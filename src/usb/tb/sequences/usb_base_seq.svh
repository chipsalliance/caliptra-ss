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
// Shared base for every device-side USB sequence. It provides the generic
// mechanics so a scenario sequence expresses only what it is proving. The
// class body is split by function into included files:
//
//   - usb_base_seq_access.svh: native 32-bit AXI transfers, COMBO register
//     accesses through RAL, 64-bit packet-memory rows, and RAL field geometry.
//   - usb_base_seq_endpoint.svh: controller-selected endpoint-list
//     encode/decode, endpoint-configuration-driven entry addressing,
//     per-endpoint INTEN/INTSTAT/EPSKIP control, and bounded CSR polling.
//   - usb_base_seq_filter.svh: AXI USER filter enables and allowlists driven
//     through the filter policy agents.
//
// Scenarios extend this class directly. A scenario that needs another one as a
// precondition (for example enumeration) starts it as a child sequence rather
// than inheriting from it.
class usb_base_seq extends uvm_sequence;
  `uvm_object_utils(usb_base_seq)
  `uvm_declare_p_sequencer(usb_virtual_sequencer)

  localparam logic [31:0] HUB_BASE_ADDR = 32'(usb_compound_pkg::HUB_BASE_ADDR);

  // Default pacing for bounded CSR polls. A caller that needs a different
  // bound passes its own values rather than changing these.
  localparam time EP_POLL_INTERVAL = 100ns;
  localparam time EP_PROGRESS_REPORT_INTERVAL = 20us;

  usb_target_stats_t target_stats[USB_TARGET_COUNT];
  int unsigned ral_memory_writes[USB_TARGET_COUNT];
  int unsigned ral_memory_reads[USB_TARGET_COUNT];

  // Per-sequence controller context; concurrent children never mutate cfg.
  // DEV0 handles describe the common register layout. controller_register()
  // resolves the same named register on DEV1 and verifies field geometry.
  int unsigned device_index = 0;

  // Packet memory belonging to the selected controller.
  function usb_target_e device_sram_target();
    return device_index == 0 ? USB_DEV0_SRAM : USB_DEV1_SRAM;
  endfunction

  // Resolve a canonical DEV0 register against this sequence's controller.
  // Hub/recovery registers and explicitly supplied DEV1 handles are unchanged.
  function uvm_reg controller_register(uvm_reg canonical);
    uvm_reg selected;
    uvm_reg_field fields[$];
    if (device_index == 0 || canonical == null ||
        canonical.get_parent() != p_sequencer.reg_model.combo.dev0_csr) return canonical;
    selected = p_sequencer.reg_model.dev1_csr.get_reg_by_name(canonical.get_name());
    if (selected == null) `uvm_fatal("USB_SEQ", "Selected controller lacks a shared INIT register")
    canonical.get_fields(fields);
    foreach (fields[i]) begin
      uvm_reg_field peer;
      peer = selected.get_field_by_name(fields[i].get_name());
      if (peer == null) `uvm_fatal("USB_SEQ", "Selected controller lacks a shared INIT field")
      if (peer.get_lsb_pos() != fields[i].get_lsb_pos() || peer.get_n_bits() != fields[i].get_n_bits()) begin
        `uvm_fatal("USB_SEQ", "DEV0/DEV1 register field geometry differs; cannot reuse canonical field encoding")
      end
    end
    return selected;
  endfunction

  // Create a sequence with cleared native-access and RAL-memory counters.
  function new(string name = "usb_base_seq");
    super.new(name);
    initialize_target_stats();
  endfunction

  // Fail before sequence traffic starts if the virtual sequencer lacks the
  // register model or any required Avery manager, even for an unused target.
  virtual task pre_start();
    super.pre_start();
    if (p_sequencer == null ||
        p_sequencer.reg_model == null ||
        p_sequencer.cfg == null ||
        p_sequencer.combo_sequencer == null ||
        p_sequencer.dev0_memory_sequencer == null ||
        p_sequencer.dev1_csr_sequencer == null ||
        p_sequencer.dev1_memory_sequencer == null ||
        p_sequencer.host_sequencer == null) begin
      `uvm_fatal("USB_SEQ", "USB virtual sequencer is missing required RAL, configuration, or Avery handles")
    end
    if (device_index > 1 || (device_index == 1 && !p_sequencer.cfg.hub_enabled)) begin
      `uvm_fatal("USB_SEQ", "DEV1 sequence context requires hub mode and device_index 0 or 1")
    end
  endtask

  // Bench-wide bound for one native or RAL access, from usb_env_cfg.
  function time transfer_timeout();
    return p_sequencer.cfg.transfer_timeout;
  endfunction

  // Per-controller EPLISTSTART and DATABUFSTART values that usb_init_seq
  // programs. An unknown ep_list_start selects usb_env_cfg.endpoint_list_base.
  logic [31:0] ep_list_start = 'x;
  logic [31:0] data_buffer_start = '0;

  function logic [31:0] programmed_ep_list_start();
    return $isunknown(ep_list_start) ? p_sequencer.cfg.endpoint_list_base : ep_list_start;
  endfunction

  // The compound structure masks DMA addresses to the packet-RAM range
  // (ip_xxx_3511_hs_mem_compound_structure.a.vhdl AHB_ADDR_INDEX), so a list
  // or buffer is at its DMA address modulo the controller's RAM size.
  function int unsigned packet_ram_bytes();
    return (device_index == 0 ? USB_DEV0_RAM_DEPTH : USB_DEV1_RAM_DEPTH) * (USB_PACKET_RAM_DATA_WIDTH / 8);
  endfunction

  function logic [31:0] packet_ram_offset(logic [31:0] dma_address);
    return dma_address & (packet_ram_bytes() - 1);
  endfunction

  // Per-controller endpoint list base in its packet memory.
  function logic [31:0] endpoint_list_base();
    return packet_ram_offset(programmed_ep_list_start());
  endfunction

  // Packet-memory offset of a buffer; entry offsets are relative to
  // DATABUFSTART (Programmer's Guide 4.2.3).
  function logic [31:0] buffer_address(logic [31:0] buffer_offset);
    return packet_ram_offset(data_buffer_start + buffer_offset);
  endfunction

  // ULPI reports VBUS through RXCMDs, so select ULPI before any VBUS poll.
  // The caller holds a FORCE_NEEDCLK bit so the receiver is awake for the
  // first VBUS RXCMD. Write only PHY_MODE: ULPIDEBUG also holds PHY_ACCESS.
  task select_phy_if();
    logic [31:0] debug;
    logic [31:0] phy_mode;
    if (p_sequencer.cfg.phy_if != USB_PHY_ULPI) return;
    phy_mode = ral_field_mask(p_sequencer.reg_model.combo.hub.ULPIDEBUG.PHY_MODE);
    ral_read32("ULPIDEBUG", p_sequencer.reg_model.combo.hub.ULPIDEBUG, debug);
    if ((debug & phy_mode) === phy_mode) return;
    ral_write32("Select ULPI", p_sequencer.reg_model.combo.hub.ULPIDEBUG, phy_mode);
  endtask

  // ULPI only: wait for the FS termination that DCON requests. The caller
  // holds FORCE_NEEDCLK until this returns; a clock-request gap during the
  // attach writes requests ULPI low power.
  task wait_ulpi_fs_termination();
    if (p_sequencer.cfg.phy_if != USB_PHY_ULPI) return;
    fork begin
      fork
        wait (p_sequencer.usb_20_mac_if.utmi_dut_mac_if.TermSelect === 1'b1);
        begin
          #(p_sequencer.cfg.link_timeout);
          `uvm_fatal("USB_SEQ", $sformatf("ULPI PHY did not select FS termination within %0t", p_sequencer.cfg.link_timeout))
        end
      join_any
      disable fork;
    end join
  endtask

  // ULPI only, hub mode: after hub ENABLE and before the hub VBUS poll, hold
  // hub CONTROL.FORCE_NEEDCLK so the receiver is awake for the first VBUS
  // RXCMD, then select ULPI. control is the caller's CONTROL value.
  task ulpi_hub_prepare(logic [31:0] control);
    if (p_sequencer.cfg.phy_if != USB_PHY_ULPI) return;
    ral_write32("HUB_FORCE_NEEDCLK", p_sequencer.reg_model.combo.hub.CONTROL, control | ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.FORCE_NEEDCLK));
    select_phy_if();
  endtask

  // ULPI only, hub mode: write the DCON value with FORCE_NEEDCLK still held and
  // wait for FS termination. The caller's following CONTROL write (without
  // FORCE_NEEDCLK) releases the clock request.
  task ulpi_hub_connect(logic [31:0] control);
    if (p_sequencer.cfg.phy_if != USB_PHY_ULPI) return;
    ral_write32("HUB_CONNECT_NEEDCLK", p_sequencer.reg_model.combo.hub.CONTROL, control | ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.FORCE_NEEDCLK));
    wait_ulpi_fs_termination();
  endtask

  // Clear accumulated per-target traffic and comparison counts without
  // changing the DUT, register model, or sequencer configuration.
  function void initialize_target_stats();
    foreach (target_stats[target_index]) begin
      target_stats[target_index] = '{default: 0};
      ral_memory_writes[target_index] = 0;
      ral_memory_reads[target_index] = 0;
    end
  endfunction

  `include "sequences/usb_base_seq_access.svh"
  `include "sequences/usb_base_seq_endpoint.svh"
  `include "sequences/usb_base_seq_filter.svh"
endclass

// Run one prepared native request. Each concurrent request uses its own child
// sequence, so Avery's per-item completion waits stay independent. timeout
// bounds this request only; zero selects usb_env_cfg's transfer_timeout, as
// the blocking access helpers use. The configuration is reachable only once
// the sequence has started, so the default is resolved in body().
class usb_axi_single_request_seq extends usb_base_seq;
  `uvm_object_utils(usb_axi_single_request_seq)

  usb_target_e target;
  aaxi_master_tr transaction;
  time timeout = 0;

  function new(string name = "usb_axi_single_request_seq");
    super.new(name);
  endfunction

  task body();
    if (transaction == null) begin
      `uvm_fatal("USB_SEQ", "Child sequence started without a request")
    end
    execute_transaction(target, 32'(transaction.addr), transaction.kind == AAXI_WRITE, transaction, timeout != 0 ? timeout : transfer_timeout());
  endtask
endclass
