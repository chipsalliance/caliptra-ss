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

`uvm_analysis_imp_decl(_address_dma)
`uvm_analysis_imp_decl(_address_epoch)

// Predict legal list/data ranges and local translation from the epoch contract; credit only observed, checked, cleaned epochs.
class usb_address_checker extends uvm_component;
  `uvm_component_utils(usb_address_checker)
  uvm_analysis_imp_address_dma #(usb_address_dma_item, usb_address_checker) dma_export;
  uvm_analysis_imp_address_epoch #(usb_address_epoch_item, usb_address_checker) command_export;
  uvm_analysis_port #(usb_address_epoch_item) acknowledgments;
  usb_address_epoch_cfg cfg;
  protected usb_address_epoch_item pending_idle;
  protected usb_address_epoch_item epoch;
  protected bit active_epoch;
  protected bit idle_confirmed;
  protected int unsigned completed_epochs;
  protected longint unsigned list_reads;
  protected longint unsigned list_writes;
  protected longint unsigned data_reads;
  protected longint unsigned data_writes;
  protected longint unsigned in_reads;
  protected longint unsigned out_writes;
  protected logic [31:0] list_ones;
  protected logic [31:0] list_zeroes;
  protected logic [31:0] data_ones;
  protected logic [31:0] data_zeroes;
  protected logic [31:0] epoch_list_observed;
  protected logic [31:0] epoch_data_observed;

  // Build independent analysis endpoints and the serialized acknowledgment stream.
  function new(string name, uvm_component parent);
    super.new(name, parent);
    dma_export = new("dma_export", this);
    command_export = new("command_export", this);
    acknowledgments = new("acknowledgments", this);
    completed_epochs = 0;
    active_epoch = 0;
    idle_confirmed = 0;
    list_ones = 0;
    list_zeroes = 0;
    data_ones = 0;
    data_zeroes = 0;
  endfunction

  // Consume the same immutable plan as the scenario, without any DUT hierarchy access.
  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(usb_address_epoch_cfg)::get(this, "", "cfg", cfg) || cfg == null)
      `uvm_fatal("USB_ADDRESS_SCB", "Address checker requires its typed epoch configuration")
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Address checker starting: source=%0d epochs=4 list_mask=%08h data_mask=%08h",
      cfg.source_id, usb_address_epoch_cfg::LIST_MASK, usb_address_epoch_cfg::DATA_MASK), UVM_LOW)
  endfunction

  // Reply with a new object; never modify a command retained by its producer.
  protected function void acknowledge(usb_address_epoch_item command);
    usb_address_epoch_item reply;
    reply = usb_address_epoch_item::type_id::create("address_ack");
    reply.kind = usb_address_epoch_item::ACK;
    reply.token = command.token;
    reply.epoch = command.epoch;
    acknowledgments.write(reply);
  endfunction

  // Accept one serialized control operation; END cannot stand in for observed DMA or native/data checking.
  function void write_address_epoch(usb_address_epoch_item t);
    uvm_report_server reports;
    int unsigned expected;

    if (t == null || cfg == null) `uvm_fatal("USB_ADDRESS_SCB", "Null address command/configuration")
    case (t.kind)
      usb_address_epoch_item::QUIESCE: begin
        if (pending_idle != null) `uvm_fatal("USB_ADDRESS_SCB", "Only one fresh-idle confirmation may be outstanding")
        idle_confirmed = 0;
        pending_idle = t;
      end
      usb_address_epoch_item::BEGIN_EPOCH: begin
        if (active_epoch || !idle_confirmed || pending_idle != null || t.epoch != completed_epochs ||
            !(t.list_base === cfg.list_base(t.epoch)) || !(t.data_base === cfg.data_base(t.epoch)))
          `uvm_fatal("USB_ADDRESS_SCB", "Epoch must follow fresh quiescence and the sealed legal base plan")
        epoch = t;
        active_epoch = 1;
        idle_confirmed = 0;
        list_reads = 0;
        list_writes = 0;
        data_reads = 0;
        data_writes = 0;
        in_reads = 0;
        out_writes = 0;
        epoch_list_observed = 'x;
        epoch_data_observed = 'x;
        `uvm_info("USB_ADDRESS_SCB", $sformatf("Epoch %0d observation armed: list=%08h data=%08h", t.epoch, t.list_base, t.data_base), UVM_LOW)
        acknowledge(t);
      end
      usb_address_epoch_item::END_EPOCH: begin
        expected = 10 + cfg.random_iterations;
        reports = uvm_report_server::get_server();
        if (!active_epoch || !idle_confirmed || pending_idle != null || t.epoch != epoch.epoch ||
            !(t.checked_transfers === expected) || !(t.host_transfers === expected) || !(t.responses === expected) ||
            t.in_transfers < 5 || t.out_transfers < 5 || !(t.in_transfers + t.out_transfers === expected) ||
            list_reads === 0 || list_writes === 0 || data_reads === 0 || data_writes === 0 || in_reads === 0 || out_writes === 0 ||
            reports.get_severity_count(UVM_ERROR) != 0 || reports.get_severity_count(UVM_FATAL) != 0)
          `uvm_fatal("USB_ADDRESS_SCB", "Epoch lacks completed native/data/cleanup counts, fresh idle, or actual list and IN/OUT DMA observations")
        if (!(epoch_list_observed === epoch.list_base) || !(epoch_data_observed === epoch.data_base))
          `uvm_fatal("USB_ADDRESS_SCB", "Epoch bit credit requires the actual accepted full DMA addresses")
        list_ones |= epoch_list_observed;
        list_zeroes |= (~epoch_list_observed) & usb_address_epoch_cfg::LIST_MASK;
        data_ones |= epoch_data_observed;
        data_zeroes |= (~epoch_data_observed) & usb_address_epoch_cfg::DATA_MASK;
        completed_epochs++;
        active_epoch = 0;
        `uvm_info("USB_ADDRESS_SCB",
          $sformatf("Epoch %0d credited: checked_IN/OUT=%0d/%0d list_R/W=%0d/%0d data_R/W=%0d/%0d bulk_DMA_R/W=%0d/%0d completed=%0d/4",
            t.epoch, t.in_transfers, t.out_transfers, list_reads, list_writes, data_reads, data_writes, in_reads, out_writes, completed_epochs), UVM_LOW)
        if (completed_epochs === usb_address_epoch_cfg::EPOCHS &&
            (!(epoch.list_base === 0) || !(epoch.data_base === 0) ||
             !(list_ones === usb_address_epoch_cfg::LIST_MASK) || !(list_zeroes === usb_address_epoch_cfg::LIST_MASK) ||
             !(data_ones === usb_address_epoch_cfg::DATA_MASK) || !(data_zeroes === usb_address_epoch_cfg::DATA_MASK)))
          `uvm_fatal("USB_ADDRESS_SCB", "Final-zero traffic and both polarities of every implemented base bit are mandatory")
        acknowledge(t);
      end
      default: `uvm_fatal("USB_ADDRESS_SCB", "Unexpected address command kind")
    endcase
  endfunction

  // Check real accepted DMA against full logical ranges and the configured physical aperture, not CSR readback alone.
  function void write_address_dma(usb_address_dma_item t);
    longint unsigned memory_bytes;
    longint unsigned origin;
    longint unsigned offset;
    bit is_list;
    bit is_data;

    if (t == null || t.source_id != cfg.source_id) `uvm_fatal("USB_ADDRESS_SCB", "Missing or foreign DMA source observation")
    if (t.reset_observed) `uvm_fatal("USB_ADDRESS_SCB", "Unexpected reset invalidated the traffic-backed address epoch")
    if (t.request === 1'b1 || t.traffic_active === 1'b1) idle_confirmed = 0;
    if (t.idle_confirmed) begin
      if (pending_idle != null) begin
        idle_confirmed = 1;
        acknowledge(pending_idle);
        pending_idle = null;
      end
      return;
    end
    if (!(t.request === 1'b1 && t.grant === 1'b1)) return;
    if (!active_epoch || epoch == null) `uvm_fatal("USB_ADDRESS_SCB", "Actual DMA occurred outside a declared traffic epoch")
    memory_bytes = 64'(USB_DEV0_RAM_DEPTH) * 8;
    if ($isunknown({t.address, t.write, t.list_program, t.data_program, t.physical_address, t.memory_request, t.memory_write}) ||
        !(t.list_program === epoch.list_base) || !(t.data_program === epoch.data_base) ||
        !(t.memory_request === 1'b1) || !(t.memory_write === t.write) ||
        !(t.physical_address === (t.address & 32'(memory_bytes - 1) & 32'hffff_fff8)))
      `uvm_fatal("USB_ADDRESS_SCB", "Actual DMA programming/address/physical SRAM translation mismatch or invalid observation hookup")
    is_list = 64'(t.address) >= 64'(epoch.list_base) &&
      64'(t.address) < 64'(epoch.list_base) + 64'(USB_DEV0_NBPHYSEP + 2) * 8;
    is_data = 0;
    origin = 64'(epoch.list_base) & (memory_bytes - 1);
    if (64'(t.address) >= 64'(epoch.data_base)) begin
      offset = 64'(t.address) - 64'(epoch.data_base);
      is_data = (offset >= 'h100 && offset < 'h1c0) ||
        (offset >= origin + 'h1000 && offset < origin + 'h1000 + 3 * cfg.packet_bytes) ||
        (offset >= origin + 'h2000 && offset < origin + 'h2000 + 3 * cfg.packet_bytes);
    end
    if (is_list) begin
      epoch_list_observed = t.address & usb_address_epoch_cfg::LIST_MASK;
      if (t.write) list_writes++; else list_reads++;
    end else if (is_data) begin
      epoch_data_observed = t.address & usb_address_epoch_cfg::DATA_MASK;
      if (t.write) data_writes++; else data_reads++;
      if (offset >= origin + 'h1000 && offset < origin + 'h1000 + 3 * cfg.packet_bytes && t.write) out_writes++;
      if (offset >= origin + 'h2000 && offset < origin + 'h2000 + 3 * cfg.packet_bytes && !t.write) in_reads++;
    end else `uvm_fatal("USB_ADDRESS_SCB", $sformatf("DMA address %08h is outside this epoch's actual list/data allocations", t.address))
    if (list_reads + list_writes + data_reads + data_writes === 1)
      `uvm_info("USB_ADDRESS_SCB", $sformatf("First full-address/physical-memory comparison matched for epoch%0d", epoch.epoch), UVM_LOW)
  endfunction

  // Missing epochs, undrained commands or a skipped final-zero epoch must fail even if stimulus ends early.
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (!(completed_epochs === usb_address_epoch_cfg::EPOCHS) || active_epoch || pending_idle != null)
      `uvm_fatal("USB_ADDRESS_SCB", "Address scenario did not drain all four traffic-backed epochs")
  endfunction

  // Report only completed observations, with no numerical RTL-toggle claim.
  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info("USB_ADDRESS_SCB", $sformatf("Final address totals: epochs=%0d/4 list_ones/zeroes=%08h/%08h data_ones/zeroes=%08h/%08h pending=%0d",
      completed_epochs, list_ones, list_zeroes, data_ones, data_zeroes, pending_idle != null), UVM_LOW)
  endfunction
endclass
