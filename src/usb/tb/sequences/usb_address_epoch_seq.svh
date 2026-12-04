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

// Compose owned list relocation with the existing checked bulk executor; enumerate once and retain the configured native peer.
class usb_address_epoch_seq extends usb_base_seq;
  `uvm_object_utils(usb_address_epoch_seq)
  bit completed;
  protected int unsigned token;
  protected logic [31:0] owned_words[$];
  protected usb_init_seq initialized_context;
  protected usb_address_virtual_sequencer address_sequencer;
  protected bit ep0_drained;

  // Construct through the factory so alternate native traffic/check policies remain replaceable.
  function new(string name = "usb_address_epoch_seq");
    super.new(name);
    token = 0;
  endfunction

  // Serialize one TLM control operation and await its matching checker acknowledgment under a finite bound.
  task command(usb_address_epoch_item::kind_e kind, int unsigned epoch, usb_transfer_length_seq traffic = null);
    usb_address_epoch_item request;
    usb_address_epoch_item reply;
    bit received;
    time bound;

    request = usb_address_epoch_item::type_id::create("epoch_command");
    request.kind = kind;
    request.token = ++token;
    request.epoch = epoch;
    request.list_base = p_sequencer.cfg.address_epochs.list_base(epoch);
    request.data_base = p_sequencer.cfg.address_epochs.data_base(epoch);
    if (traffic != null) begin
      request.checked_transfers = traffic.checked_cases;
      request.host_transfers = traffic.host_completions;
      request.responses = traffic.routed_responses;
      request.in_transfers = 5 + traffic.direction_hits[USB_DIRECTION_IN];
      request.out_transfers = 5 + traffic.direction_hits[USB_DIRECTION_OUT];
    end
    bound = p_sequencer.cfg.address_epochs.command_timeout;
    received = 0;
    address_sequencer.address_commands.write(request);
    fork
      begin
        fork
          begin address_sequencer.address_status.get(reply); received = 1; end
          begin #(bound); end
        join_any
        disable fork;
      end
    join
    if (!received || reply == null || !(reply.kind === usb_address_epoch_item::ACK) ||
        !(reply.token === request.token) || !(reply.epoch === epoch))
      `uvm_fatal("USB_ADDRESS_SEQ", "Missing or foreign address-checker acknowledgment")
  endtask

  // Native completion proves the final data/status stages; Active0 and stability prove software ownership without cursor/residual arithmetic.
  task require_owned_ep0();
    usb_ep_entry_t in_entry;
    usb_ep_entry_t out_entry;
    usb_ep_entry_t stable_in;
    usb_ep_entry_t stable_out;

    read_endpoint_entry(initialized_context.ep0_in_endpoint, in_entry);
    read_endpoint_entry(initialized_context.ep0_out_endpoint, out_entry);
    read_endpoint_entry(initialized_context.ep0_in_endpoint, stable_in);
    read_endpoint_entry(initialized_context.ep0_out_endpoint, stable_out);
    if ($isunknown({in_entry,out_entry,stable_in,stable_out}) ||
        !(in_entry.active === 1'b0) || !(out_entry.active === 1'b0) ||
        !(stable_in === in_entry) || !(stable_out === out_entry))
      `uvm_fatal("USB_ADDRESS_EP0", "Joined final control requires known, retired and stable EP0 data/status commands")
  endtask

  // Drain only completed initial control work, with SOFs still running; shared init/default consumers are unchanged.
  task drain_initial_ep0();
    usb_ep_entry_t active_mask;
    logic [31:0] observed;
    logic [31:0] pending;
    logic [31:0] in_mask;
    logic [31:0] out_mask;
    int unsigned in_acks;
    int unsigned out_acks;
    bit drained;
    bit late_reported;
    time bound;
    realtime deadline;
    realtime next_late_report;

    if (initialized_context == null || !(initialized_context.completed === 1'b1) ||
        !(initialized_context.host_scenario_completed === 1'b1) ||
        !(initialized_context.serviced_request_count === initialized_context.expected_setup_request_count()) ||
        initialized_context.ep0_in_endpoint == null || initialized_context.ep0_out_endpoint == null || ep0_drained) begin
      `uvm_fatal("USB_ADDRESS_EP0", "EP0 drain requires the joined native control/response and completed init service exactly once")
      return;
    end
    active_mask = '0;
    active_mask.active = 1'b1;
    in_mask = endpoint_intstat_mask(initialized_context.ep0_in_endpoint);
    out_mask = endpoint_intstat_mask(initialized_context.ep0_out_endpoint);
    bound = p_sequencer.cfg.control_transfer_timeout;
    if (bound === 0) begin
      `uvm_fatal("USB_ADDRESS_EP0", "Completed EP0 drain requires a finite positive control bound")
      return;
    end
    deadline = $realtime + bound;
    drained = 0;
    in_acks = 0;
    out_acks = 0;
    late_reported = 0;
    next_late_report = $realtime + EP_PROGRESS_REPORT_INTERVAL;
    `uvm_info("USB_ADDRESS_EP0",
      $sformatf("Native control/response and service joined: requests=%0d; waiting for final EP0 IN/OUT ownership before IRQ acknowledgment, bound=%0t",
        initialized_context.serviced_request_count, bound), UVM_LOW)
    fork
      begin
        fork
          begin
            poll_csr_bits(.label("Final EP0 IN ownership"), .register_handle(null), .mask(active_mask), .want_set(1'b0),
              .timeout(bound), .final_value(observed), .endpoint(initialized_context.ep0_in_endpoint));
            poll_csr_bits(.label("Final EP0 OUT status ownership"), .register_handle(null), .mask(active_mask), .want_set(1'b0),
              .timeout(bound), .final_value(observed), .endpoint(initialized_context.ep0_out_endpoint));
            require_owned_ep0();
            `uvm_info("USB_ADDRESS_EP0", "Final EP0 data/status commands retired and stable; waiting for and acknowledging their completion IRQs", UVM_LOW)
            // Each helper observes its single completion bit before its single-bit W1C; do not use reduction-OR as an all-bits wait.
            wait_for_endpoint_interrupt(initialized_context.ep0_in_endpoint, bound);
            in_acks++;
            wait_for_endpoint_interrupt(initialized_context.ep0_out_endpoint, bound);
            out_acks++;
            ral_read32("Completed EP0 IRQ readback", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
            forever begin
              if ($isunknown(pending & (in_mask | out_mask))) `uvm_fatal("USB_ADDRESS_EP0", "Unknown completed EP0 IRQ readback")
              require_owned_ep0();
              if ((pending & in_mask) !== 0) begin
                clear_endpoint_interrupt(initialized_context.ep0_in_endpoint);
                in_acks++;
              end
              if ((pending & out_mask) !== 0) begin
                clear_endpoint_interrupt(initialized_context.ep0_out_endpoint);
                out_acks++;
              end
              ral_read32("Targeted EP0 W1C readback", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
              if ($isunknown(pending & (in_mask | out_mask))) `uvm_fatal("USB_ADDRESS_EP0", "Unknown targeted EP0 W1C readback")
              command(usb_address_epoch_item::QUIESCE, 0);
              ral_read32("Completed EP0 IRQ after fresh idle", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
              if ((pending & (in_mask | out_mask)) === 0) break;
              if (!late_reported || $realtime >= next_late_report) begin
                `uvm_info("USB_ADDRESS_EP0", $sformatf("Observed late completed EP0 IRQ=%08h; revalidating ownership before targeted drain",
                  pending & (in_mask | out_mask)), UVM_LOW)
                late_reported = 1;
                next_late_report = $realtime + EP_PROGRESS_REPORT_INTERVAL;
              end
            end
            require_owned_ep0();
            drained = usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin #(bound); end
        join_any
        disable fork;
      end
    join
    if (!drained) begin
      `uvm_fatal("USB_ADDRESS_EP0", "Final EP0 ownership/completion IRQ drain did not settle within the configured control-completion bound")
      return;
    end
    ep0_drained = 1;
    `uvm_info("USB_ADDRESS_EP0", $sformatf("Completed EP0 work drained: IN_acks=%0d OUT_acks=%0d readback=0 ownership_stable=1 fresh_idle=1",
      in_acks, out_acks), UVM_LOW)
  endtask

  // Every rewritten descriptor must already be software-owned; disconnect or a fixed delay is not ownership proof.
  task snapshot_owned_list();
    logic [31:0] word_value;
    logic [31:0] pending;
    logic [31:0] ep_mask;

    owned_words.delete();
    `uvm_info("USB_ADDRESS_SEQ", "Native bulk and SOF service joined; checking every old list word, EPSKIP and endpoint IRQ before relocation", UVM_LOW)
    for (int unsigned offset = 0; offset < p_sequencer.cfg.endpoint_list_bytes(); offset += 4) begin
      read32(USB_DEV0_SRAM, endpoint_list_base() + offset, word_value);
      if ($isunknown(word_value) || (offset != 4 && offset != 12 && !(word_value[31] === 1'b0)))
        `uvm_fatal("USB_ADDRESS_SEQ", "Cannot relocate an unknown or hardware-owned endpoint command")
      owned_words.push_back(word_value);
    end
    ral_read32("Address quiesce EPSKIP", p_sequencer.reg_model.combo.dev0_csr.EPSKIP, pending);
    if (!(pending === 0)) `uvm_fatal("USB_ADDRESS_SEQ", "Pending endpoint skip prevents address reconfiguration")
    ep_mask = (32'hffff_ffff >> (32 - (USB_DEV0_NBPHYSEP + 2)));
    ral_read32("Address quiesce INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, pending);
    if (!((pending & ep_mask) === 0)) `uvm_fatal("USB_ADDRESS_SEQ", "Pending endpoint IRQ prevents address reconfiguration")
    `uvm_info("USB_ADDRESS_SEQ", $sformatf("All %0d old list words checked/owned; skip and endpoint IRQ state clear", owned_words.size()), UVM_LOW)
  endtask

  // Rewrite only after ownership/idle proof; preserve endpoint state and keep physical CPU translation explicit.
  task relocate_owned_list(int unsigned epoch);
    usb_address_epoch_cfg plan;
    logic [31:0] list_value;
    logic [31:0] data_value;
    logic [31:0] physical;
    logic [31:0] observed_list;
    logic [31:0] observed_data;

    plan = p_sequencer.cfg.address_epochs;
    list_value = plan.list_base(epoch);
    data_value = plan.data_base(epoch);
    physical = list_value & (32'(USB_DEV0_RAM_DEPTH * 8) - 1);
    if ((list_value & ~usb_address_epoch_cfg::LIST_MASK) != 0 || (data_value & ~usb_address_epoch_cfg::DATA_MASK) != 0 ||
        physical + p_sequencer.cfg.endpoint_list_bytes() > USB_DEV0_RAM_DEPTH * 8 ||
        owned_words.size() * 4 != p_sequencer.cfg.endpoint_list_bytes())
      `uvm_fatal("USB_ADDRESS_SEQ", "Address plan/list snapshot cannot be represented in the configured CPU/RAM aperture")
    for (int unsigned index = 0; index < owned_words.size(); index++) begin
      write32(USB_DEV0_SRAM, physical + index * 4, owned_words[index]);
      expect32(USB_DEV0_SRAM, physical + index * 4, owned_words[index]);
    end
    ral_write32("Epoch EPLISTSTART", p_sequencer.reg_model.combo.dev0_csr.EPLISTSTART, list_value);
    ral_write32("Epoch DATABUFSTART", p_sequencer.reg_model.combo.dev0_csr.DATABUFSTART, data_value);
    p_sequencer.cfg.endpoint_list_base = physical;
    p_sequencer.cfg.address_list_base = list_value;
    p_sequencer.cfg.address_data_base = data_value;
    check_packet_layout_registers("Owned epoch relocation", list_value, data_value, observed_list, observed_data);
    `uvm_info("USB_ADDRESS_SEQ", $sformatf("Owned relocation complete: epoch=%0d logical_list=%08h data_page=%08h CPU_list=%08h",
      epoch, p_sequencer.cfg.address_list_base, p_sequencer.cfg.address_data_base, physical), UVM_LOW)
  endtask

  // Capture public native and raw DUT state without claiming that two snapshots prove uninterrupted continuity.
  task boundary_snapshot(string marker, int unsigned epoch);
    svt_configuration base_cfg;
    svt_usb_configuration native_cfg;
    svt_usb_status native_status;
    logic [31:0] dut_command;

    p_sequencer.host_sequencer.get_cfg(base_cfg);
    native_status = p_sequencer.host_sequencer.get_shared_status(this);
    if (!$cast(native_cfg, base_cfg) || native_cfg == null || native_status == null) begin
      `uvm_fatal("USB_ADDRESS_TIMING", "Native configuration/status unavailable for boundary diagnostics")
      return;
    end
    ral_read32("Address timing DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, dut_command);
    `uvm_info("USB_ADDRESS_TIMING",
      $sformatf("%s epoch=%0d time_ns=%0.3f native_link=%s native_power=%s configured_tinactivity_ps=%0.0f DUT_DEVCMDSTAT=%08h",
        marker, epoch, $realtime / 1ns, native_status.link_usb_20_state.name(), native_status.link_usb_20_power_state.name(),
        native_cfg.tinactivity, dut_command), UVM_LOW)
  endtask

  // Bound owned relocation and report real timing/state; watchdog success alone is not native/DUT continuity proof.
  task boundary(int unsigned epoch, usb_transfer_length_seq traffic);
    usb_address_sof_seq sof;
    bit finished;
    time bound;
    realtime deadline;
    realtime started_at;
    realtime off_joined_at;
    realtime on_joined_at;

    bound = p_sequencer.cfg.address_epochs.reconfigure_timeout;
    if (!ep0_drained) `uvm_fatal("USB_ADDRESS_SEQ", "Initial completed EP0 work must be drained before the all-endpoint boundary")
    boundary_snapshot("PRE_STOP", epoch);
    started_at = $realtime;
    deadline = started_at + bound;
    off_joined_at = 0;
    on_joined_at = 0;
    finished = 0;
    `uvm_info("USB_ADDRESS_SEQ", $sformatf("Epoch %0d traffic complete; stopping SOFs for bounded owned relocation, limit=%0t", epoch, bound), UVM_LOW)
    fork
      begin
        fork
          begin
            sof = usb_address_sof_seq::type_id::create("stop_epoch_sofs");
            sof.turn_on = 0;
            sof.service_timeout = bound;
            sof.start(p_sequencer.host_sequencer);
            if (!(sof.completed === 1'b1)) `uvm_fatal("USB_ADDRESS_SEQ", "SOF stop companion incomplete")
            off_joined_at = $realtime;
            snapshot_owned_list();
            command(usb_address_epoch_item::QUIESCE, epoch);
            for (int unsigned index = 0; index < owned_words.size(); index++)
              expect32(USB_DEV0_SRAM, endpoint_list_base() + index * 4, owned_words[index]);
            command(usb_address_epoch_item::END_EPOCH, epoch, traffic);
            if (epoch + 1 < usb_address_epoch_cfg::EPOCHS) begin
              relocate_owned_list(epoch + 1);
              command(usb_address_epoch_item::BEGIN_EPOCH, epoch + 1);
              sof = usb_address_sof_seq::type_id::create("restart_epoch_sofs");
              sof.turn_on = 1;
              sof.service_timeout = bound;
              sof.start(p_sequencer.host_sequencer);
              if (!(sof.completed === 1'b1)) `uvm_fatal("USB_ADDRESS_SEQ", "SOF restart companion incomplete")
              on_joined_at = $realtime;
            end
            boundary_snapshot("POST_BOUNDARY", epoch);
            finished = usb_time_ps($realtime) < usb_time_ps(deadline);
          end
          begin
            #(bound);
            if (sof != null) sof.kill();
          end
        join_any
        disable fork;
      end
    join
    if (!finished) `uvm_fatal("USB_ADDRESS_SEQ", "Owned address relocation exceeded its configured reconfiguration deadline")
    `uvm_info("USB_ADDRESS_TIMING",
      $sformatf("Boundary joined: epoch=%0d start/off/on_ns=%0.3f/%0.3f/%0.3f elapsed_ns=%0.3f restarted=%0b; bus-idle/continuity require native traces",
        epoch, started_at / 1ns, off_joined_at / 1ns, on_joined_at / 1ns, ($realtime - started_at) / 1ns,
        epoch + 1 < usb_address_epoch_cfg::EPOCHS), UVM_LOW)
  endtask

  // Each epoch retains the full existing directed/random IN/OUT checks; final-zero traffic is a real fourth epoch.
  task body();
    usb_transfer_length_seq traffic;
    logic [31:0] actual_list;
    logic [31:0] actual_data;
    int unsigned total;

    completed = 0;
    total = 0;
    ep0_drained = 0;
    if (p_sequencer.cfg.address_epochs == null) `uvm_fatal("USB_ADDRESS_SEQ", "Missing sealed epoch plan")
    if (!$cast(address_sequencer, p_sequencer)) `uvm_fatal("USB_ADDRESS_SEQ", "Address sequence requires its extended TLM sequencer")
    command(usb_address_epoch_item::QUIESCE, 0);
    command(usb_address_epoch_item::BEGIN_EPOCH, 0);
    for (int unsigned epoch = 0; epoch < usb_address_epoch_cfg::EPOCHS; epoch++) begin
      traffic = usb_transfer_length_seq::type_id::create($sformatf("epoch_%0d_bulk", epoch));
      traffic.random_iterations = p_sequencer.cfg.address_epochs.random_iterations;
      traffic.out_buffer = endpoint_list_base() + 'h1000;
      traffic.in_buffer = endpoint_list_base() + 'h2000;
      traffic.initialized_context = initialized_context;
      `uvm_info("USB_ADDRESS_SEQ", $sformatf("Starting checked epoch %0d/4: list=%08h data=%08h CPU_list=%08h",
        epoch, programmed_list_base(), programmed_data_base(), endpoint_list_base()), UVM_LOW)
      traffic.start(m_sequencer, this);
      if (!(traffic.completed === 1'b1)) `uvm_fatal("USB_ADDRESS_SEQ", "Address epoch bulk/data checks incomplete")
      initialized_context = traffic.initialized_context;
      if (epoch === 0) drain_initial_ep0();
      total += traffic.checked_cases;
      boundary(epoch, traffic);
    end
    check_packet_layout_registers("Final-zero after actual traffic/cleanup", 0, 0, actual_list, actual_data);
    completed = 1;
    `uvm_info("USB_ADDRESS_SEQ",
      $sformatf("Address scenario completed: epochs=4 enumeration_controls=%0d bulk_IN/OUT_checked=%0d final_zero_traffic=1 bases=0/0 pending=0",
        initialized_context.serviced_request_count, total), UVM_LOW)
  endtask
endclass
