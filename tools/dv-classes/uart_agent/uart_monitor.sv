// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0


class uart_monitor extends dv_base_monitor#(
    .ITEM_T (uart_item),
    .CFG_T  (uart_agent_cfg),
    .COV_T  (uart_agent_cov)
  );
  `uvm_component_utils(uart_monitor)

  // Analysis port for the collected transfer.
  uvm_analysis_port #(uart_item) tx_analysis_port;
  uvm_analysis_port #(uart_item) rx_analysis_port;

  `uvm_component_new

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    tx_analysis_port = new("tx_analysis_port", this);
    rx_analysis_port = new("rx_analysis_port", this);
  endfunction

  // Override dv_base_monitor::collect_trans() so base run_phase() runs cleanly (with
  // phase_ready_to_end() owning monitor_ready_to_end()), and isolate disable fork to channel tasks.
  virtual protected task collect_trans();
    forever begin
      fork : monitor_threads begin
        fork
          collect_tx_data();
          collect_rx_data();
          drive_tx_clk();
          drive_rx_clk();
          mon_tx_stable();
          wait(cfg.in_reset);
        join_any
        disable fork;
      end join

      if (cfg.in_reset) process_reset();
    end
  endtask

  virtual task collect_tx_data();
    uart_item item;
    forever begin
      if (cfg.vif.uart_tx_int === 1'b0 && cfg.en_tx_monitor == 1) begin
        // 1 start + 8 data + 1 parity (if enabled) + 1 stop
        cfg.vif.uart_tx_clk_pulses = NUM_UART_XFER_BITS_WO_PARITY + cfg.en_parity;
        item = uart_item::type_id::create("item");
        item.escalation_suppressed = cfg.suppress_log_severity_escalation;
        // get the start bit
        @(cfg.vif.mon_tx_mp.mon_tx_cb);
        item.escalation_suppressed |= cfg.suppress_log_severity_escalation;
        `uvm_info(`gfn, $sformatf("tx start bit %0b", cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int), UVM_HIGH)
        if ($isunknown(cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int)) item.has_unknown = 1'b1;
        item.start_bit = cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int;
        if (cfg.en_tx_checks && cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int !== 1'b0) begin
          `uvm_error(`gfn, "TX start bit is not 0 when expected!")
        end
        // get the data bits
        for (int i = 0; i < 8; i++) begin
          @(cfg.vif.mon_tx_mp.mon_tx_cb);
          item.escalation_suppressed |= cfg.suppress_log_severity_escalation;
          `uvm_info(`gfn, $sformatf("tx data bit[%0d] %0b", i, cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int), UVM_DEBUG)
          if ($isunknown(cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int)) begin
            item.has_unknown = 1'b1;
            if (cfg.en_tx_checks) begin
              `uvm_error(`gfn, $sformatf("TX data bit[%0d] is unknown/floating (%0b)!", i, cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int))
            end
          end
          item.data[i] = cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int;
        end
        // get the parity bit
        if (cfg.vif.uart_tx_clk_pulses > 2) begin
          @(cfg.vif.mon_tx_mp.mon_tx_cb);
          item.escalation_suppressed |= cfg.suppress_log_severity_escalation;
          `uvm_info(`gfn, $sformatf("tx parity bit %0b", cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int), UVM_DEBUG)
          if ($isunknown(cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int)) item.has_unknown = 1'b1;
          item.parity = cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int;
          if (cfg.en_tx_checks && ($isunknown(cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int) || item.parity != `GET_PARITY(item.data, cfg.odd_parity))) begin
            `uvm_error(`gfn, "Parity failed")
          end
        end
        else item.parity = 1'b0;

        // get the stop bit
        @(cfg.vif.mon_tx_mp.mon_tx_cb);
        item.escalation_suppressed |= cfg.suppress_log_severity_escalation;
        `uvm_info(`gfn, $sformatf("tx stop bit %0b", cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int), UVM_DEBUG)
        if ($isunknown(cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int)) item.has_unknown = 1'b1;
        item.stop_bit = cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int;
        // check stop bit
        if (cfg.en_tx_checks && cfg.vif.mon_tx_mp.mon_tx_cb.uart_tx_int !== 1'b1) begin
          `uvm_error(`gfn, "No stop bit when expected!")
        end
        if (cfg.en_tx_monitor) begin
          item.escalation_suppressed |= cfg.suppress_log_severity_escalation;
          `uvm_info(`gfn, $sformatf("collected uart tx txn:\n%0s", item.sprint()), UVM_HIGH)
          tx_analysis_port.write(item);
        end

        // wait for uart_tx_clk_pulses==0, otherwise, it may affect next transaction
        wait(cfg.vif.uart_tx_clk_pulses == 0);

        if (cfg.en_cov && cfg.en_tx_monitor) cov.uart_cg.sample(UartTx, item);
      end else begin
        @(cfg.vif.uart_tx_int);
      end
    end
  endtask

  virtual task collect_rx_data();
    uart_item item;
    forever begin
      if (cfg.vif.uart_rx === 1'b0 && cfg.en_rx_monitor == 1) begin
        item = uart_item::type_id::create("item");
        cfg.vif.uart_rx_clk_pulses = NUM_UART_XFER_BITS_WO_PARITY + cfg.en_parity;
        // get the start bit
        @(cfg.vif.mon_rx_mp.mon_rx_cb);
        `uvm_info(`gfn, $sformatf("rx start bit %0b", cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx), UVM_DEBUG)
        if ($isunknown(cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx)) item.has_unknown = 1'b1;
        item.start_bit = cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx;
        if (cfg.en_rx_checks && cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx !== 1'b0) begin
          `uvm_error(`gfn, "RX start bit is not 0 when expected!")
        end else if (!cfg.en_rx_checks && cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx === 1'b1) begin
          cfg.vif.uart_rx_clk_pulses = 1;
          cfg.vif.wait_for_rx_idle();
          continue;
        end
        // get the data bits
        for (int i = 0; i < 8; i++) begin
          @(cfg.vif.mon_rx_mp.mon_rx_cb);
          `uvm_info(`gfn, $sformatf("rx data bit[%0d] %0b", i, cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx), UVM_DEBUG)
          if ($isunknown(cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx)) begin
            item.has_unknown = 1'b1;
            if (cfg.en_rx_checks) begin
              `uvm_error(`gfn, $sformatf("RX data bit[%0d] is unknown/floating (%0b)!", i, cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx))
            end
          end
          item.data[i] = cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx;
        end
        // get the parity bit
        if (cfg.vif.uart_rx_clk_pulses > 2) begin
          @(cfg.vif.mon_rx_mp.mon_rx_cb);
          `uvm_info(`gfn, $sformatf("rx parity bit %0b", cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx), UVM_DEBUG)
          if ($isunknown(cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx)) item.has_unknown = 1'b1;
          item.parity = cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx;
          if (cfg.en_rx_checks && ($isunknown(cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx) || item.parity != `GET_PARITY(item.data, cfg.odd_parity))) begin
            `uvm_error(`gfn, "Parity failed")
          end
        end
        else item.parity = 1'b0;

        // get the stop bit
        @(cfg.vif.mon_rx_mp.mon_rx_cb);
        `uvm_info(`gfn, $sformatf("rx stop bit %0b", cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx), UVM_DEBUG)
        if ($isunknown(cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx)) item.has_unknown = 1'b1;
        item.stop_bit = cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx;
        // check stop bit
        if (cfg.en_rx_checks && cfg.vif.mon_rx_mp.mon_rx_cb.uart_rx !== 1'b1) begin
          `uvm_error(`gfn, "No stop bit when expected!")
        end
        if (cfg.en_rx_monitor) begin
          `uvm_info(`gfn, $sformatf("collected uart rx txn:\n%0s", item.sprint()), UVM_HIGH)
          rx_analysis_port.write(item);
        end

        // wait for uart_rx_clk_pulses==0, otherwise, it may affect next transaction
        cfg.vif.wait_for_rx_idle();

        if (cfg.en_cov && cfg.en_rx_monitor) cov.uart_cg.sample(UartRx, item);
      end else begin
        @(cfg.vif.uart_rx);
      end
    end
  endtask

  task drive_tx_clk();
    forever begin
      if (cfg.vif.uart_tx_clk_pulses > 0) begin
        #(cfg.vif.uart_clk_period / 2);
        cfg.vif.uart_tx_clk = ~cfg.vif.uart_tx_clk;
        // last cycle only use half period as design and agent aren't using same clock. If agent
        // freq is slower and design continues sending tx item, the freq diff will be accumulated.
        // Ending current item after latch STOP bit to allow agent to re-establish clock to sample
        // the START bit of next item
        if (cfg.vif.uart_tx_clk_pulses == 1) #(cfg.vif.uart_clk_period / 4);
        else                                 #(cfg.vif.uart_clk_period / 2);
        cfg.vif.uart_tx_clk = ~cfg.vif.uart_tx_clk;
        cfg.vif.uart_tx_clk_pulses--;
      end else begin
        @(cfg.vif.uart_tx_int, cfg.vif.uart_tx_clk_pulses);
      end
    end
  endtask

  task drive_rx_clk();
    forever begin
      if (cfg.vif.uart_rx_clk_pulses > 0) begin
        #(cfg.vif.uart_clk_period / 2);
        cfg.vif.uart_rx_clk = ~cfg.vif.uart_rx_clk;
        #(cfg.vif.uart_clk_period / 2);
        cfg.vif.uart_rx_clk = ~cfg.vif.uart_rx_clk;
        if (cfg.vif.uart_rx_clk_pulses > 0) cfg.vif.uart_rx_clk_pulses--;
      end else begin
        @(cfg.vif.uart_rx, cfg.vif.uart_rx_clk_pulses);
      end
    end
  endtask

  // actual uart clock isn't ideal, it's allowed to off less than max_drift_cycle_pct cycle as cfg
  // this to check data stable from (50 - max_drift_cycle_pct) to (50 + max_drift_cycle_pct)
  task mon_tx_stable();
    forever begin
      int unsigned drift_pct;
      int unsigned start_pct;
      int unsigned end_pct;
      @(cfg.vif.uart_tx_clk_pulses);
      if (cfg.vif.uart_tx_clk_pulses == 0 || !cfg.en_tx_monitor || !cfg.en_tx_checks) continue;

      drift_pct = cfg.get_max_drift_cycle_pct();
      start_pct = (drift_pct < 50) ? (50 - drift_pct) : 0;
      end_pct   = 50 + drift_pct;
      // drive_tx_clk() shortens the stop bit (uart_tx_clk_pulses == 1) to 75% of a bit period so
      // back-to-back TX frames can re-lock on the next START bit; cap the stop-bit check window
      // end at 75% and exit cleanly whenever uart_tx_clk_pulses returns to 0.
      if (cfg.vif.uart_tx_clk_pulses == 1 && end_pct > 75) begin
        end_pct = 75;
      end

      fork : wait_tx_stable_start begin
        fork
          #(cfg.vif.uart_clk_period * start_pct / 100);
          wait (cfg.vif.uart_tx_clk_pulses == 0);
        join_any
        disable fork;
      end join
      if (cfg.vif.uart_tx_clk_pulses == 0 || !cfg.en_tx_monitor || !cfg.en_tx_checks) continue;

      if (end_pct > start_pct) begin
        fork : wait_tx_stable_window begin
          fork
            begin
              @(cfg.vif.uart_tx_int);
              if (cfg.vif.uart_tx_clk_pulses > 0 && cfg.en_tx_monitor && cfg.en_tx_checks) begin
                `uvm_error(`gfn, $sformatf(
                    "Expect uart_tx stable from %0d to %0d of the period, but it's changed",
                    start_pct, end_pct))
              end
            end
            wait (cfg.vif.uart_tx_clk_pulses == 0);
            #(cfg.vif.uart_clk_period * (end_pct - start_pct) / 100);
          join_any
          disable fork;
        end join
      end
    end
  endtask

  // update ok_to_end to prevent sim finish when there is any activity on the bus
  virtual task monitor_ready_to_end();
    bit was_tx_active = 1'b0;
    forever begin
      bit tx_active = (cfg.vif.uart_tx_clk_pulses != 0);
      bit rx_active = (cfg.vif.uart_rx_clk_pulses != 0);
      if (tx_active || rx_active) begin
        ok_to_end = 1'b0;
        if (tx_active) was_tx_active = 1'b1;
        @(cfg.vif.uart_tx_clk_pulses or cfg.vif.uart_rx_clk_pulses);
      end else if (was_tx_active && (cfg.vif.uart_clk_period > 0)) begin
        // drive_tx_clk() finishes the stop bit at 75% of a bit period so back-to-back TX frames
        // can re-lock on the next START bit; hold ok_to_end=0 across the remaining 1/4 bit period.
        ok_to_end     = 1'b0;
        was_tx_active = 1'b0;
        fork : tx_stop_gap_guard begin
          fork
            @(cfg.vif.uart_tx_clk_pulses or cfg.vif.uart_rx_clk_pulses);
            #(cfg.vif.uart_clk_period / 4);
          join_any
          disable fork;
        end join
      end else begin
        ok_to_end = 1'b1;
        @(cfg.vif.uart_tx_clk_pulses or cfg.vif.uart_rx_clk_pulses);
      end
    end
  endtask

  virtual task process_reset();
    if (cfg.en_cov) begin
      cov.uart_reset_cg.sample(UartTx, cfg.vif.uart_tx_clk_pulses);
      cov.uart_reset_cg.sample(UartRx, cfg.vif.uart_rx_clk_pulses);
    end
    cfg.vif.uart_tx_clk_pulses = 0;
    cfg.vif.uart_tx_clk        = 1;
    cfg.vif.uart_rx_clk_pulses = 0;
    cfg.vif.uart_rx_clk        = 1;
    wait(!cfg.in_reset);
  endtask

endclass
