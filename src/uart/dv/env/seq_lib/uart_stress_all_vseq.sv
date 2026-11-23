// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// combine all uart seqs (except below seqs) in one seq to run sequentially
// 1. csr seq, which requires scb to be disabled
// 2. uart_rx_oversample_vseq, which requires zero_delays as it's very timing sensitive
class uart_stress_all_vseq extends uart_base_vseq;
  `uvm_object_utils(uart_stress_all_vseq)

  int                  executed_seq_count;
  local uart_base_vseq active_child_vseq;

  `uvm_object_new

  virtual function void do_kill();
    if (active_child_vseq != null) begin
      active_child_vseq.do_kill();
      active_child_vseq = null;
    end
    super.do_kill();
  endfunction

  constraint num_trans_c {
    num_trans inside {[3:6]};
  }

  virtual task pre_start();
    super.pre_start();
    executed_seq_count = 0;
  endtask

  task body();
    string seq_names[] = {"uart_smoke_vseq",
                          "uart_tx_rx_vseq",
                          "uart_fifo_full_vseq",
                          "uart_fifo_overflow_vseq",
                          "uart_fifo_reset_vseq",
                          "uart_common_vseq", // for intr_test
                          "uart_intr_vseq",
                          "uart_noise_filter_vseq",
                          "uart_rx_start_bit_filter_vseq",
                          "uart_rx_parity_err_vseq",
                          "uart_tx_ovrd_vseq",
                          "uart_perf_vseq",
                          "uart_long_xfer_wo_dly_vseq",
                          "uart_loopback_vseq"};
    for (int i = 1; i <= num_trans; i++) begin
      uvm_sequence_base seq;
      uart_base_vseq uart_vseq;
      uint           seq_idx = $urandom_range(0, seq_names.size - 1);

      if (cfg.stop_transaction_generators()) break;

      seq = create_seq_by_name(seq_names[seq_idx]);
      `downcast(uart_vseq, seq)

      // if upper seq disables do_apply_reset for this seq, then can't issue reset
      // as upper seq may drive reset
      if (do_apply_reset) uart_vseq.do_apply_reset = $urandom_range(0, 1);
      else                uart_vseq.do_apply_reset = 0;

      uart_vseq.set_sequencer(p_sequencer);
      `DV_CHECK_RANDOMIZE_FATAL(uart_vseq)
      if (seq_names[seq_idx] == "uart_common_vseq") begin
        uart_common_vseq common_vseq;
        `downcast(common_vseq, uart_vseq);
        common_vseq.common_seq_type = "intr_test";
      end

      `uvm_info(`gfn, $sformatf("starting stress_all sub-sequence %s", seq_names[seq_idx]), UVM_LOW)
      cfg.en_scb_checks = 1'b1;
      cfg.m_uart_agent_cfg.re_enable_chk_mon_on_reset = 1'b1;
      cfg.m_uart_agent_cfg.en_tx_checks = 1'b1;
      cfg.m_uart_agent_cfg.en_rx_checks = 1'b1;
      cfg.m_uart_agent_cfg.en_tx_monitor = 1'b1;
      cfg.m_uart_agent_cfg.en_rx_monitor = 1'b1;
      cfg.disable_scb_rx_parity_check = 1'b0;
      cfg.disable_scb_rx_frame_check  = 1'b0;
      if (cfg.sec_cm_vif != null) cfg.sec_cm_vif.set_cdc_rand_delay_en(1'b1);
      active_child_vseq = uart_vseq;
      uart_vseq.start(p_sequencer);
      active_child_vseq = null;
      executed_seq_count++;
    end
  endtask : body

  virtual task post_start();
    if (this.get_type_name() == "uart_stress_all_vseq" && do_apply_reset && !cfg.under_reset) begin
      `DV_CHECK_GE(executed_seq_count, 3, "Verify stress_all ran expected number of sub-sequences")
      `uvm_info(`gfn, $sformatf("Verified stress_all completed %0d sub-sequences", executed_seq_count), UVM_LOW)
    end
    super.post_start();
  endtask

endclass
