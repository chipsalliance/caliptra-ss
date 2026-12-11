// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

interface uart_sec_cm_if (
  input logic clk_i,
  input logic rst_ni
);

  import uvm_pkg::*;
  import tlul_pkg::*;
  import caliptra_prim_mubi_pkg::*;
  import caliptra_ss_uart_reg_pkg::*;

  logic intg_error;
  logic [1:0]      last_bresp;
  logic [1:0]      last_rresp;
  logic [31:0]     last_d_data;
  logic [31:0]     last_rdata;
  logic            last_d_error;
  logic            last_intg_err;
  logic            last_reg_we_err;
  logic            last_d2h_rsp_intg_err;
  logic            last_reg_side_effect;
  logic            last_addrmiss_or_wr_err;
  int unsigned     intg_err_cnt;

  // Monotonic observed and expected fault-detection counters preserved across hardware resets.
  int unsigned     total_h2d_intg_err_cnt      = 0;
  int unsigned     total_cmd_single_err_cnt    = 0;
  int unsigned     total_cmd_multibit_err_cnt  = 0;
  int unsigned     total_data_single_err_cnt   = 0;
  int unsigned     total_data_multibit_err_cnt = 0;
  int unsigned     total_reg_we_err_cnt        = 0;
  int unsigned     total_d2h_intg_err_cnt      = 0;
  int unsigned     expected_h2d_intg_err_cnt   = 0;
  int unsigned     expected_reg_we_err_cnt     = 0;
  int unsigned     expected_d2h_intg_err_cnt   = 0;

  // Set while intentional H2D/reg_we fault injections keep sticky intg_err_o asserted
  // (cleared automatically on hardware reset).
  bit              expect_intg_err             = 1'b0;

  // Process-aware injection mutex and suppression tracking so abnormal caller termination
  // (disable fork, process::kill(), stop_sequences()) cannot leak the lock, forces, or $assertoff.
  process          inject_owner                = null;
  process          inject_waiters[$];
  int unsigned     inject_gen                  = 0;
  event            inject_release_ev;
  bit              inject_active               = 1'b0;
  bit              suppressed_rsp_intg_sva     = 1'b0;
  bit              suppressed_resp_opcode_sva  = 1'b0;
  bit              suppressed_resp_sz_sva      = 1'b0;

  process          aw_known_assert_owner       = null;
  int unsigned     aw_known_gen                = 0;
  bit              suppressed_aw_known_sva     = 1'b0;

  process          rxidle_force_owner          = null;
  int unsigned     rxidle_force_gen            = 0;
  bit              forced_status_rxidle        = 1'b0;

  process          wreq_selftest_owner         = null;
  int unsigned     wreq_selftest_gen           = 0;
  bit              wreq_selftest_active        = 1'b0;
  bit              wreq_orig_en_assert         = 1'b1;
  int unsigned     wreq_orig_user_req_width    = 32;

  function automatic void prune_dead_waiters();
    while (inject_waiters.size() > 0) begin
      process p = inject_waiters[0];
      if (p == null || p.status() == process::FINISHED || p.status() == process::KILLED) begin
        void'(inject_waiters.pop_front());
      end else begin
        break;
      end
    end
  endfunction

  function automatic void restore_status_rxidle_force();
    if (forced_status_rxidle) begin
      release tb.dut.u_caliptra_ss_uart.caliptra_ss_uart_core.rx_uart_idle;
      forced_status_rxidle = 1'b0;
    end
    rxidle_force_owner = null;
    rxidle_force_gen++;
  endfunction

  function automatic void cleanup_active_injections();
    if (inject_active) begin
      release tb.dut.tl_h2d.a_user.cmd_intg;
      release tb.dut.tl_h2d.a_user.data_intg;
      release tb.dut.tl_h2d.a_address;
      release tb.dut.tl_h2d.a_opcode;
      release tb.dut.tl_h2d.a_mask;
      release tb.dut.tl_h2d.a_user.instr_type;
      release tb.dut.tl_h2d.a_data;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_user.rsp_intg;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_user.data_intg;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_data;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_opcode;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_size;
      release tb.dut.u_caliptra_ss_uart.tl_o.d_error;
      release tb.dut.u_caliptra_ss_uart.u_reg.intr_state_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.intr_enable_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.intr_test_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.ctrl_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.wdata_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.fifo_ctrl_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.timeout_ctrl_we;
      release tb.dut.u_caliptra_ss_uart.u_reg.ovrd_we;
      release tb.dut.u_caliptra_ss_uart.cio_tx_o;
      inject_active = 1'b0;
    end
    if (suppressed_resp_opcode_sva) begin
      $asserton(0, tb.dut.u_caliptra_ss_uart.tlul_assert_device.gen_device.respOpcode_A);
      suppressed_resp_opcode_sva = 1'b0;
    end
    if (suppressed_resp_sz_sva) begin
      $asserton(0, tb.dut.u_caliptra_ss_uart.tlul_assert_device.gen_device.respSzEqReqSz_A);
      suppressed_resp_sz_sva = 1'b0;
    end
    if (suppressed_rsp_intg_sva) begin
      $asserton(0, tb.FpvSecCmTlulRspIntgCheck_A);
      suppressed_rsp_intg_sva = 1'b0;
    end
    if (tb.dut.u_caliptra_ss_uart.u_reg.err_q !== 1'b1) begin
      expect_intg_err = 1'b0;
    end
  endfunction

  function automatic void restore_aw_payload_known_assert();
    if (suppressed_aw_known_sva) begin
      $asserton(0, tb.axi_write_req_if.AxiAwPayloadKnown_A);
      suppressed_aw_known_sva = 1'b0;
    end
    aw_known_assert_owner = null;
    aw_known_gen++;
  endfunction

  function automatic void restore_wreq_selftest_state();
    if (wreq_selftest_active) begin
      tb.axi_write_req_if.awuser_driven[63] = 1'b0;
      tb.axi_write_req_if.set_user_req_width(wreq_orig_user_req_width);
      tb.axi_write_req_if.set_en_assert(wreq_orig_en_assert);
      wreq_selftest_active = 1'b0;
    end
    wreq_selftest_owner = null;
    wreq_selftest_gen++;
  endfunction

  task automatic acquire_inject_lock();
    process self_proc = process::self();
    inject_waiters.push_back(self_proc);
    forever begin
      if (inject_owner != null &&
          (inject_owner.status() == process::FINISHED ||
           inject_owner.status() == process::KILLED)) begin
        cleanup_active_injections();
        inject_owner = null;
        inject_gen++;
        -> inject_release_ev;
      end
      prune_dead_waiters();
      if (inject_owner == null && inject_waiters.size() > 0 && inject_waiters[0] == self_proc) begin
        void'(inject_waiters.pop_front());
        inject_owner = self_proc;
        inject_gen++;
        return;
      end
      begin
        process blocker = (inject_owner != null) ? inject_owner :
                          ((inject_waiters.size() > 0) ? inject_waiters[0] : null);
        fork : wait_inject_lock_fork begin
          fork
            @(inject_release_ev);
            if (blocker != null) blocker.await();
          join_any
          disable fork;
        end join
      end
    end
  endtask

  function automatic void release_inject_lock();
    process self_proc = process::self();
    if (inject_owner == self_proc) begin
      cleanup_active_injections();
      inject_owner = null;
      inject_gen++;
      prune_dead_waiters();
      -> inject_release_ev;
    end else begin
      foreach (inject_waiters[i]) begin
        if (inject_waiters[i] == self_proc) begin
          inject_waiters.delete(i);
          -> inject_release_ev;
          break;
        end
      end
    end
  endfunction

  // Interface-owned watchdogs (outside any caller fork tree) reclaim leaked state on caller abort.
  always begin
    process      watched_proc;
    int unsigned watched_gen;
    wait (inject_owner != null);
    watched_proc = inject_owner;
    watched_gen  = inject_gen;
    fork : watch_inject_owner begin
      fork
        watched_proc.await();
        wait (inject_gen != watched_gen || inject_owner != watched_proc);
      join_any
      disable fork;
    end join
    if (inject_gen == watched_gen && inject_owner == watched_proc) begin
      cleanup_active_injections();
      inject_owner = null;
      inject_gen++;
      prune_dead_waiters();
      -> inject_release_ev;
    end
  end

  always begin
    process      watched_proc;
    int unsigned watched_gen;
    wait (aw_known_assert_owner != null);
    watched_proc = aw_known_assert_owner;
    watched_gen  = aw_known_gen;
    fork : watch_aw_known_owner begin
      fork
        watched_proc.await();
        wait (aw_known_gen != watched_gen || aw_known_assert_owner != watched_proc);
      join_any
      disable fork;
    end join
    if (aw_known_gen == watched_gen && aw_known_assert_owner == watched_proc) begin
      restore_aw_payload_known_assert();
    end
  end

  always begin
    process      watched_proc;
    int unsigned watched_gen;
    wait (rxidle_force_owner != null);
    watched_proc = rxidle_force_owner;
    watched_gen  = rxidle_force_gen;
    fork : watch_rxidle_force_owner begin
      fork
        watched_proc.await();
        wait (rxidle_force_gen != watched_gen || rxidle_force_owner != watched_proc);
      join_any
      disable fork;
    end join
    if (rxidle_force_gen == watched_gen && rxidle_force_owner == watched_proc) begin
      restore_status_rxidle_force();
    end
  end

  bit stalled_h2d_err_counted = 1'b0;

  always begin
    process      watched_proc;
    int unsigned watched_gen;
    wait (wreq_selftest_owner != null);
    watched_proc = wreq_selftest_owner;
    watched_gen  = wreq_selftest_gen;
    fork : watch_wreq_selftest_owner begin
      fork
        watched_proc.await();
        wait (wreq_selftest_gen != watched_gen || wreq_selftest_owner != watched_proc);
      join_any
      disable fork;
    end join
    if (wreq_selftest_gen == watched_gen && wreq_selftest_owner == watched_proc) begin
      restore_wreq_selftest_state();
    end
  end

  always @(negedge rst_ni) begin
    expect_intg_err = 1'b0;
    cleanup_active_injections();
    restore_aw_payload_known_assert();
    restore_status_rxidle_force();
    restore_wreq_selftest_state();
  end

  always @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      last_bresp              <= 2'b00;
      last_rresp              <= 2'b00;
      last_d_data             <= 32'h0;
      last_rdata              <= 32'h0;
      last_d_error            <= 1'b0;
      last_intg_err           <= 1'b0;
      last_reg_we_err         <= 1'b0;
      last_d2h_rsp_intg_err   <= 1'b0;
      last_reg_side_effect    <= 1'b0;
      last_addrmiss_or_wr_err <= 1'b0;
      intg_err_cnt            <= 0;
      stalled_h2d_err_counted <= 1'b0;
    end else begin
      if (tb.dut.u_caliptra_ss_uart.u_reg.reg_we_err) begin
        last_reg_we_err      <= 1'b1;
        total_reg_we_err_cnt <= total_reg_we_err_cnt + 1;
      end
      if (tb.dut.tl_h2d.a_valid && tb.dut.tl_d2h.a_ready) begin
        last_intg_err           <= tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err_o;
        last_reg_side_effect    <= (|tb.dut.u_caliptra_ss_uart.u_reg.reg_we_check) |
                                   tb.dut.u_caliptra_ss_uart.u_reg.status_re       |
                                   tb.dut.u_caliptra_ss_uart.u_reg.rdata_re        |
                                   tb.dut.u_caliptra_ss_uart.u_reg.fifo_status_re  |
                                   tb.dut.u_caliptra_ss_uart.u_reg.val_re;
        last_addrmiss_or_wr_err <= tb.dut.u_caliptra_ss_uart.u_reg.addrmiss |
                                   tb.dut.u_caliptra_ss_uart.u_reg.wr_err;
        if (!stalled_h2d_err_counted) begin
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err_o) begin
            intg_err_cnt           <= intg_err_cnt + 1;
            total_h2d_intg_err_cnt <= total_h2d_intg_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err[0]) begin
            total_cmd_single_err_cnt <= total_cmd_single_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err[1]) begin
            total_cmd_multibit_err_cnt <= total_cmd_multibit_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.u_tlul_data_integ_dec.data_err[0]) begin
            total_data_single_err_cnt <= total_data_single_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.u_tlul_data_integ_dec.data_err[1]) begin
            total_data_multibit_err_cnt <= total_data_multibit_err_cnt + 1;
          end
        end
        stalled_h2d_err_counted <= 1'b0;
      end else if (tb.dut.tl_h2d.a_valid && !tb.dut.tl_d2h.a_ready) begin
        // tlul_cmd_intg_chk.err_o and u_reg.err_q are not gated on a_ready; count stalled
        // integrity faults on the first asserted cycle without double-counting at handshake.
        if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err_o && !stalled_h2d_err_counted) begin
          intg_err_cnt            <= intg_err_cnt + 1;
          total_h2d_intg_err_cnt  <= total_h2d_intg_err_cnt + 1;
          stalled_h2d_err_counted <= 1'b1;
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err[0]) begin
            total_cmd_single_err_cnt <= total_cmd_single_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.err[1]) begin
            total_cmd_multibit_err_cnt <= total_cmd_multibit_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.u_tlul_data_integ_dec.data_err[0]) begin
            total_data_single_err_cnt <= total_data_single_err_cnt + 1;
          end
          if (tb.dut.u_caliptra_ss_uart.u_reg.u_chk.u_tlul_data_integ_dec.data_err[1]) begin
            total_data_multibit_err_cnt <= total_data_multibit_err_cnt + 1;
          end
        end
      end else begin
        stalled_h2d_err_counted <= 1'b0;
      end
      if (tb.dut.tl_d2h.d_valid && tb.dut.tl_h2d.d_ready) begin
        last_d_error          <= tb.dut.tl_d2h.d_error;
        last_d_data           <= tb.dut.tl_d2h.d_data;
        last_d2h_rsp_intg_err <= tb.tlul_rsp_intg_err;
        if (tb.tlul_rsp_intg_err) begin
          total_d2h_intg_err_cnt <= total_d2h_intg_err_cnt + 1;
        end
      end
      if (tb.axi_if.bvalid && tb.axi_if.bready) begin
        last_bresp <= tb.axi_if.bresp;
      end
      if (tb.axi_if.rvalid && tb.axi_if.rready) begin
        last_rresp <= tb.axi_if.rresp;
        last_rdata <= tb.axi_if.rdata;
      end
    end
  end

  // Mirrors the posedge monitor for H2D faults: count expected_h2d_intg_err_cnt on the first
  // active rising edge where a_valid is high (even if a_ready is stalled low), then hold the force
  // until handshake completion or reset.
  task automatic wait_h2d_intg_fault_sample();
    bit sampled = 1'b0;
    bit hs_done = 1'b0;
    fork : wait_h2d_first_clk begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 && tb.dut.tl_h2d.a_valid === 1'b1));
          expected_h2d_intg_err_cnt++;
          sampled = 1'b1;
          hs_done = (tb.dut.tl_d2h.a_ready === 1'b1);
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    if (sampled && !hs_done && (rst_ni === 1'b1)) begin
      fork : wait_h2d_hs_after_stall begin
        fork
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.tl_h2d.a_valid === 1'b1 &&
                               tb.dut.tl_d2h.a_ready === 1'b1));
          wait (!rst_ni);
        join_any
        disable fork;
      end join
    end
  endtask

  task automatic inject_cmd_intg_flip(logic [6:0] xor_mask);
    static logic [6:0] drv_cmd_val;
    acquire_inject_lock();
    wait ((tb.dut.tl_h2d.a_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    drv_cmd_val     = tb.dut.tl_h2d.a_user.cmd_intg ^ xor_mask;
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    force tb.dut.tl_h2d.a_user.cmd_intg = drv_cmd_val;
    wait_h2d_intg_fault_sample();
    #1ps;
    release_inject_lock();
  endtask

  task automatic inject_data_intg_flip(logic [6:0] xor_mask);
    static logic [6:0] drv_data_val;
    acquire_inject_lock();
    wait ((tb.dut.tl_h2d.a_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    drv_data_val    = tb.dut.tl_h2d.a_user.data_intg ^ xor_mask;
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    force tb.dut.tl_h2d.a_user.data_intg = drv_data_val;
    wait_h2d_intg_fault_sample();
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt protected H2D command payload fields after u_axi2tlul_cmd_intg_gen encodes cmd_intg
  // (field_sel: 0 = 1-bit a_address, 1 = 2-bit a_address, 2 = a_opcode, 3 = a_mask, 4 = instr_type)
  task automatic inject_cmd_payload_flip(int field_sel);
    static logic [31:0] corrupted_addr;
    static tl_a_op_e    corrupted_opcode;
    static logic [3:0]  corrupted_mask;
    static mubi4_t      corrupted_instr;
    static logic [6:0]  orig_cmd_intg;

    acquire_inject_lock();
    wait ((tb.dut.tl_h2d.a_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    orig_cmd_intg   = tb.dut.tl_h2d.a_user.cmd_intg;
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    force tb.dut.tl_h2d.a_user.cmd_intg = orig_cmd_intg;
    case (field_sel)
      0: begin
        corrupted_addr = tb.dut.tl_h2d.a_address ^ 32'h0000_0004;
        force tb.dut.tl_h2d.a_address = corrupted_addr;
      end
      1: begin
        corrupted_addr = tb.dut.tl_h2d.a_address ^ 32'h0000_0018;
        force tb.dut.tl_h2d.a_address = corrupted_addr;
      end
      2: begin
        corrupted_opcode = tl_a_op_e'(tb.dut.tl_h2d.a_opcode ^ 3'b001);
        force tb.dut.tl_h2d.a_opcode = corrupted_opcode;
      end
      3: begin
        corrupted_mask = tb.dut.tl_h2d.a_mask ^ 4'b0001;
        force tb.dut.tl_h2d.a_mask = corrupted_mask;
      end
      default: begin
        corrupted_instr = mubi4_t'(tb.dut.tl_h2d.a_user.instr_type ^ 4'b0001);
        force tb.dut.tl_h2d.a_user.instr_type = corrupted_instr;
      end
    endcase
    wait_h2d_intg_fault_sample();
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt protected H2D write data payload after u_axi2tlul_cmd_intg_gen encodes data_intg
  task automatic inject_data_payload_flip(logic [31:0] xor_mask);
    static logic [31:0] corrupted_data;
    static logic [6:0]  orig_data_intg;

    acquire_inject_lock();
    wait ((tb.dut.tl_h2d.a_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    orig_data_intg  = tb.dut.tl_h2d.a_user.data_intg;
    corrupted_data  = tb.dut.tl_h2d.a_data ^ xor_mask;
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    force tb.dut.tl_h2d.a_user.data_intg = orig_data_intg;
    force tb.dut.tl_h2d.a_data           = corrupted_data;
    wait_h2d_intg_fault_sample();
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt outgoing D2H response SECDED integrity bits (d_user.rsp_intg) on caliptra_ss_uart.tl_o.
  // When suppress_sva is set (expected negative fault checks in normal regressions), pause
  // FpvSecCmTlulRspIntgCheck_A across the single faulted handshake so VCS does not emit an
  // 'Offending' log line while TB-side u_tlul_rsp_intg_chk.err_o is still sampled and asserted.
  task automatic inject_d2h_rsp_intg_flip(logic [6:0] xor_mask, bit suppress_sva = 1'b1);
    static logic [6:0] corrupted_rsp_intg;
    acquire_inject_lock();
    wait ((tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    if (suppress_sva) begin
      suppressed_rsp_intg_sva = 1'b1;
      $assertoff(0, tb.FpvSecCmTlulRspIntgCheck_A);
    end
    corrupted_rsp_intg = tb.dut.u_caliptra_ss_uart.tl_o.d_user.rsp_intg ^ xor_mask;
    inject_active      = 1'b1;
    force tb.dut.u_caliptra_ss_uart.tl_o.d_user.rsp_intg = corrupted_rsp_intg;
    fork : wait_d2h_rsp_hs begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1 &&
                               tb.dut.tl_h2d.d_ready === 1'b1));
          expected_d2h_intg_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt outgoing D2H data SECDED integrity bits (d_user.data_intg) on caliptra_ss_uart.tl_o.
  task automatic inject_d2h_data_intg_flip(logic [6:0] xor_mask, bit suppress_sva = 1'b1);
    static logic [6:0] corrupted_data_intg;
    acquire_inject_lock();
    wait ((tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    if (suppress_sva) begin
      suppressed_rsp_intg_sva = 1'b1;
      $assertoff(0, tb.FpvSecCmTlulRspIntgCheck_A);
    end
    corrupted_data_intg = tb.dut.u_caliptra_ss_uart.tl_o.d_user.data_intg ^ xor_mask;
    inject_active       = 1'b1;
    force tb.dut.u_caliptra_ss_uart.tl_o.d_user.data_intg = corrupted_data_intg;
    fork : wait_d2h_data_intg_hs begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1 &&
                               tb.dut.tl_h2d.d_ready === 1'b1));
          expected_d2h_intg_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt outgoing D2H read data payload after u_rsp_intg_gen encodes data_intg
  task automatic inject_d2h_data_payload_flip(logic [31:0] xor_mask, bit suppress_sva = 1'b1);
    static logic [31:0] corrupted_d_data;
    static logic [6:0]  orig_d_data_intg;
    acquire_inject_lock();
    wait ((tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    if (suppress_sva) begin
      suppressed_rsp_intg_sva = 1'b1;
      $assertoff(0, tb.FpvSecCmTlulRspIntgCheck_A);
    end
    orig_d_data_intg = tb.dut.u_caliptra_ss_uart.tl_o.d_user.data_intg;
    corrupted_d_data = tb.dut.u_caliptra_ss_uart.tl_o.d_data ^ xor_mask;
    inject_active    = 1'b1;
    force tb.dut.u_caliptra_ss_uart.tl_o.d_user.data_intg = orig_d_data_intg;
    force tb.dut.u_caliptra_ss_uart.tl_o.d_data           = corrupted_d_data;
    fork : wait_d2h_data_hs begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1 &&
                               tb.dut.tl_h2d.d_ready === 1'b1));
          expected_d2h_intg_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  // Corrupt protected D2H response-header payload fields after u_rsp_intg_gen encodes rsp_intg.
  // field_sel: 0 = d_opcode (invoke on write/AccessAck), 1 = d_size, 2 = d_error.
  task automatic inject_d2h_rsp_payload_flip(int field_sel, bit suppress_sva = 1'b1);
    static tl_d_op_e                   corrupted_d_opcode;
    static logic [top_pkg::TL_SZW-1:0] corrupted_d_size;
    static logic                       corrupted_d_error;
    static logic [6:0]                 orig_d_rsp_intg;
    acquire_inject_lock();
    wait ((tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1) || !rst_ni);
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    #1ps;
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    if (suppress_sva) begin
      suppressed_rsp_intg_sva = 1'b1;
      $assertoff(0, tb.FpvSecCmTlulRspIntgCheck_A);
      if (field_sel == 0) begin
        suppressed_resp_opcode_sva = 1'b1;
        $assertoff(0, tb.dut.u_caliptra_ss_uart.tlul_assert_device.gen_device.respOpcode_A);
      end else if (field_sel == 1) begin
        suppressed_resp_sz_sva = 1'b1;
        $assertoff(0, tb.dut.u_caliptra_ss_uart.tlul_assert_device.gen_device.respSzEqReqSz_A);
      end
    end
    orig_d_rsp_intg = tb.dut.u_caliptra_ss_uart.tl_o.d_user.rsp_intg;
    inject_active   = 1'b1;
    force tb.dut.u_caliptra_ss_uart.tl_o.d_user.rsp_intg = orig_d_rsp_intg;
    case (field_sel)
      0: begin
        corrupted_d_opcode = tl_d_op_e'(tb.dut.u_caliptra_ss_uart.tl_o.d_opcode ^ 3'b001);
        force tb.dut.u_caliptra_ss_uart.tl_o.d_opcode = corrupted_d_opcode;
      end
      1: begin
        corrupted_d_size = tb.dut.u_caliptra_ss_uart.tl_o.d_size ^ 2'b01;
        force tb.dut.u_caliptra_ss_uart.tl_o.d_size = corrupted_d_size;
      end
      default: begin
        corrupted_d_error = tb.dut.u_caliptra_ss_uart.tl_o.d_error ^ 1'b1;
        force tb.dut.u_caliptra_ss_uart.tl_o.d_error = corrupted_d_error;
      end
    endcase
    fork : wait_d2h_rsp_payload_hs begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.u_caliptra_ss_uart.tl_o.d_valid === 1'b1 &&
                               tb.dut.tl_h2d.d_ready === 1'b1));
          expected_d2h_intg_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  // Inject a 1-cycle spurious single-bit write-enable fault on an actual u_reg.*_we net while the
  // bus is idle (en_i == 0), exercising reg_we_check[2] combinational fan-in and en_chk detection.
  task automatic inject_spurious_idle_we();
    acquire_inject_lock();
    fork : wait_idle_we_start begin
      fork
        @(negedge clk_i iff (tb.dut.tl_h2d.a_valid === 1'b0 &&
                             tb.dut.u_caliptra_ss_uart.u_reg.reg_we === 1'b0));
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    force tb.dut.u_caliptra_ss_uart.u_reg.intr_test_we = 1'b1;
    fork : wait_idle_we_end begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1));
          expected_reg_we_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  // Inject a simultaneous second write-enable net (selected by second_reg_idx among the 8 writable
  // CSRs in reg_we_check[11:0]) during an active CSR write (en_i == 1), exercising
  // caliptra_prim_onehot_check err_tree collision detection across every reachable tree level.
  task automatic inject_active_multibit_we(int second_reg_idx = 9);
    acquire_inject_lock();
    forever begin
      wait ((tb.dut.tl_h2d.a_valid === 1'b1 &&
             tb.dut.u_caliptra_ss_uart.u_reg.reg_we === 1'b1 &&
             tb.dut.u_caliptra_ss_uart.u_reg.addrmiss === 1'b0) || !rst_ni);
      if (!rst_ni) begin
        release_inject_lock();
        return;
      end
      #1ps;
      if (!rst_ni) begin
        release_inject_lock();
        return;
      end
      if (tb.dut.tl_h2d.a_valid === 1'b1 &&
          tb.dut.u_caliptra_ss_uart.u_reg.reg_we === 1'b1 &&
          tb.dut.u_caliptra_ss_uart.u_reg.addrmiss === 1'b0) begin
        break;
      end
    end
    expect_intg_err = 1'b1;
    inject_active   = 1'b1;
    case (second_reg_idx)
      0:       force tb.dut.u_caliptra_ss_uart.u_reg.intr_state_we   = 1'b1;
      1:       force tb.dut.u_caliptra_ss_uart.u_reg.intr_enable_we  = 1'b1;
      2:       force tb.dut.u_caliptra_ss_uart.u_reg.intr_test_we    = 1'b1;
      3:       force tb.dut.u_caliptra_ss_uart.u_reg.ctrl_we         = 1'b1;
      6:       force tb.dut.u_caliptra_ss_uart.u_reg.wdata_we        = 1'b1;
      7:       force tb.dut.u_caliptra_ss_uart.u_reg.fifo_ctrl_we    = 1'b1;
      11:      force tb.dut.u_caliptra_ss_uart.u_reg.timeout_ctrl_we = 1'b1;
      default: force tb.dut.u_caliptra_ss_uart.u_reg.ovrd_we         = 1'b1;
    endcase
    fork : wait_active_we_hs begin
      fork
        begin
          @(posedge clk_i iff (rst_ni === 1'b1 &&
                               tb.dut.tl_h2d.a_valid === 1'b1 &&
                               tb.dut.tl_d2h.a_ready === 1'b1));
          expected_reg_we_err_cnt++;
        end
        wait (!rst_ni);
      join_any
      disable fork;
    end join
    #1ps;
    release_inject_lock();
  endtask

  task automatic exercise_pre_intg_corners();
    inject_spurious_idle_we();
  endtask

  function automatic logic get_ctrl_tx();
    return tb.dut.u_caliptra_ss_uart.u_reg.ctrl_tx_qs;
  endfunction

  function automatic logic get_ovrd_txen();
    return tb.dut.u_caliptra_ss_uart.u_reg.ovrd_txen_qs;
  endfunction

  function automatic void set_cdc_rand_delay_en(bit en);
    tb.dut.u_caliptra_ss_uart.caliptra_ss_uart_core.sync_rx.u_caliptra_prim_cdc_rand_delay.gen_enable.cdc_instrumentation_enabled = en;
  endfunction

  function automatic bit is_other_live_owner(process owner);
    process self_proc = process::self();
    return (owner != null && owner != self_proc &&
            owner.status() != process::FINISHED &&
            owner.status() != process::KILLED);
  endfunction

  function automatic void set_force_status_rxidle(bit en);
    if (en) begin
      if (forced_status_rxidle && is_other_live_owner(rxidle_force_owner)) begin
        $fatal(1, "uart_sec_cm_if::set_force_status_rxidle(1) called while held by another live process");
      end
      forced_status_rxidle = 1'b1;
      rxidle_force_owner   = process::self();
      rxidle_force_gen++;
      force tb.dut.u_caliptra_ss_uart.caliptra_ss_uart_core.rx_uart_idle = 1'b1;
    end else begin
      if (forced_status_rxidle && is_other_live_owner(rxidle_force_owner)) begin
        $fatal(1, "uart_sec_cm_if::set_force_status_rxidle(0) called by non-owning process");
      end
      restore_status_rxidle_force();
    end
  endfunction

  // Inject a valid serial UART frame directly onto DUT cio_tx_o while CTRL.TX == 0 to verify
  // that uart_monitor and uart_scoreboard catch unexpected TX traffic even when TX is disabled.
  task automatic inject_spurious_tx_frame(byte data, realtime bit_period,
                                          bit en_parity, bit odd_parity);
    static logic drv_tx_bit;
    bit          parity_bit;
    acquire_inject_lock();
    if (!rst_ni) begin
      release_inject_lock();
      return;
    end
    parity_bit    = (^data) ^ odd_parity;
    inject_active = 1'b1;

    // Start bit (0)
    drv_tx_bit = 1'b0;
    force tb.dut.u_caliptra_ss_uart.cio_tx_o = drv_tx_bit;
    fork : wait_spurious_start begin
      fork
        #(bit_period);
        wait (!rst_ni);
      join_any
      disable fork;
    end join

    // 8 LSB-first data bits
    for (int i = 0; i < 8 && rst_ni; i++) begin
      drv_tx_bit = data[i];
      force tb.dut.u_caliptra_ss_uart.cio_tx_o = drv_tx_bit;
      fork : wait_spurious_data begin
        fork
          #(bit_period);
          wait (!rst_ni);
        join_any
        disable fork;
      end join
    end

    // Optional parity bit
    if (en_parity && rst_ni) begin
      drv_tx_bit = parity_bit;
      force tb.dut.u_caliptra_ss_uart.cio_tx_o = drv_tx_bit;
      fork : wait_spurious_parity begin
        fork
          #(bit_period);
          wait (!rst_ni);
        join_any
        disable fork;
      end join
    end

    // Stop bit (1)
    if (rst_ni) begin
      drv_tx_bit = 1'b1;
      force tb.dut.u_caliptra_ss_uart.cio_tx_o = drv_tx_bit;
      fork : wait_spurious_stop begin
        fork
          #(bit_period);
          wait (!rst_ni);
        join_any
        disable fork;
      end join
    end

    release_inject_lock();
  endtask

  // UART-local self-test helper to pause/resume AxiAwPayloadKnown_A on tb.axi_write_req_if
  // without adding test-only $assertoff hooks to the shared axi_agent interface.
  function automatic void set_aw_payload_known_assert(bit enable);
    if (enable) begin
      if (suppressed_aw_known_sva && is_other_live_owner(aw_known_assert_owner)) begin
        $fatal(1, "uart_sec_cm_if::set_aw_payload_known_assert(1) called by non-owning process");
      end
      restore_aw_payload_known_assert();
    end else begin
      if (suppressed_aw_known_sva && is_other_live_owner(aw_known_assert_owner)) begin
        $fatal(1, "uart_sec_cm_if::set_aw_payload_known_assert(0) called while held by another live process");
      end
      suppressed_aw_known_sva = 1'b1;
      aw_known_assert_owner   = process::self();
      aw_known_gen++;
      $assertoff(0, tb.axi_write_req_if.AxiAwPayloadKnown_A);
    end
  endfunction

  function automatic void begin_wreq_selftest(bit orig_en_assert, int unsigned orig_user_width);
    if (wreq_selftest_active && is_other_live_owner(wreq_selftest_owner)) begin
      $fatal(1, "uart_sec_cm_if::begin_wreq_selftest() called while held by another live process");
    end
    wreq_orig_en_assert      = orig_en_assert;
    wreq_orig_user_req_width = orig_user_width;
    wreq_selftest_active     = 1'b1;
    wreq_selftest_owner      = process::self();
    wreq_selftest_gen++;
  endfunction

  function automatic void end_wreq_selftest();
    if (wreq_selftest_active && is_other_live_owner(wreq_selftest_owner)) begin
      $fatal(1, "uart_sec_cm_if::end_wreq_selftest() called by non-owning process");
    end
    restore_wreq_selftest_state();
  endfunction

  initial begin
    if ($test$plusargs("force_rxidle_stuck_1")) begin
      force tb.dut.u_caliptra_ss_uart.caliptra_ss_uart_core.rx_uart_idle = 1'b1;
    end
  end

  initial begin
    if ($test$plusargs("force_rtl_sva_x_fault")) begin
      @(posedge rst_ni);
      wait (tb.axi_if.awvalid === 1'b1 && rst_ni === 1'b1);
      #1ps;
      force tb.dut.u_caliptra_ss_uart.cio_tx_o            = 1'bx;
      force tb.dut.u_caliptra_ss_uart.intr_tx_watermark_o = 1'bx;
      force tb.axi_if.awcache                             = 4'hx;
      @(posedge clk_i);
      #1ps;
      release tb.dut.u_caliptra_ss_uart.cio_tx_o;
      release tb.dut.u_caliptra_ss_uart.intr_tx_watermark_o;
      release tb.axi_if.awcache;
    end
  end

  initial begin
    if ($test$plusargs("force_csr_status_reset_fault")) begin
      force tb.dut.u_caliptra_ss_uart.u_reg.ctrl_tx_qs = 1'b1;
    end
  end
endinterface
