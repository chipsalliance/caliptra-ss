// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class uart_env_cfg extends dv_base_env_cfg #(.RAL_T(uart_reg_block));
  intr_vif intr_vif;
  virtual uart_sec_cm_if sec_cm_vif;

  // ext component cfgs
  rand uart_agent_cfg   m_uart_agent_cfg;
  rand axi_agent_cfg    m_axi_agent_cfg;

  uint num_interrupts;

  // during break error, DUT will trigger additional frame/parity errors, which mon doesn't catch
  // disable parity/frame check in this period
  bit  disable_scb_rx_parity_check;
  bit  disable_scb_rx_frame_check;
  bit  en_scb_checks = 1'b1;

  // Scoreboard comparison counters and corruption self-test knobs
  int unsigned scb_tx_compared_cnt;
  int unsigned scb_rx_compared_cnt;
  int unsigned scb_status_compared_cnt;
  int unsigned scb_fifo_status_compared_cnt;
  int unsigned scb_intr_compared_cnt;
  bit          inject_scb_tx_corrupt;
  bit          inject_scb_rx_corrupt;
  bit          inject_scb_status_corrupt;
  bit          inject_scb_fifo_status_corrupt;
  bit          inject_scb_intr_corrupt;

  // Per-instance RX FIFO reset drain-target progression (avoids static vseq state)
  bit          rx_drain_init        = 1'b0;
  int          next_rx_drain_target = 0;

  `uvm_object_utils_begin(uart_env_cfg)
    `uvm_field_object(m_uart_agent_cfg, UVM_DEFAULT)
    `uvm_field_object(m_axi_agent_cfg, UVM_DEFAULT)
  `uvm_object_utils_end

  `uvm_object_new

  virtual function void initialize();
    ral_type_name = "uart_reg_block";
    initialize_ral(32, 32, 4);
    ral.set_base_addr(32'h0);
    // create uart agent config obj
    m_uart_agent_cfg = uart_agent_cfg::type_id::create("m_uart_agent_cfg");
    // Fail closed prior to run_phase() until uart_env observes rst_ni===1 && line_loopback===0.
    m_uart_agent_cfg.suppress_log_severity_escalation = 1'b1;
    m_axi_agent_cfg = axi_agent_cfg::type_id::create("m_axi_agent_cfg");
    m_axi_agent_cfg.cov_max_axsize = 4;    // sizes 0..4 (8b..128b, incl. oversize SLVERR checks)
    m_axi_agent_cfg.cov_en_exokay  = 1'b0; // uart_axi has EX_EN=0 (no exclusive monitor)
    m_axi_agent_cfg.cov_en_decerr  = 1'b0; // point-to-point subordinate (no DECERR)
    // set num_interrupts (virtual interfaces are fetched with component scope in uart_env::build_phase)
    num_interrupts = ral.intr_state.get_n_used_bits();
  endfunction

  // uart doesn't have reset pin. When reset occurs/clears,
  // need to call reset function in uart_agent_cfg
  virtual function void reset_asserted();
    super.reset_asserted();
    m_uart_agent_cfg.reset_asserted();
  endfunction

  virtual function void reset_deasserted();
    super.reset_deasserted();
    m_uart_agent_cfg.reset_deasserted();
  endfunction
  virtual function bit stop_transaction_generators();
    return under_reset;
  endfunction
endclass
