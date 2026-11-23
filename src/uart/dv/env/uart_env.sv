// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class uart_env extends dv_base_env #(
    .CFG_T              (uart_env_cfg),
    .COV_T              (uart_env_cov),
    .VIRTUAL_SEQUENCER_T(uart_virtual_sequencer),
    .SCOREBOARD_T       (uart_scoreboard)
  );
  `uvm_component_utils(uart_env)

  uart_agent         m_uart_agent;
  axi_mgr_agent      m_axi_agent;
  virtual uart_nf_if uart_nf_vif;

  `uvm_component_new

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(virtual axi_write_request_if)::get(this, "", "write_request_vif", cfg.m_axi_agent_cfg.write_request_vif)) begin
      `uvm_fatal(`gfn, "failed to get write_request_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual axi_write_data_if)::get(this, "", "write_data_vif", cfg.m_axi_agent_cfg.write_data_vif)) begin
      `uvm_fatal(`gfn, "failed to get write_data_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual axi_write_response_if)::get(this, "", "write_response_vif", cfg.m_axi_agent_cfg.write_response_vif)) begin
      `uvm_fatal(`gfn, "failed to get write_response_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual axi_read_request_if)::get(this, "", "read_request_vif", cfg.m_axi_agent_cfg.read_request_vif)) begin
      `uvm_fatal(`gfn, "failed to get read_request_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual axi_read_data_if)::get(this, "", "read_data_vif", cfg.m_axi_agent_cfg.read_data_vif)) begin
      `uvm_fatal(`gfn, "failed to get read_data_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual uart_sec_cm_if)::get(this, "", "sec_cm_vif", cfg.sec_cm_vif)) begin
      `uvm_fatal(`gfn, "failed to get sec_cm_vif from uvm_config_db")
    end
    if (!uvm_config_db#(virtual uart_nf_if)::get(this, "", "uart_nf_vif", uart_nf_vif)) begin
      `uvm_fatal(`gfn, "failed to get uart_nf_vif from uvm_config_db")
    end
    cfg.m_axi_agent_cfg.en_cov = cfg.en_cov;
    m_axi_agent = axi_mgr_agent::type_id::create("m_axi_agent", this);
    uvm_config_db#(axi_agent_cfg)::set(this, "m_axi_agent*", "cfg", cfg.m_axi_agent_cfg);

    m_uart_agent = uart_agent::type_id::create("m_uart_agent", this);
    uvm_config_db#(uart_agent_cfg)::set(this, "m_uart_agent*", "cfg", cfg.m_uart_agent_cfg);
    cfg.m_uart_agent_cfg.en_cov = cfg.en_cov;
    if (!uvm_config_db#(intr_vif)::get(this, "", "intr_vif", cfg.intr_vif)) begin
      `uvm_fatal(`gfn, "failed to get intr_vif from uvm_config_db")
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    if (cfg.is_active) begin
      cfg.ral.default_map.set_sequencer(m_axi_agent.get_register_layering_sequencer(),
                                        m_axi_agent.get_layered_reg_adapter());
      virtual_sequencer.axi_agent_h = m_axi_agent;
    end
    if (cfg.en_scb) begin
      m_uart_agent.monitor.tx_analysis_port.connect(scoreboard.uart_tx_fifo.analysis_export);
      m_uart_agent.monitor.rx_analysis_port.connect(scoreboard.uart_rx_fifo.analysis_export);
    end
    if (cfg.is_active && cfg.m_uart_agent_cfg.is_active) begin
      virtual_sequencer.uart_sequencer_h = m_uart_agent.sequencer;
    end
  endfunction

  task run_phase(uvm_phase phase);
    super.run_phase(phase);
    // Continuously mirror authoritative RTL line_loopback independent of en_scb and RAL callbacks.
    // Fail closed while rst_ni !== 1 or line_loopback !== 0, assert immediately on 0->1, and hold
    // 1->0 deassertion by #1ps to match uart_if's inertially delayed uart_tx_int sampling path.
    fork
      forever begin
        bit raw_suppress = (uart_nf_vif.rst_ni !== 1'b1) || (uart_nf_vif.line_loopback !== 1'b0);
        if (raw_suppress) begin
          cfg.m_uart_agent_cfg.suppress_log_severity_escalation = 1'b1;
          @(uart_nf_vif.line_loopback or uart_nf_vif.rst_ni);
        end else begin
          fork : llpbk_deassert_hold begin
            fork
              begin
                #1ps;
                if ((uart_nf_vif.rst_ni === 1'b1) && (uart_nf_vif.line_loopback === 1'b0)) begin
                  cfg.m_uart_agent_cfg.suppress_log_severity_escalation = 1'b0;
                end
              end
              wait ((uart_nf_vif.rst_ni !== 1'b1) || (uart_nf_vif.line_loopback !== 1'b0));
            join_any
            disable fork;
          end join
          if ((uart_nf_vif.rst_ni === 1'b1) && (uart_nf_vif.line_loopback === 1'b0)) begin
            @(uart_nf_vif.line_loopback or uart_nf_vif.rst_ni);
          end
        end
      end
    join_none
    if (cfg.is_active) begin
      fork
        m_axi_agent.run_layered_register_vseq();
      join_none
    end
  endtask

  // Keep end-of-test security integrity fault-count reconciliations independent of cfg.en_scb so
  // +en_scb=0 runs (e.g., automated CSR suites) always enforce observed-vs-expected counts.
  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (cfg.sec_cm_vif != null) begin
      `DV_CHECK_EQ(cfg.sec_cm_vif.total_h2d_intg_err_cnt,
                   cfg.sec_cm_vif.expected_h2d_intg_err_cnt,
                   "Observed H2D TL-UL integrity error count mismatch vs expected injections")
      `DV_CHECK_EQ(cfg.sec_cm_vif.total_reg_we_err_cnt,
                   cfg.sec_cm_vif.expected_reg_we_err_cnt,
                   "Observed u_prim_reg_we_check error count mismatch vs expected injections")
      `DV_CHECK_EQ(cfg.sec_cm_vif.total_d2h_intg_err_cnt,
                   cfg.sec_cm_vif.expected_d2h_intg_err_cnt,
                   "Observed D2H TL-UL integrity error count mismatch vs expected injections")
      if (!cfg.sec_cm_vif.expect_intg_err) begin
        `DV_CHECK_EQ(cfg.sec_cm_vif.intg_error, 1'b0,
                     "Unexpected sticky intg_err_o asserted at EOT")
      end
    end
  endfunction

endclass
