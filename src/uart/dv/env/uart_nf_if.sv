// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Interface for monitoring the state of the UART RX noise filter
interface uart_nf_if (
  input              clk_i,
  input              rst_ni
);
  logic rx_sync;
  logic rx_sync_q1;
  logic rx_sync_q2;
  logic rx_enable;
  logic rxnf_enable;
  logic rx_in;
  logic tx_fifo_rready;
  logic tx_suppressed;
  logic line_loopback;
  logic rx_rdata_tl_accept;
  logic rx_rdata_re;
  logic rx_fifo_rvalid;

  clocking cb @(posedge clk_i);
    input rx_sync;
    input rx_sync_q1;
    input rx_sync_q2;
    input rx_enable;
    input rxnf_enable;
    input rx_in;
    input tx_fifo_rready;
    input tx_suppressed;
    input rx_rdata_tl_accept;
    input rx_rdata_re;
    input rx_fifo_rvalid;
  endclocking
endinterface
