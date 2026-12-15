// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

interface usb_ocp_fsm_observation_if (
  input logic clk,
  input logic rst_n,
  input logic [2:0] arb_state,
  input logic [2:0] decoder_state,
  input logic setup_vld,
  input logic [63:0] setup_pkt,
  input logic [11:0] setup_generation,
  input logic setup_owner_ocp,
  input logic ctrl_out_vld,
  input logic ctrl_out_rdy,
  input logic ctrl_in_vld,
  input logic ctrl_in_rdy,
  input logic ctrl_abort,
  input logic ctrl_done,
  input logic claim_abort,
  input logic fw_error_req,
  input logic fifo_reservation_active,
  input logic fifo_batch_reset
);
  timeunit 1ns;
  timeprecision 1ps;
  import uvm_pkg::*;
  `include "uvm_macros.svh"

  // Diagnostic encodings only. USB packets and the existing scoreboard,
  // not these values, decide command correctness.
  localparam logic [2:0] ARB_IDLE = 0, ARB_MIRROR = 1, ARB_META_WAIT = 2,
                         ARB_DATA = 3, ARB_STATUS = 4, ARB_PROT_STALL = 5;
  localparam logic [2:0] DEC_IDLE = 0, DEC_WRITE = 1, DEC_READ = 2,
                         DEC_STALL = 3, DEC_WAIT = 4, DEC_RDONE = 5;
  logic ctrl_out_drain;
  assign ctrl_out_drain = ctrl_out_vld && ctrl_out_rdy;
  // setup_vld is the arbiter's validated OCP-claim publication, not a raw
  // SETUP token. setup_owner_ocp/generation describe the last completed SETUP.
  logic setup_claim_qualified;
  assign setup_claim_qualified = setup_vld;

  // Sample handshakes before the edge and registered states after NBA.
  // Continuous inputs remain available for an edge-qualified reset actor.
  clocking sample_cb @(posedge clk);
    default input #1step;
    input rst_n, setup_vld, setup_pkt, setup_generation, setup_owner_ocp;
    input ctrl_out_drain, ctrl_in_vld, ctrl_in_rdy;
    input ctrl_abort, ctrl_done, claim_abort, fw_error_req, fifo_reservation_active;
    input fifo_batch_reset;
    input arb_before = arb_state;
    input decoder_before = decoder_state;
    input #0 arb_state, decoder_state;
  endclocking

  // Preserve the actual pre-reset origins even when asynchronous reset
  // updates state registers in the same time slot.
  clocking reset_cb @(negedge rst_n);
    default input #1step;
    input arb_state, decoder_state, setup_vld, setup_owner_ocp;
    input ctrl_out_drain, ctrl_in_vld, ctrl_in_rdy;
  endclocking

  longint unsigned samples = 0;
  longint unsigned arb_edges[6][6] = '{default:'{default:0}};
  longint unsigned decoder_edges[6][6] = '{default:'{default:0}};
  longint unsigned arb_cycles[6] = '{default:0};
  longint unsigned decoder_cycles[6] = '{default:0};
  longint unsigned reset_edges = 0;
  longint unsigned arb_reset_origins[6] = '{default:0};
  longint unsigned decoder_reset_origins[6] = '{default:0};
  longint unsigned setup_publications = 0;
  longint unsigned claimed_publications = 0;
  longint unsigned out_drains = 0;
  longint unsigned abort_samples = 0;
  longint unsigned done_samples = 0;
  longint unsigned fifo_reset_samples = 0;
  logic [2:0] previous_arb, previous_decoder;
  bit previous_valid = 0;
  realtime last_reset_at = 0.0;
  time last_sample_at = 0;
  logic [2:0] reset_arb_state, reset_decoder_state;
  logic reset_setup_vld, reset_setup_owner_ocp, reset_out_drain;

  always @(reset_cb) begin
    reset_edges++;
    last_reset_at = $realtime;
    reset_arb_state = reset_cb.arb_state;
    reset_decoder_state = reset_cb.decoder_state;
    reset_setup_vld = reset_cb.setup_vld;
    reset_setup_owner_ocp = reset_cb.setup_owner_ocp;
    reset_out_drain = reset_cb.ctrl_out_drain;
    if (!$isunknown(reset_cb.arb_state) && reset_cb.arb_state < 6)
      arb_reset_origins[reset_cb.arb_state]++;
    if (!$isunknown(reset_cb.decoder_state) && reset_cb.decoder_state < 6)
      decoder_reset_origins[reset_cb.decoder_state]++;
    previous_valid = 0;
  end

  always @(sample_cb) begin
    samples++;
    last_sample_at = $time;
    if (rst_n === 1'b0 || sample_cb.rst_n === 1'b0) begin
      previous_valid = 0;
    end else if (rst_n !== 1'b1 ||
                 $isunknown({sample_cb.arb_state, sample_cb.decoder_state}) ||
                 sample_cb.arb_state >= 6 || sample_cb.decoder_state >= 6) begin
      previous_valid = 0;
      `uvm_error("OCP_FSM_SAMPLE", "Unknown reset or reserved registered FSM encoding")
    end else begin
      arb_cycles[sample_cb.arb_state]++;
      decoder_cycles[sample_cb.decoder_state]++;
      if (previous_valid) begin
        arb_edges[previous_arb][sample_cb.arb_state]++;
        decoder_edges[previous_decoder][sample_cb.decoder_state]++;
      end
      if (sample_cb.setup_vld === 1'b1) begin
        setup_publications++;
        claimed_publications++;
      end
      if (sample_cb.ctrl_out_drain === 1'b1) out_drains++;
      if (sample_cb.ctrl_abort === 1'b1) abort_samples++;
      if (sample_cb.ctrl_done === 1'b1) done_samples++;
      if (sample_cb.fifo_batch_reset === 1'b1) fifo_reset_samples++;
      previous_arb = sample_cb.arb_state;
      previous_decoder = sample_cb.decoder_state;
      previous_valid = 1;
    end
  end

endinterface
