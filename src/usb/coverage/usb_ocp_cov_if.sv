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

// Exercise evidence only. No virtual interface is published and no signal
// here may drive stimulus, expected data, or the functional completion gate.
interface usb_ocp_cov_if #(parameter int HUB_ADDR_WIDTH = 8) (
  input logic clk,
  input logic rst_n,
  input logic hub_select,
  input logic [1:0] hub_transfer,
  input logic hub_write,
  input logic [HUB_ADDR_WIDTH-1:0] hub_address,
  input logic hub_ready_in,
  input logic hub_ready_out,
  input logic [31:0] hub_data,
  input logic ocp_request,
  input logic fifo_push,
  input logic fifo_pop,
  input logic [7:0] activate,
  input logic [7:0] reset_ctrl,
  input logic [1:0] host_we, ext_we,
  input logic [31:0] ext_data,
  input logic image_activated
);
  logic enabled;
  logic hub_control_pending;
  initial enabled = $test$plusargs("usb_ocp_cov");
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) hub_control_pending <= 0;
    else if (hub_ready_in)
      // Hub CONTROL is byte offset 0x30; this AHB port has word addresses.
      hub_control_pending <= hub_select && hub_transfer[1] && hub_write &&
                             hub_address == HUB_ADDR_WIDTH'('h0c);
  end

  `ifdef FCOV
  ocp_cov_hub_enable: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    hub_control_pending && hub_ready_out && hub_data[0] && !hub_data[16]);
  ocp_cov_hub_connect: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    hub_control_pending && hub_ready_out && hub_data[0] && hub_data[16]);
  ocp_cov_request: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    ocp_request);
  ocp_cov_fifo_push: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    fifo_push);
  ocp_cov_fifo_pop: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    fifo_pop);
  ocp_cov_activate: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    activate == 8'h0f);
  ocp_cov_activate_clear: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    (activate == 8'h0f) ##1 (activate == 0));
  // Sample the issued writer and *prior* stored byte together. Checking a
  // zero readback alone cannot distinguish W1C from an ignored write.
  for (genvar f = 0; f < 2; f++) begin : g_request
    logic [7:0] stored, mask;
    assign stored = f == 0 ? reset_ctrl : activate;
    assign mask = f == 0 ? ext_data[7:0] : ext_data[23:16];
    host_set: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (host_we[f] && stored == 0) ##1 (stored != 0));
    host_replace_zero: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (host_we[f] && stored != 0) ##1 (stored == 0));
    ext_cannot_set: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (ext_we[f] && mask != 0 && stored == 0) ##1 (stored == 0));
    ext_preserve: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (ext_we[f] && mask == 0 && stored != 0) ##1 $stable(stored));
    ext_partial_ack: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (ext_we[f] && (stored & mask) != 0 && (stored & ~mask) != 0)
      ##1 (stored == $past(stored & ~mask)));
    ext_full_ack: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
      (ext_we[f] && stored != 0 && (stored & ~mask) == 0) ##1 (stored == 0));
  end
  ocp_cov_activation_partial_ack: cover property (@(posedge clk) disable iff (!rst_n || !enabled)
    (ext_we[1] && activate == 8'h0f && image_activated) ##1
    (activate != 0 && activate != 8'h0f && !image_activated));
  `endif
endinterface
