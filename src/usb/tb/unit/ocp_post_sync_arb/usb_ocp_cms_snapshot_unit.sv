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

module usb_ocp_cms_snapshot_unit(output bit done);
  timeunit 1ns;
  timeprecision 1ps;
  import uvm_pkg::*;
  import caliptra_ss_usb_ocp_recovery_tb_pkg::*;
  `include "uvm_macros.svh"

  bit clk = 0;
  bit rst_n = 0;
  logic [7:0] count, cmd, cms;
  logic [15:0] offset;
  logic sel, wr, rd;
  logic [31:0] wdata, rdata;
  logic [3:0] strb;
  logic ack, err;
  int unsigned written, capacity, max_transfer, cases;

  always #1.25ns clk = !clk;

  usb_ocp_recovery_cms_fifo dut (
    .clk(clk), .rst_ni(rst_n), .num_cms_regions(count),
    .fifo_rb_sel(sel), .fifo_rb_cmd(cmd), .fifo_rb_offset(offset),
    .fifo_rb_wr(wr), .fifo_rb_rd(rd), .fifo_rb_wdata(wdata),
    .fifo_rb_wstrb(strb), .fifo_rb_rdata(rdata),
    .fifo_rb_ack(ack), .fifo_rb_err(err),
    .ext_fifo_ctrl_0_access(1'b0), .ext_fifo_ctrl_1_access(1'b0),
    .ext_fifo_data_read(1'b0), .ext_fifo_data_write(1'b0),
    .ext_cpuif_req_is_wr(1'b0), .ext_cpuif_wr_data('0),
    .ext_cpuif_wr_strb('0), .fifo_abort_i(1'b0), .fifo_reset_i(1'b0),
    .image_push_done(), .fifo_overflow(), .payload_available(),
    .batch_aborted(), .fifo_free_dwords(), .fifo_image_remaining_dwords(),
    .fifo_ctrl_cms(cms), .fifo_ctrl_reset(), .fifo_ctrl_image_size(),
    .fifo_status_word_0(), .fifo_status_word_1(), .fifo_status_word_2(),
    .fifo_status_word_3(), .fifo_status_word_4(), .fifo_data_peek()
  );

  task automatic ocp_do_access(input bit write_access,
      input logic [7:0] command, input logic [15:0] word_offset,
      input logic [31:0] data, input logic [3:0] byte_enable,
      output logic [31:0] response);
    @(negedge clk);
    sel = 1;
    wr = write_access;
    rd = !write_access;
    cmd = command;
    offset = word_offset;
    wdata = data;
    strb = byte_enable;
    #1ps;
    if (ack !== 1'b1 || err !== 1'b0)
      `uvm_fatal("OCP_CMS_SNAPSHOT", "Backend access did not complete successfully.")
    response = rdata;
    @(posedge clk);
    #1ps;
    sel = 0;
    wr = 0;
    rd = 0;
  endtask

  task automatic ocp_do_select(input logic [7:0] selector);
    logic [31:0] unused_response;
    ocp_do_access(1, OCP_CMD_INDIRECT_FIFO_CTRL, 0,
      {16'(capacity), 8'h00, selector}, 4'hf, unused_response);
    ocp_do_access(1, OCP_CMD_INDIRECT_FIFO_CTRL, 1, 0, 4'h3, unused_response);
    if (cms !== selector)
      `uvm_fatal("OCP_CMS_SNAPSHOT", "CMS selection did not commit.")
  endtask

  task automatic ocp_do_push();
    logic [31:0] unused_response;
    ocp_do_access(1, OCP_CMD_INDIRECT_FIFO_DATA, 0,
      32'h12340000 + written, 4'hf, unused_response);
    written++;
  endtask

  task automatic ocp_do_check_word(input logic [15:0] word_offset,
      input logic [31:0] expected);
    logic [31:0] actual;
    ocp_do_access(0, OCP_CMD_INDIRECT_FIFO_STATUS, word_offset, 0, 0, actual);
    if (actual !== expected)
      `uvm_fatal("OCP_CMS_SNAPSHOT", $sformatf(
        "count=%0d CMS=%0d word=%0d actual=%08h expected=%08h",
        count, cms, word_offset, actual, expected))
  endtask

  task automatic ocp_do_check_snapshot(input logic [7:0] selector);
    logic [31:0] actual;
    logic [7:0] expected_region;
    // OCP Recovery v1.1 Sec 9.2; all advertised regions are recovery code here.
    expected_region = selector < count ?
      OCP_REGION_RECOVERY_CODE_WO : OCP_REGION_UNSUPPORTED;
    ocp_do_access(0, OCP_CMD_INDIRECT_FIFO_STATUS, 0, 0, 0, actual);
    if (actual[15:8] !== expected_region)
      `uvm_fatal("OCP_CMS_SNAPSHOT", $sformatf(
        "New snapshot count=%0d CMS=%0d returned region=%02h expected=%02h",
        count, selector, actual[15:8], expected_region))
  endtask

  task automatic ocp_do_check_interruption(
      input logic [7:0] old_selector, input logic [7:0] new_selector);
    int unsigned snapshot_written;
    ocp_do_select(old_selector);
    ocp_do_check_snapshot(old_selector);
    ocp_do_check_word(1, written);
    if (old_selector < count)
      ocp_do_push();
    // Stop before the final STATUS word, then change CMS without RESET.
    ocp_do_select(new_selector);
    if (new_selector < count)
      ocp_do_push();
    snapshot_written = written;
    ocp_do_check_snapshot(new_selector);
    // Live progress may change, but later words must use this new snapshot.
    ocp_do_select(count - 8'd1);
    ocp_do_push();
    ocp_do_check_word(1, snapshot_written);
    ocp_do_check_word(2, 0);
    ocp_do_check_word(3, capacity);
    ocp_do_check_word(4, max_transfer);
    ocp_do_check_snapshot(count - 8'd1);
    ocp_do_check_word(1, written);
    ocp_do_check_word(2, 0);
    ocp_do_check_word(3, capacity);
    ocp_do_check_word(4, max_transfer);
    cases++;
  endtask

  initial begin
    logic [31:0] response;
    logic [7:0] counts[4] = '{8'd1, 8'd2, 8'd7, 8'd255};
    done = 0;
    sel = 0;
    wr = 0;
    rd = 0;
    count = 1;
    cmd = 0;
    offset = 0;
    wdata = 0;
    strb = 0;
    written = 0;
    cases = 0;
    repeat (3) @(negedge clk);
    rst_n = 1;
    // Discover implementation-defined sizes through the public register port.
    ocp_do_access(0, OCP_CMD_INDIRECT_FIFO_STATUS, 0, 0, 0, response);
    ocp_do_check_word(1, 0);
    ocp_do_check_word(2, 0);
    ocp_do_access(0, OCP_CMD_INDIRECT_FIFO_STATUS, 3, 0, 0, response);
    capacity = response;
    ocp_do_access(0, OCP_CMD_INDIRECT_FIFO_STATUS, 4, 0, 0, response);
    max_transfer = response;
    if (capacity <= 16 || max_transfer == 0 || max_transfer > capacity)
      `uvm_fatal("OCP_CMS_SNAPSHOT", "Invalid capacity for bounded snapshot checks.")
    foreach (counts[i]) begin
      @(negedge clk);
      count = counts[i];
      ocp_do_check_interruption(count - 8'd1, count);
      ocp_do_check_interruption(count, count - 8'd1);
    end
    if (cases != 8 || written != 16)
      `uvm_fatal("OCP_CMS_SNAPSHOT", "Snapshot checks did not all execute.")
    `uvm_info("OCP_CMS_SNAPSHOT",
      "USB_OCP_CMS_SNAPSHOT_PASS: eight interrupted reads, both CMS directions, coherent later words.", UVM_NONE)
    done = 1;
  end
endmodule
