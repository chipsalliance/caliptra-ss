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

// Counts writes on a DUT packet-SRAM port per word address. The SRAM model is
// outside the DUT, so this observes the wrapper's memory-port output, including
// writes whose data equals the word's previous contents.
interface usb_packet_memory_monitor_if (
  input logic clk,
  input logic req,
  input logic write,
  input logic [31:0] word_addr
);
  timeunit 1ns;
  timeprecision 1ps;

  int unsigned write_count[logic [31:0]];

  // Sample on the same edge and qualifiers as caliptra_prim_generic_ram_1p.
  always @(posedge clk) begin
    if (req === 1'b1 && write === 1'b1) begin
      if (write_count.exists(word_addr)) write_count[word_addr]++;
      else write_count[word_addr] = 1;
    end
  end

  function automatic int unsigned get_write_count(logic [31:0] addr);
    return write_count.exists(addr) ? write_count[addr] : 0;
  endfunction
endinterface
