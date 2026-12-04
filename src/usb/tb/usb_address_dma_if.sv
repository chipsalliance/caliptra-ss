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

// TB-only read-only abstraction of existing DMA module ports before masking, and the actual packet-SRAM port.
interface usb_address_dma_if(input logic clk, input logic reset_n);
  timeunit 1ns;
  timeprecision 1ps;
  logic request;
  logic grant;
  logic write;
  logic [31:0] address;
  logic [31:0] list_program;
  logic [31:0] data_program;
  logic [31:0] physical_address;
  logic memory_request;
  logic memory_write;
  logic traffic_active;

  clocking monitor_cb @(posedge clk);
    default input #1step;
    input reset_n, request, grant, write, address, list_program, data_program;
    input physical_address, memory_request, memory_write, traffic_active;
  endclocking
endinterface
