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

// Immutable complementary legal base plan; CPU-local aliases are intentional across quiescent traffic epochs.
class usb_address_epoch_cfg extends uvm_object;
  `uvm_object_utils(usb_address_epoch_cfg)

  localparam logic [31:0] LIST_MASK = 32'hffff_ff00;
  localparam logic [31:0] DATA_MASK = 32'hfffe_0000;
  localparam int unsigned EPOCHS = 4;
  int unsigned random_iterations = 2;
  int unsigned source_id = 0;
  int unsigned packet_bytes = 512;
  // Finish software-owned relocation within one frame, before the USB2 suspend-idle threshold.
  time reconfigure_timeout = USB_FS_FRAME_PERIOD;
  time command_timeout = USB_DEFAULT_LINK_TIMEOUT;
  protected rand logic [15:0] list_high;
  protected rand bit placement_order;
  protected rand logic [14:0] data_page;
  protected bit sealed;

  // Construct the seeded plan through the factory before the environment starts.
  function new(string name = "usb_address_epoch_cfg");
    super.new(name);
    sealed = 0;
  endfunction

  // Reject accidental regeneration after the per-test random plan is committed.
  function void pre_randomize();
    if (sealed) `uvm_fatal("USB_ADDRESS_CFG", "Address epoch plan cannot be randomized again after sealing")
  endfunction

  // Seal after checked randomization; no runtime source may silently change the plan.
  function void seal();
    uvm_cmdline_processor clp;
    string seed;

    if (sealed || !(packet_bytes inside {64,512}) || random_iterations === 0 || random_iterations > 256)
      `uvm_fatal("USB_ADDRESS_CFG", "Address plan requires legal bulk geometry/count and one seal operation")
    sealed = 1;
    clp = uvm_cmdline_processor::get_inst();
    if (clp.get_arg_value("+ntb_random_seed=", seed) == 0) seed = "see simulator replay header";
    `uvm_info("USB_ADDRESS_CFG", $sformatf("Sealed four-epoch address plan: M=%0d random_per_epoch=%0d list1=%08h data1=%08h",
      packet_bytes, random_iterations, list_base(1), data_base(1)), UVM_LOW)
    `uvm_info("USB_ADDRESS_CFG", $sformatf("Address seed_arg=%s; epoch2 complements every implemented bit; epochs0/3 use zero", seed), UVM_LOW)
  endfunction

  // Return legal logical list base; complementary low bits retain the proven local layout windows.
  function logic [31:0] list_base(int unsigned epoch);
    logic [31:0] pattern;

    if (!sealed) `uvm_fatal("USB_ADDRESS_CFG", "Address plan accessed before sealing")
    pattern = {list_high, placement_order ? 8'haa : 8'h55, 8'h00};
    case (epoch)
      0,3: return 0;
      1: return pattern;
      2: return (~pattern) & LIST_MASK;
      default: begin `uvm_fatal("USB_ADDRESS_CFG", "Address epoch index outside the sealed four-epoch domain") return 'x; end
    endcase
  endfunction

  // Return a legal 128-KiB data page without inventing unimplemented low bits.
  function logic [31:0] data_base(int unsigned epoch);
    logic [31:0] pattern;

    if (!sealed) `uvm_fatal("USB_ADDRESS_CFG", "Data plan accessed before sealing")
    pattern = {data_page, 17'b0};
    case (epoch)
      0,3: return 0;
      1: return pattern;
      2: return (~pattern) & DATA_MASK;
      default: begin `uvm_fatal("USB_ADDRESS_CFG", "Data epoch index outside the sealed four-epoch domain") return 'x; end
    endcase
  endfunction
endclass
