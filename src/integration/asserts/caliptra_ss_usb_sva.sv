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



`include "caliptra_ss_top_tb_path_defines.svh"

module caliptra_ss_usb_sva ();
 import uvm_pkg::*;
`include "uvm_macros.svh"

  wire usb_self_powered_pin      = `CPTRA_SS_TOP_PATH.usb_core_i.USB_self_powered;

  // Primary output under check. cptra_ss_usb_frametoggle_o is the USB
  // frame/microframe timing toggle leaving caliptra_ss_top. It is driven from
  // usb_core_i .usb_frametoggle, which is in turn the u_hub_compound
  // USB_FrameToggle output (see the .USB_FrameToggle port map in
  // third_party/usb2/src/integration/rtl/ip_xxx_3511_hs_mem_compound_wrapper.sv).
  wire usb_frametoggle_pin       = `CPTRA_SS_TOP_PATH.cptra_ss_usb_frametoggle_o;

  logic waive_chk_at_sim_begin   = 1;

  // Explicit signal events exclude UVM report internals from sensitivity.
  `define TOP_TO_COMPOUND_CONN(top_sig, compound_sig, sig_name) \
      wire compound_conn_chk``compound_sig = `CPTRA_SS_TOP_PATH.usb_core_i.u_hub_compound.compound_sig;\
      \
      always begin \
        if(waive_chk_at_sim_begin == 0) begin \
          CHK_``sig_name``_UNKNOWN : assert #0 ($isunknown(top_sig) == 0) else \
            `uvm_error("caliptra_ss_usb_sva", $sformatf("%s is unknown", `"sig_name`")) \
          CHK_``sig_name``_COMPOUND : assert #0 (top_sig === compound_conn_chk``compound_sig) \
            else `uvm_error("caliptra_ss_usb_sva", $sformatf("%s value mismatch between top(%b) and compound value(%b)", `"sig_name`" , top_sig, compound_conn_chk``compound_sig)) \
        end \
        @(top_sig, compound_conn_chk``compound_sig, waive_chk_at_sim_begin); \
      end

  `define COMPOUND_TIE_INPUT(compound_sig, tie_val, sig_name) \
      wire compound_tie_chk_``compound_sig = `CPTRA_SS_TOP_PATH.usb_core_i.u_hub_compound.compound_sig;\
      \
      always begin \
        if(waive_chk_at_sim_begin == 0) begin \
          $display($sformatf("[caliptra_ss_usb_sva] checking the tie value of %s", `"sig_name`")); \
          CHK_``sig_name``_TIE : assert (tie_val === compound_tie_chk_``compound_sig) \
            else `uvm_error("caliptra_ss_usb_sva", $sformatf("[caliptra_ss_usb_sva] %s not tie to %b", `"sig_name`" , tie_val)) \
        end \
        @(compound_tie_chk_``compound_sig, waive_chk_at_sim_begin); \
      end

  initial begin
    waive_chk_at_sim_begin = 1;
    #1us;
    waive_chk_at_sim_begin = 0;
  end

  always begin
    if(waive_chk_at_sim_begin == 0) begin
      automatic string err_msg = $sformatf("USB_self_powered input of usb_core_i is %0b, expected 1'b1 (see the .USB_self_powered tie-off in caliptra_ss_top.sv). Descriptor bmAttributes would report bus-powered (0x80) and GET_STATUS(Device) bit0 would be 0.", usb_self_powered_pin);
      $display("[caliptra_ss_usb_sva] checking USB_self_powered input of usb_core_i");
      CHK_SELF_POWERED_WRAPPER: assert (usb_self_powered_pin === 1'b1) else
          `uvm_error("caliptra_ss_usb_sva", err_msg)
    end
    @(usb_self_powered_pin, waive_chk_at_sim_begin);
  end

  `COMPOUND_TIE_INPUT(USB_self_powered,1, SELF_POWERED)
  `COMPOUND_TIE_INPUT(sys_donotwakeup_n, 1, DONOT_WAKEUP)
  `COMPOUND_TIE_INPUT(sys_dev_wakeup_n, 1, DEV_WAKEUP_N)
  `COMPOUND_TIE_INPUT(USB_EnableHub, 0, ENABLE_HUB)

  // Primary-output connectivity. The cptra_ss_usb_frametoggle_o pin must carry
  // the u_hub_compound USB_FrameToggle value with no inversion, gating or
  // tie-off anywhere along caliptra_ss_top -> usb_core_i -> u_hub_compound.
  // CHK_USB_FRAMETOGGLE_UNKNOWN also catches the case where the pin is left
  // dangling and therefore reads X.
  `TOP_TO_COMPOUND_CONN(usb_frametoggle_pin, USB_FrameToggle, USB_FRAMETOGGLE)

  `undef COMPOUND_TIE_INPUT

  `undef TOP_TO_COMPOUND_CONN
endmodule

// File contains AI-generated response based on internal company sources
