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
//
// USB 2.0 7.1.7.5 step 8b on the DUT UTMI. After the DUT Chirp K the host sends
// fewer than the three Chirp K-J pairs the device needs. The DUT must keep its
// HS XcvrSelect while it looks for the host chirp, then revert to FS TWTFS
// (1.0-2.5 ms) after its own chirp while the host still drives reset SE0.
// check_reset() checks one reset; call it once per expected reset.
class usb_hs_chirp_fallback_checker extends uvm_object;
  `uvm_object_utils(usb_hs_chirp_fallback_checker)

  // UTMI 1.05 Table 1 LineState encoding.
  localparam logic [1:0] LINESTATE_SE0 = 2'b00;
  localparam logic [1:0] LINESTATE_J = 2'b01;
  localparam logic [1:0] LINESTATE_K = 2'b10;
  // UTMI OpMode 10 disables bit stuffing and NRZI encoding; only chirps use it.
  localparam logic [1:0] OPMODE_CHIRP = 2'b10;
  // USB 2.0 Table 7-14.
  localparam time TFILT = 2.5us;
  // The DUT qualifies a Chirp K or J about 195 PHY clocks after it starts:
  // LineState register, MAX_LINESTATE_DBC_CNT = 192 stable clocks, then ls_dbc
  // (usb_pie.m.vhdl:178, 4158-4168), about 3.25 us. Require 3.4 us (12-clock
  // margin) so every counted chirp was qualified; host chirps are far longer.
  localparam time DUT_QUALIFY = 3.4us;
  localparam time CHIRP_MIN = (DUT_QUALIFY > TFILT) ? DUT_QUALIFY : TFILT;
  localparam time TWTFS_MIN = 1.0ms;
  localparam time TWTFS_MAX = 2.5ms;
  // The simulation DUT timer T_TWTFS_SIM (G_SIM_CHIRP_TIMERS=1) is exactly 1.0 ms
  // and starts on HSK_2 entry, about 1.5 PHY clocks before the registered UTMI
  // TXValid falls. Allow a few clocks below the minimum; the production
  // T_TWTFS_SPEC is 2.4 ms.
  localparam time TWTFS_MIN_TOLERANCE = 100ns;

  virtual svt_usb_if mac_if;
  // Expected qualified host Chirp K and Chirp J counts per reset.
  int unsigned expected_k;
  int unsigned expected_j;
  // Set when the DUT Chirp K of the reset being checked has ended.
  bit dut_chirp_done;

  function new(string name = "usb_hs_chirp_fallback_checker");
    super.new(name);
  endfunction

  // Count one completed host K or J. Chirps must alternate K, J, K, ... starting
  // with K (USB 2.0 7.1.7.5 step 8), and each must outlast DUT qualification.
  local function void count_state(string label, logic [1:0] state, time duration, ref int unsigned k_count, ref int unsigned j_count);
    // An unknown LineState must not fall through to the J branch.
    if ($isunknown(state)) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: LineState %b held %0t during the chirp handshake", label, state, duration))
    end
    if (!(state inside {LINESTATE_K, LINESTATE_J})) begin
      return;
    end
    if (duration < CHIRP_MIN) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: host Chirp %s lasted %0t, shorter than %0t (TFILT and DUT qualification)", label,
        state == LINESTATE_K ? "K" : "J", duration, CHIRP_MIN))
    end
    if ((state == LINESTATE_K) != (k_count == j_count)) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: host Chirp %s out of order after K=%0d J=%0d; expected K-J pairs starting with K",
        label, state == LINESTATE_K ? "K" : "J", k_count, j_count))
    end
    if (state == LINESTATE_K) begin
      k_count++;
    end else begin
      j_count++;
    end
  endfunction

  task check_reset(string label);
    time chirp_end;
    time state_start;
    time fallback;
    int unsigned k_count;
    int unsigned j_count;
    logic [1:0] state;
    bit fell_back;

    dut_chirp_done = 1'b0;
    // The DUT Chirp K is the only UTMI transmit with chirp OpMode and HS XcvrSelect.
    wait (mac_if.utmi_dut_mac_if.TXValid === 1'b1 && mac_if.utmi_dut_mac_if.OpMode === OPMODE_CHIRP &&
          mac_if.utmi_dut_mac_if.XcvrSelect[0] === 1'b0);
    wait (mac_if.utmi_dut_mac_if.TXValid === 1'b0);
    chirp_end = $time;
    dut_chirp_done = 1'b1;
    `uvm_info("USB_CHIRP", $sformatf("%s: DUT Chirp K ended; expecting host Chirp K=%0d J=%0d", label, expected_k, expected_j), UVM_LOW)
    // Skip the tail of the DUT's own K before counting host chirps.
    wait (mac_if.utmi_dut_mac_if.LineState !== LINESTATE_K);
    state = mac_if.utmi_dut_mac_if.LineState;
    state_start = $time;
    fell_back = 1'b0;
    // Scope disable fork to this checker; callers may have other children.
    fork
      begin
        fork
          begin
            while (mac_if.utmi_dut_mac_if.XcvrSelect[0] !== 1'b1) begin
              @(mac_if.utmi_dut_mac_if.LineState or mac_if.utmi_dut_mac_if.XcvrSelect);
              if (mac_if.utmi_dut_mac_if.LineState !== state) begin
                count_state(label, state, $time - state_start, k_count, j_count);
                state = mac_if.utmi_dut_mac_if.LineState;
                state_start = $time;
              end
            end
            fallback = $time;
            fell_back = 1'b1;
          end
          begin
            #(TWTFS_MAX + TFILT);
          end
        join_any
        disable fork;
      end
    join
    if (!fell_back) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: DUT kept HS XcvrSelect %0t after its chirp; expected FS reversion within TWTFS (K=%0d J=%0d)",
        label, $time - chirp_end, k_count, j_count))
    end
    if (fallback - chirp_end < TWTFS_MIN - TWTFS_MIN_TOLERANCE || fallback - chirp_end > TWTFS_MAX) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: DUT reverted to FS %0t after its chirp, outside TWTFS %0t-%0t (minimum tolerance %0t)",
        label, fallback - chirp_end, TWTFS_MIN, TWTFS_MAX, TWTFS_MIN_TOLERANCE))
    end
    if (mac_if.utmi_dut_mac_if.LineState !== LINESTATE_SE0) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: DUT reverted to FS after reset ended (LineState=%b); expected SE0", label,
        mac_if.utmi_dut_mac_if.LineState))
    end
    if (k_count != expected_k || j_count != expected_j) begin
      `uvm_fatal("USB_CHIRP", $sformatf("%s: host chirp mismatch: K=%0d J=%0d, expected K=%0d J=%0d", label,
        k_count, j_count, expected_k, expected_j))
    end
    `uvm_info("USB_CHIRP", $sformatf("%s: host Chirp K=%0d J=%0d; DUT reverted to FS %0t after its chirp, during reset SE0",
      label, k_count, j_count, fallback - chirp_end), UVM_LOW)
  endtask
endclass
