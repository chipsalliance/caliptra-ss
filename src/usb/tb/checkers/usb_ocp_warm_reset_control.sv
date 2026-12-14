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

class usb_ocp_warm_reset_control extends uvm_object;
  `uvm_object_utils(usb_ocp_warm_reset_control)
  typedef enum int {MIRROR, META_WAIT, PUBLICATION, CLAIM, DRAIN,
                    PAYLOAD, ACTIVATION, NON_DATA} target_t;
  randc target_t target;
  rand int unsigned phase_ps;
  rand int unsigned delay_cycles;
  rand int unsigned image_words;
  rand int unsigned hold_cycles;
  int unsigned phase_limit_ps = 2000;
  constraint legal_schedule {
    target inside {[MIRROR:NON_DATA]};
    phase_ps inside {[1:phase_limit_ps]};
    delay_cycles inside {[0:12]};
    // Firmware can consume ACTIVATION before a delayed injection.
    if (target inside {MIRROR,META_WAIT,PUBLICATION,CLAIM,DRAIN,ACTIVATION})
      delay_cycles == 0;
    image_words inside {[65:128]};
    hold_cycles inside {[16:64]};
  }
  virtual usb_bus_reset_if reset_vif;
  bit armed;
  bit asserted;
  bit released;
  bit direct_abort_issued;
  bit reset_witnessed;
  bit final_round;
  int unsigned round;
  int unsigned cancelled_instance;
  longint unsigned reset_order;
  longint unsigned active_start_order;
  realtime asserted_at;
  realtime released_at;
  svt_usb_transfer active_transfer;
  realtime route_reports[$];
  usb_ocp_event route_tails[$];
  int unsigned checked_route_reports;
  // Correlate monitor/report observations, not the USB response timer.
  localparam time ROUTE_OBSERVATION_WINDOW = 20ns;

  function new(string name = "usb_ocp_warm_reset_control");
    super.new(name);
  endfunction

  function void ocp_check_reset_reports();
    bit matched;
    foreach (route_reports[i]) begin
      matched = 0;
      foreach (route_tails[j])
        if (route_reports[i] >= route_tails[j].observed_at &&
            route_reports[i]-route_tails[j].observed_at <= ROUTE_OBSERVATION_WINDOW) begin
          matched = 1;
          break;
        end
      if (!matched)
        `uvm_fatal("OCP_WARM_RESET_REPORT", "Native routing report has no independently validated reset-tail packet")
      checked_route_reports++;
    end
    route_reports.delete();
    route_tails.delete();
  endfunction

  function bit ocp_check_interrupted(usb_ocp_event item);
    logic [`SVT_USB_RESULTS_STATUS_SIZE-1:0] allowed;
    if (item == null || !asserted || !direct_abort_issued || cancelled_instance == 0 ||
        item.vendor_instance != cancelled_instance ||
        item.kind != usb_ocp_event::USB_TRANSFER || !item.native_aborted)
      return 0;
    allowed = 0;
    // Direct transfer aborts set ABORTED, not the CMD-service result bit.
    if (!item.setup[0][7]) allowed[5] = 1;
    if ((!released && reset_vif.reset_n !== 0) ||
        (released && item.observed_at > released_at) ||
        item.observed_at < asserted_at || item.transfer_ok ||
        (item.results & ~allowed) !== 0)
      `uvm_fatal("OCP_WARM_RESET", $sformatf(
        "Reset-owned direct abort has unrelated results=%0h instance=%0d reset_n=%0b",
        item.results,item.vendor_instance,reset_vif.reset_n))
    return 1;
  endfunction
endclass
