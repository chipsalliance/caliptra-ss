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

class usb_ocp_warm_reset_catcher extends uvm_report_catcher;
  `uvm_object_utils(usb_ocp_warm_reset_catcher)
  usb_ocp_warm_reset_control control;
  uvm_report_object reporter;

  function new(string name = "usb_ocp_warm_reset_catcher");
    super.new(name);
  endfunction

  virtual function action_e catch();
    if (get_client() != reporter || get_severity() != UVM_ERROR ||
        get_id() != "register_fail:PROTOCOL TRANSACTOR:IN-LINE:rx_packet_routed_check" ||
        get_message() != {"Description: Detect Unexpected Packet - Can't tell where ",
                          "this packet should go, No device with matching address found!"} ||
        control == null || !control.asserted || !control.reset_witnessed ||
        control.released || control.reset_vif.reset_n !== 0 ||
        !control.direct_abort_issued || control.active_transfer == null ||
        control.active_transfer.get_inst_id() != control.cancelled_instance ||
        control.active_transfer.status !== svt_sequence_item::ABORTED ||
        $realtime < control.asserted_at || control.route_reports.size() != 0)
      return THROW;
    control.route_reports.push_back($realtime);
    // Classification is provisional until the scoreboard independently matches
    // this report to one valid packet in the cancelled EP0 transaction.
    set_message($sformatf(
      "Reset-owned native routing report awaiting packet evidence: round=%0d instance=%0d; %s",
      control.round,control.cancelled_instance,get_message()));
    set_id("OCP_WARM_RESET_TAIL_REPORT");
    set_severity(UVM_INFO);
    set_action(UVM_DISPLAY);
    return THROW;
  endfunction
endclass
