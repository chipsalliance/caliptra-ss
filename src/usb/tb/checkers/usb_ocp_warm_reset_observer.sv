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

class usb_ocp_warm_reset_observer extends usb_ocp_observer;
  `uvm_component_utils(usb_ocp_warm_reset_observer)
  usb_ocp_warm_reset_control control;
  usb_ocp_event cancelled_axi[longint unsigned];
  axi_keys_t cancelled_order[axi_route_t];
  longint unsigned axi_cancels[4];
  int unsigned late_cancel_completions;

  function new(string name = "usb_ocp_warm_reset_observer", uvm_component parent = null);
    super.new(name,parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(usb_ocp_warm_reset_control)::get(this,"","warm_reset_control",control))
      `uvm_fatal("OCP_WARM_RESET", "Reset observer has no owning campaign")
  endfunction

  virtual function void ocp_capture_transfer_start(svt_usb_transfer xfer);
    super.ocp_capture_transfer_start(xfer);
    if (control.armed && !control.asserted) begin
      if (control.active_transfer != null &&
          !control.active_transfer.end_event.is_on())
        `uvm_fatal("OCP_WARM_RESET", "Concurrent native controls in reset campaign")
      control.active_transfer = xfer;
      control.active_start_order = started_at[xfer.get_inst_id()];
    end
  endfunction

  virtual function void ocp_capture_axi_accept(aaxi_master_tr tr, int unsigned manager);
    if (control.asserted)
      `uvm_fatal("OCP_WARM_RESET", "AXI actor issued a new request after warm reset")
    super.ocp_capture_axi_accept(tr,manager);
  endfunction

  virtual function bit ocp_check_cancelled_axi(aaxi_master_tr tr, int unsigned manager);
    longint unsigned key;
    axi_route_t route;
    if (tr == null || manager >= 4)
      `uvm_fatal("OCP_WARM_RESET", "Invalid reset-cancelled AXI callback")
    route = '{manager:manager,id:tr.id,write_access:(tr.kind == AAXI_WRITE)};
    if (control.asserted && cancelled_order.exists(route) &&
        cancelled_order[route].size() != 0) begin
      key = cancelled_order[route][0];
      if (!cancelled_axi.exists(key))
        `uvm_fatal("OCP_WARM_RESET", "Missing cancelled address obligation")
      if (tr.id !== cancelled_axi[key].axi_id ||
          tr.addr !== cancelled_axi[key].axi_address ||
          int'(tr.len)+1 != cancelled_axi[key].axi_beats ||
          (1 << tr.size) != cancelled_axi[key].axi_beat_bytes ||
          tr.burst !== cancelled_axi[key].axi_burst ||
          (tr.kind == AAXI_WRITE) != cancelled_axi[key].write_access)
        `uvm_fatal("OCP_WARM_RESET", "Late completion differs from cancelled AXI identity")
      key = cancelled_order[route].pop_front();
      if (cancelled_order[route].size() == 0) cancelled_order.delete(route);
      cancelled_axi.delete(key);
      late_cancel_completions++;
      return 1;
    end
    return 0;
  endfunction

  function void ocp_cancel_reset_axi();
    if (!control.asserted || control.reset_vif.reset_n !== 0)
      `uvm_fatal("OCP_WARM_RESET", "AXI cancellation requires actual asserted global reset")
    foreach (accepted_axi[key]) begin
      cancelled_axi[key] = accepted_axi[key];
      axi_cancels[accepted_axi[key].manager]++;
      outstanding_axi[accepted_axi[key].manager]--;
    end
    cancelled_order = axi_order;
    accepted_axi.delete();
    axi_order.delete();
  endfunction

  function void ocp_close_reset_axi();
    if (!control.asserted || !control.released || !ocp_check_drained())
      `uvm_fatal("OCP_WARM_RESET", "Closing AXI cancellation before reset retirement")
    // The actual reset cancelled these obligations without retirement credit.
    // Any callback after the new epoch must match a fresh accepted address.
    cancelled_axi.delete();
    cancelled_order.delete();
  endfunction

  virtual function bit ocp_check_drained();
    if (pending.size() != 0 || completions.size() != 0 || started_at.num() != 0 ||
        accepted_axi.num() != 0 || axi_order.num() != 0 ||
        transfer_starts != transfer_count) return 0;
    foreach (outstanding_axi[i])
      if (outstanding_axi[i] != 0 ||
          axi_accepts[i] != axi_retires[i]+axi_cancels[i]) return 0;
    return 1;
  endfunction
endclass
