// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_fsm_general_caliptra_seq extends usb_ocp_base_caliptra_seq;
  `uvm_object_utils(usb_ocp_fsm_general_caliptra_seq)
  usb_ocp_fsm_transitions_checker fsm_checker;

  function new(string name = "usb_ocp_fsm_general_caliptra_seq");
    super.new(name);
  endfunction

  virtual task ocp_do_check_initial_payload_boundary();
    virtual usb_ocp_fsm_observation_if v;
    logic [31:0] control;
    time deadline;
    super.ocp_do_check_initial_payload_boundary();
    if (fsm_checker == null || !fsm_checker.require_general_preemption ||
        fsm_checker.general_model == null)
      `uvm_fatal("OCP_GENERAL_FIRMWARE", "Missing mandatory firmware GENERAL context")
    v = fsm_checker.fsm_vif;
    // This hook precedes every FIFO-data read. A blocked EXT FIFO read must
    // not prevent the later frontdoor GENERAL write from reaching CPUif.
    ocp_read_register("CALIPTRA_CTRL",control);
    if (control !== 32'b0 || fsm_checker.general_error_mask !== 32'h4)
      `uvm_fatal("OCP_GENERAL_FIRMWARE", "GENERAL requires inactive path-disable/claim-abort controls and the current bit2 mapping")
    fsm_checker.general_worker_ready = 1;
    deadline = $time + ocp_cfg.actor_timeout;
    while (!fsm_checker.general_model.armed) begin
      if ($time >= deadline || ocp_cfg.stop_requested === 1'b1)
        `uvm_fatal("OCP_GENERAL_FIRMWARE", "GENERAL host did not arm its mandatory request")
      @(negedge v.clk);
    end
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (!(v.rst_n === 1'b1 && v.arb_state === 3'd1 &&
             v.setup_owner_ocp === 1'b1 &&
             v.setup_generation === fsm_checker.general_publication_floor &&
             v.fifo_reservation_active === 1'b0 &&
             v.ctrl_out_drain === 1'b0 && v.claim_abort === 1'b0)) begin
      if ($time >= deadline || ocp_cfg.stop_requested === 1'b1)
        `uvm_fatal("OCP_GENERAL_FIRMWARE", "No owned MIRROR/retained-OCP-owner boundary before firmware deadline")
      @(negedge v.clk);
    end
    // Submission in MIRROR is not evidence of where this write commits.
    // The passive checker qualifies the actual request and registered edge.
    ocp_write_register("CALIPTRA_CTRL",fsm_checker.general_error_mask);
    fsm_checker.general_frontdoor_completed = 1;
    if (!fsm_checker.general_model.mirror_edge_seen)
      `uvm_fatal("OCP_GENERAL_TARGET", $sformatf(
        "Frontdoor write missed MIRROR->PROT_STALL; actual arb=%0d, target edges=%0d; no target credit",
        v.arb_state,fsm_checker.general_target_edges))
    `uvm_info("OCP_GENERAL_FIRMWARE", "Frontdoor GENERAL write completed after a qualified MIRROR->PROT_STALL edge; normal payload service resumes",UVM_NONE)
  endtask
endclass
