// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_fsm_transitions_checker extends usb_ocp_scoreboard;
  `uvm_component_utils(usb_ocp_fsm_transitions_checker)
  virtual usb_ocp_fsm_observation_if fsm_vif;
  bit require_general_preemption;
  usb_ocp_fsm_general_error_model general_model;
  logic [31:0] general_error_mask;
  logic [11:0] general_publication_floor;
  longint unsigned general_reset_floor;
  longint unsigned general_target_edges;
  longint unsigned general_frontdoor_writes;
  bit general_worker_ready;
  bit general_frontdoor_completed;
  bit general_recovery_checked;
  bit recovery_complete;

  function new(string name = "usb_ocp_fsm_transitions_checker",
      uvm_component parent = null);
    super.new(name,parent);
  endfunction

  task ocp_monitor_early_evidence();
    forever begin
      @(fsm_vif.sample_cb);
      if (fsm_vif.sample_cb.rst_n !== 1'b1 || fsm_vif.rst_n !== 1'b1) continue;
      if (require_general_preemption && general_model != null &&
          general_model.armed && !general_model.finished &&
          fsm_vif.sample_cb.fw_error_req === 1'b1) begin
        if (fsm_vif.sample_cb.arb_before !== 3'd1 ||
            fsm_vif.sample_cb.arb_state !== 3'd5 ||
            fsm_vif.sample_cb.setup_owner_ocp !== 1'b1 ||
            fsm_vif.sample_cb.setup_generation !== general_publication_floor ||
            fsm_vif.sample_cb.fifo_reservation_active !== 1'b0 ||
            fsm_vif.sample_cb.claim_abort !== 1'b0 ||
            fsm_vif.reset_edges != general_reset_floor ||
            general_target_edges != 0)
          `uvm_fatal("OCP_GENERAL_TARGET", $sformatf(
            "Firmware request observed at arb %0d->%0d owner=%0b generation=%0d reservation=%0b; no MIRROR target credit",
            fsm_vif.sample_cb.arb_before,fsm_vif.sample_cb.arb_state,
            fsm_vif.sample_cb.setup_owner_ocp,fsm_vif.sample_cb.setup_generation,
            fsm_vif.sample_cb.fifo_reservation_active))
        general_target_edges++;
        general_model.mirror_edge_seen = 1;
        general_model.mirror_sample = fsm_vif.samples;
        `uvm_info("OCP_GENERAL_EDGE", $sformatf(
          "Observed fw_error_req and registered MIRROR->PROT_STALL at=%0t sample=%0d prior_pub_generation=%0d; wire/errorff/read-clear/recovery still required",
          $time,general_model.mirror_sample,general_publication_floor),UVM_NONE)
      end
    end
  endtask

  task run_phase(uvm_phase phase);
    fork
      super.run_phase(phase);
      ocp_monitor_early_evidence();
    join
  endtask

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(virtual usb_ocp_fsm_observation_if)::get(
          this,"","ocp_fsm_vif",fsm_vif))
      `uvm_fatal("OCP_FSM_WIRING", "Missing mandatory continuous FSM observation interface")
  endfunction

  virtual function void ocp_check_event_after(usb_ocp_event item);
    super.ocp_check_event_after(item);
    if (require_general_preemption && general_model != null &&
        general_model.armed && !general_model.finished &&
        item.kind == usb_ocp_event::AXI_COMPLETED && item.manager == 0 &&
        item.write_access === 1'b1 && model.recovery_register.exists(item.axi_address) &&
        model.recovery_register[item.axi_address] == "CALIPTRA_CTRL") begin
      if (item.response_ok !== 1'b1 || item.bytes.size() != 4 || item.strobes.size() != 4 ||
          model.ocp_get_le32(item.bytes,0) !== general_error_mask ||
          general_frontdoor_writes != 0)
        `uvm_fatal("OCP_GENERAL_AXI", "GENERAL write lacks one completed successful exact-bit frontdoor actual")
      foreach (item.strobes[i])
        if (item.strobes[i] !== 1'b1)
          `uvm_fatal("OCP_GENERAL_AXI", "GENERAL frontdoor write requires known enabled byte strobes")
      general_frontdoor_writes++;
      general_model.frontdoor_seen = 1;
      general_model.frontdoor_order = item.order;
      `uvm_info("OCP_GENERAL_AXI", $sformatf(
        "Observed successful CALIPTRA_CTRL GENERAL write order=%0d data=%08h",
        item.order,general_error_mask),UVM_NONE)
    end
  endfunction

  function void ocp_check_transition_complete();
    if (fsm_vif.samples == 0 || fsm_vif.arb_edges[1][0] == 0 ||
        fsm_vif.arb_edges[1][2] == 0 || fsm_vif.arb_edges[2][3] == 0 ||
        fsm_vif.arb_edges[2][5] == 0 || fsm_vif.out_drains == 0 ||
        fsm_vif.setup_publications == 0 || !recovery_complete)
      `uvm_fatal("OCP_FSM_COVERAGE", "Missing real standard/OCP/length-STALL/drain/full-recovery obligations")
    if (require_general_preemption) begin
      general_model.ocp_check_general_complete();
      if (general_target_edges != 1 || general_frontdoor_writes != 1 ||
          !general_frontdoor_completed || !general_recovery_checked ||
          fsm_vif.reset_edges != general_reset_floor)
        `uvm_fatal("OCP_GENERAL_INCOMPLETE", "GENERAL lacks exact target/frontdoor/read-clear/clean recovery without reset")
      `uvm_info("OCP_GENERAL_COMPLETE", "One real firmware MIRROR->PROT_STALL, wire/native STALL, errorff/read-clear and full subsequent image recovery proved",UVM_NONE)
    end
    `uvm_info("OCP_FSM_EVIDENCE",$sformatf(
      "MIRROR->IDLE=%0d MIRROR->META_WAIT=%0d META_WAIT->DATA=%0d META_WAIT->STALL=%0d drains=%0d resets=%0d recovery=%0b",
      fsm_vif.arb_edges[1][0],fsm_vif.arb_edges[1][2],
      fsm_vif.arb_edges[2][3],fsm_vif.arb_edges[2][5],
      fsm_vif.out_drains,fsm_vif.reset_edges,recovery_complete),UVM_LOW)
  endfunction
endclass
