// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_fsm_transitions_seq extends usb_ocp_bringup_seq;
  `uvm_object_utils(usb_ocp_fsm_transitions_seq)
  usb_ocp_fsm_transitions_checker fsm_checker;

  function new(string name = "usb_ocp_fsm_transitions_seq");
    super.new(name);
  endfunction

  virtual function usb_ocp_base_host_seq ocp_prepare_host();
    usb_ocp_fsm_transitions_host_seq host;
    host = usb_ocp_fsm_transitions_host_seq::type_id::create("host");
    host.fsm_checker = fsm_checker;
    host.scoreboard = fsm_checker;
    host.error_model = fsm_checker.model.error_model;
    return host;
  endfunction

  virtual function usb_ocp_base_caliptra_seq ocp_prepare_caliptra();
    usb_ocp_fsm_general_caliptra_seq caliptra;
    if (!fsm_checker.require_general_preemption) return super.ocp_prepare_caliptra();
    caliptra = usb_ocp_fsm_general_caliptra_seq::type_id::create("caliptra");
    caliptra.fsm_checker = fsm_checker;
    return caliptra;
  endfunction

  task body();
    usb_ocp_scoreboard scoreboard;
    uvm_cmdline_processor cli;
    string args[$];
    int unsigned general_selectors = 0;
    if (!uvm_config_db#(usb_ocp_scoreboard)::get(p_sequencer,"","ocp_scoreboard",scoreboard) ||
        !$cast(fsm_checker,scoreboard))
      `uvm_fatal("OCP_FSM_GUARD", "Transition testcase requires its dedicated scoreboard extension")
    cli = uvm_cmdline_processor::get_inst();
    cli.get_args(args);
    foreach (args[i]) begin
      if (uvm_is_match("+usb_ocp_fsm_*",args[i])) begin
        if (args[i] == "+usb_ocp_fsm_general=mirror") begin
          general_selectors++;
        end else begin
          `uvm_fatal("OCP_FSM_GUARD", "Unknown private FSM testcase control")
        end
      end
    end
    if (general_selectors > 1)
      `uvm_fatal("OCP_FSM_GUARD", "Duplicate firmware GENERAL profile selection")
    fsm_checker.require_general_preemption = general_selectors == 1;
    if (ocp_cfg.full_speed || scoreboard.reset_model != null || scoreboard.l2_model != null ||
        scoreboard.model.stall_model != null || scoreboard.model.error_model != null ||
        scoreboard.model.parameter_model != null ||
        scoreboard.model.require_dev0_ep0_replacement ||
        scoreboard.model.require_dev1_ep0_overlap || scoreboard.model.require_mixed_epn ||
        $test$plusargs("usb_ocp_control_zlp_canary") ||
        $test$plusargs("usb_ocp_cms_discovery"))
      `uvm_fatal("OCP_FSM_GUARD", "FSM testcase owns isolated HS recovery, not reset/FS/overlap/other error modes")
    foreach (ocp_cfg.epn_profiles[i])
      if (ocp_cfg.epn_profiles[i] != null)
        `uvm_fatal("OCP_FSM_GUARD", "FSM testcase does not own independent EPN stimulus")
    scoreboard.model.error_model =
      usb_ocp_protocol_error_model::type_id::create("metadata_length_error_model");
    if (fsm_checker.require_general_preemption) begin
      fsm_checker.general_model =
        usb_ocp_fsm_general_error_model::type_id::create("firmware_general_model");
      fsm_checker.general_error_mask =
        ral_field_mask(p_sequencer.reg_model.combo.recovery.CALIPTRA_CTRL.OCP_PROTOCOL_ERROR_GENERAL);
    end
    super.body();
    fsm_checker.ocp_check_transition_complete();
  endtask
endclass
