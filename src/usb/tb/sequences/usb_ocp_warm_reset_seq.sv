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

class usb_ocp_warm_reset_seq extends usb_ocp_base_seq;
  `uvm_object_utils(usb_ocp_warm_reset_seq)
  usb_ocp_warm_reset_control control;
  usb_ocp_warm_reset_observer observer;
  usb_ocp_warm_reset_scoreboard scoreboard;
  virtual usb_ocp_fsm_observation_if fsm;
  localparam time ROUND_TIMEOUT = 5ms;
  int unsigned rounds = 16;
  int unsigned injections;
  int unsigned target_hits[8];
  int unsigned origin_hits[6];
  covergroup reset_cov with function sample(int target, int arb, int decoder,
                                            int phase_ps, int hold_cycles);
    target_cp: coverpoint target { bins targets[] = {[0:7]}; }
    arb_cp: coverpoint arb { bins states[] = {[0:5]}; }
    decoder_cp: coverpoint decoder { bins states[] = {[0:5]}; }
    phase_cp: coverpoint phase_ps { bins early = {[1:1000]}; bins late = {[1001:2000]}; }
    hold_cp: coverpoint hold_cycles { bins short = {[16:32]}; bins long = {[33:64]}; }
    target_origin: cross target_cp, arb_cp;
  endgroup

  function new(string name = "usb_ocp_warm_reset_seq");
    super.new(name);
    reset_cov = new;
  endfunction

  function bit ocp_check_target();
    case (control.target)
      usb_ocp_warm_reset_control::MIRROR: return fsm.arb_state === 1;
      usb_ocp_warm_reset_control::META_WAIT: return fsm.arb_state === 2;
      usb_ocp_warm_reset_control::PUBLICATION: return fsm.setup_vld === 1;
      usb_ocp_warm_reset_control::CLAIM:
        return fsm.arb_state === 3 && fsm.setup_owner_ocp === 1;
      usb_ocp_warm_reset_control::DRAIN: return fsm.ctrl_out_drain === 1;
      usb_ocp_warm_reset_control::PAYLOAD: return ocp_cfg.recovery_vif.payload_available === 1;
      usb_ocp_warm_reset_control::ACTIVATION: return ocp_cfg.recovery_vif.image_activated === 1;
      usb_ocp_warm_reset_control::NON_DATA:
        return fsm.arb_state === 3 && control.active_transfer != null &&
          control.active_transfer.setup_data_w_value[7:0] == OCP_CMD_HW_STATUS;
      default: `uvm_fatal("OCP_WARM_RESET", "Unknown constrained reset target")
    endcase
    return 0;
  endfunction

  task ocp_do_check_reset(usb_ocp_base_mcu_seq mcu,
      usb_ocp_base_caliptra_seq caliptra, usb_ocp_base_soc_seq soc);
    int unsigned previous_edges;
    bit matched;
    bit sampled_target;
    time deadline;
    deadline = $time+ROUND_TIMEOUT;
    do begin
      // Publication can disappear at the accepting rising edge. Observe its
      // live cycle before that edge, not its already-consumed post-NBA value.
      @(negedge fsm.clk);
      if ($time >= deadline)
        `uvm_fatal("OCP_WARM_RESET", $sformatf(
          "Round %0d did not reach randomized reset target %s",
          control.round,control.target.name()))
    end while (!control.armed || !ocp_check_target());
    repeat (control.delay_cycles) @(negedge fsm.clk);
    #(control.phase_ps * 1ps);
    sampled_target = ocp_check_target();
    if (!sampled_target)
      `uvm_fatal("OCP_WARM_RESET", $sformatf(
        "Round %0d left target %s before the randomized reset phase",
        control.round,control.target.name()))
    previous_edges = fsm.reset_edges;
    control.reset_order = observer.next_order;
    control.asserted_at = $realtime;
    control.asserted = 1;
    control.reset_vif.reset_n = 0;
    // AXI firmware can be interrupted only by the actual subsystem reset.
    // Never cancel the host's parent tree: it owns persistent VIP workers.
    observer.ocp_cancel_reset_axi();
    mcu.kill();
    caliptra.kill();
    soc.kill();
    p_sequencer.reg_model.reset("HARD");
    if (control.active_transfer != null && !control.active_transfer.end_event.is_on()) begin
      control.cancelled_instance = control.active_transfer.get_inst_id();
      control.direct_abort_issued = 1;
      control.active_transfer.abort(1);
    end
    #1ps;
    matched = fsm.reset_edges == previous_edges+1 &&
              fsm.last_reset_at == control.asserted_at;
    if ($test$plusargs("usb_ocp_warm_reset_negative")) matched = 0;
    if (!matched || fsm.reset_arb_state > 5 || fsm.reset_decoder_state > 5)
      `uvm_fatal("OCP_WARM_RESET", "No independently sampled global reset origin")
    control.reset_witnessed = 1;
    target_hits[control.target]++;
    origin_hits[fsm.reset_arb_state]++;
    reset_cov.sample(control.target,fsm.reset_arb_state,fsm.reset_decoder_state,
                     control.phase_ps,control.hold_cycles);
    `uvm_info("OCP_WARM_RESET_EDGE",$sformatf(
      "round=%0d target=%s matched=%0b arb=%0d decoder=%0d phase_ps=%0d hold_cycles=%0d native=%0d at=%0t",
      control.round,control.target.name(),sampled_target,fsm.reset_arb_state,
      fsm.reset_decoder_state,control.phase_ps,control.hold_cycles,
      control.cancelled_instance,control.asserted_at),UVM_NONE)
    repeat (control.hold_cycles) @(negedge control.reset_vif.clk);
    if (fsm.arb_state !== 0 || fsm.decoder_state !== 0 ||
        ocp_cfg.recovery_vif.payload_available !== 0 ||
        ocp_cfg.recovery_vif.image_activated !== 0)
      `uvm_fatal("OCP_WARM_RESET", "Global reset failed to clear recovery state/levels")
    control.released_at = $realtime;
    control.reset_vif.reset_n = 1;
    control.released = 1;
    injections++;
  endtask

  task body();
    usb_ocp_observer base_observer;
    usb_ocp_scoreboard base_scoreboard;
    usb_ocp_warm_reset_host_seq host;
    usb_ocp_base_mcu_seq mcu;
    usb_ocp_base_caliptra_seq caliptra;
    usb_ocp_base_soc_seq soc;
    time deadline;
    realtime clock_edge;
    int unsigned clock_period_ps;
    bit round_finished;
    if (!uvm_config_db#(usb_ocp_warm_reset_control)::get(p_sequencer,"",
        "warm_reset_control",control) ||
        !uvm_config_db#(virtual usb_ocp_fsm_observation_if)::get(p_sequencer,"",
        "ocp_fsm_vif",fsm) ||
        !uvm_config_db#(usb_ocp_observer)::get(p_sequencer,"","ocp_observer",base_observer) ||
        !uvm_config_db#(usb_ocp_scoreboard)::get(p_sequencer,"","ocp_scoreboard",base_scoreboard) ||
        !$cast(observer,base_observer) || !$cast(scoreboard,base_scoreboard))
      `uvm_fatal("OCP_WARM_RESET", "Missing selected reset/checker infrastructure")
    void'($value$plusargs("usb_ocp_warm_reset_rounds=%d",rounds));
    if (rounds < 1 || rounds > 50)
      `uvm_fatal("OCP_WARM_RESET", "Reset campaign requires 1..50 rounds")
    // Detection occurs at the falling edge. Keep transient-state reset phase
    // before the next rising edge, including the fastest supported clock.
    @(posedge control.reset_vif.clk);
    clock_edge = $realtime;
    @(posedge control.reset_vif.clk);
    clock_period_ps = int'(($realtime-clock_edge)/1ps);
    if (clock_period_ps < 4)
      `uvm_fatal("OCP_WARM_RESET", "Bus clock has no legal subcycle reset phase")
    if (clock_period_ps/2 <= control.phase_limit_ps)
      control.phase_limit_ps = clock_period_ps/2-1;
    scoreboard.reg_model = p_sequencer.reg_model;
    for (int round = 0; round <= rounds; round++) begin
      if (!control.randomize()) `uvm_fatal("OCP_WARM_RESET", "Reset schedule randomization failed")
      control.round = round;
      control.final_round = round == rounds;
      control.armed = 0;
      control.asserted = 0;
      control.released = 0;
      control.direct_abort_issued = 0;
      control.reset_witnessed = 0;
      control.active_transfer = null;
      control.cancelled_instance = 0;
      control.active_start_order = 0;
      `uvm_info("OCP_WARM_RESET_SCHEDULE",$sformatf(
        "round=%0d final=%0b target=%s delay_cycles=%0d phase_ps=%0d image_words=%0d hold_cycles=%0d",
        round,control.final_round,control.target.name(),control.delay_cycles,
        control.phase_ps,control.image_words,control.hold_cycles),UVM_NONE)
      round_finished = 0;
      ocp_cfg.prepared = '{default:0};
      ocp_cfg.actor_finished = '{default:0};
      ocp_cfg.stop_requested = 0;
      host = usb_ocp_warm_reset_host_seq::type_id::create($sformatf("host%0d",round));
      host.control = control;
      host.ocp_cfg = ocp_cfg;
      host.observer = observer;
      mcu = usb_ocp_base_mcu_seq::type_id::create($sformatf("mcu%0d",round));
      caliptra = usb_ocp_base_caliptra_seq::type_id::create($sformatf("caliptra%0d",round));
      soc = usb_ocp_base_soc_seq::type_id::create($sformatf("soc%0d",round));
      deadline = $time+ROUND_TIMEOUT;
      fork
        begin
          fork : round_watchdog
            begin
              #(ROUND_TIMEOUT);
              `uvm_fatal("OCP_WARM_RESET", $sformatf(
                "Round %0d target %s exceeded recovery/reset/retirement deadline",
                control.round,control.target.name()))
            end
            begin wait (round_finished); end
          join_any
          disable round_watchdog;
        end
        begin
          fork
            host.start(p_sequencer.host_sequencer);
            mcu.start(p_sequencer);
            caliptra.start(p_sequencer);
            soc.start(p_sequencer);
            begin
              if (!control.final_round) begin
                ocp_do_check_reset(mcu,caliptra,soc);
                while (!host.retired || !observer.ocp_check_drained() || scoreboard.busy) begin
                  if ($time >= deadline)
                    `uvm_fatal("OCP_WARM_RESET", "Reset-cancelled native work did not retire")
                  #1us;
                end
                if (host.completed)
                  `uvm_fatal("OCP_WARM_RESET", "Interrupted host reported normal completion")
                scoreboard.ocp_archive_reset_epoch();
                observer.ocp_close_reset_axi();
              end else begin
                while (!(host.completed && caliptra.completed)) begin
                  if ($time >= deadline)
                    `uvm_fatal("OCP_WARM_RESET", "Final fresh recovery did not complete")
                  #1us;
                end
                while (!scoreboard.ocp_check_drained()) begin
                  if ($time >= deadline)
                    `uvm_fatal("OCP_WARM_RESET", "Final recovery ledger did not drain")
                  #1us;
                end
                scoreboard.ocp_check_complete();
                ocp_cfg.stop_requested = 1;
              end
            end
          join
          round_finished = 1;
        end
      join
      if (control.final_round &&
          (!mcu.completed || !soc.completed || !host.completed || !caliptra.completed))
        `uvm_fatal("OCP_WARM_RESET", "Fresh final recovery actors did not complete")
    end
    if (injections != rounds || scoreboard.reset_epochs != rounds)
      `uvm_fatal("OCP_WARM_RESET", "Missing actual reset/retired epoch")
    if (rounds >= 8)
      for (int i = 0; i < 8; i++)
        if (target_hits[i] == 0)
          `uvm_fatal("OCP_WARM_RESET", $sformatf("No realized reset target %0d",i))
    scoreboard.ocp_check_complete();
    `uvm_info("OCP_WARM_RESET_COMPLETE",$sformatf(
      "injections=%0d target_hits=%p origin_hits=%p final_compared_bytes=%0d checked_reset_tail_reports=%0d",
      injections,target_hits,origin_hits,scoreboard.model.compared_bytes,
      control.checked_route_reports),UVM_NONE)
    completed = 1;
  endtask
endclass
