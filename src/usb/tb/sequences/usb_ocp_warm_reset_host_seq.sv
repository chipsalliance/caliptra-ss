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

class usb_ocp_warm_reset_host_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_warm_reset_host_seq)
  usb_ocp_warm_reset_control control;
  bit retired;

  function new(string name = "usb_ocp_warm_reset_host_seq");
    super.new(name);
  endfunction

  virtual function bit ocp_check_reset_interruption(usb_ocp_event observed);
    return control.ocp_check_interrupted(observed);
  endfunction

  virtual function bit ocp_check_recovery_restart();
    return control.asserted;
  endfunction

  virtual function void ocp_configure_image_words(ref int words);
    words = control.image_words;
  endfunction

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    bytes_t identity;
    if (!data[10][OCP_CAP_IDENTIFICATION])
      `uvm_fatal("OCP_WARM_RESET", "Recovery identity must be advertised and discovered")
    ocp_do_check_read(OCP_CMD_DEVICE_ID,identity);
    if (identity.size() < OCP_SPEC_MIN_LEN_DEVICE_ID)
      `uvm_fatal("OCP_WARM_RESET", "Short recovery identity after enumeration")
  endtask

  virtual task ocp_do_check_pre_image();
    bytes_t data;
    if (control.final_round) return;
    control.armed = 1;
    // Keep non-data commands in the same ordinary, checked recovery flow.
    ocp_do_check_read(OCP_CMD_HW_STATUS,data);
    if (control.asserted) return;
    if (data.size() < OCP_SPEC_MIN_LEN_HW_STATUS)
      `uvm_fatal("OCP_WARM_RESET", "Short HW_STATUS during recovery")
  endtask

  task ocp_do_check_reconnect();
    bit finished;
    realtime started_at;
    realtime enabled_at;
    finished = 0;
    // The reconnect starts the host's automatic reset. A second queued reset
    // would interrupt its HS negotiation rather than complete that reconnect.
    fork begin
      fork
        begin
          wait (shared_status.link_usb_20_state === svt_usb_types::RESETTING);
          started_at = $realtime;
          wait (shared_status.link_usb_20_state === svt_usb_types::ENABLED);
          enabled_at = $realtime;
          finished = 1;
        end
        begin #(ocp_cfg.link_timeout); end
      join_any
      disable fork;
    end join
    if (!finished || started_at <= control.released_at ||
        enabled_at-started_at < usb_cfg.tdrst*1ps)
      `uvm_fatal("OCP_WARM_RESET", "Fresh automatic reconnect reset did not complete")
    `uvm_info("OCP_WARM_RECONNECT", $sformatf(
      "round=%0d RESETTING=%0t ENABLED=%0t",
      control.round,started_at,enabled_at),UVM_NONE)
  endtask

  task body();
    time deadline;
    if (control == null) `uvm_fatal("OCP_WARM_RESET", "Host has no reset campaign")
    resolve_host_context(1);
    if (control.round != 0) begin
      deadline = $time+ocp_cfg.actor_timeout;
      while (!(ocp_cfg.prepared[0] && ocp_cfg.prepared[1] && ocp_cfg.prepared[2])) begin
        if ($time >= deadline)
          `uvm_fatal("OCP_WARM_RESET", "Fresh firmware initialization did not complete")
        #1us;
      end
      for (int slot = 0; slot < 3; slot++)
        usb_cfg.remote_device_cfg[slot].device_address = ocp_cfg.parked_address[slot];
      host_agent.reconfigure(usb_cfg);
      ocp_do_check_reconnect();
    end
    super.body();
    if (control.asserted) completed = 0;
    retired = 1;
  endtask
endclass
