// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

class usb_ocp_fsm_transitions_host_seq extends usb_ocp_protocol_error_host_seq;
  `uvm_object_utils(usb_ocp_fsm_transitions_host_seq)
  usb_ocp_fsm_transitions_checker fsm_checker;

  function new(string name = "usb_ocp_fsm_transitions_host_seq");
    super.new(name);
  endfunction

  task ocp_do_check_general_preemption(bytes_t baseline);
    usb_ocp_protocol_error_model length_model;
    usb_ocp_fsm_general_error_model general;
    bytes_t response;
    bytes_t empty;
    time deadline;
    general = fsm_checker.general_model;
    length_model = error_model;
    if (general == null || length_model == null || length_model.armed ||
        scoreboard.model.error_model != length_model)
      `uvm_fatal("OCP_GENERAL_HOST", "GENERAL requires its own model before the image-length experiment")
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (!fsm_checker.general_worker_ready) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_GENERAL_HOST", "Firmware did not reach its pre-FIFO-read boundary")
      #1ns;
    end
    // The preceding standard request cleared the retained OCP owner. Restore
    // it with real OCP reads and require an empty protocol-error latch first.
    ocp_do_check_read(OCP_CMD_PROT_CAP,response);
    scoreboard.ocp_check_bytes(response,baseline,"capabilities before firmware GENERAL");
    ocp_do_check_read(OCP_CMD_DEVICE_STATUS,response);
    if (response.size() != OCP_SPEC_MIN_LEN_DEVICE_STATUS ||
        response[1] !== OCP_PROTOCOL_ERROR_NONE)
      `uvm_fatal("OCP_GENERAL_HOST", "GENERAL cannot replace a pre-existing protocol error")
    ocp_poll_observation();
    if (fsm_checker.fsm_vif.arb_state !== 3'd0 ||
        fsm_checker.fsm_vif.setup_owner_ocp !== 1'b1 ||
        $isunknown(fsm_checker.fsm_vif.setup_generation))
      `uvm_fatal("OCP_GENERAL_HOST", "GENERAL lacks a retired real OCP claim")
    fsm_checker.general_publication_floor = fsm_checker.fsm_vif.setup_generation;
    fsm_checker.general_reset_floor = fsm_checker.fsm_vif.reset_edges;
    scoreboard.model.error_model = general;
    error_model = general;
    general.ocp_configure_general_request(usb_cfg.remote_device_cfg[1].device_address,
      interface_number,max_read,scoreboard.model.control[1].epoch,
      scoreboard.model.control[1].generation+1,observer.next_order);
    ocp_do_check_control(1,8'ha1,OCP_BREQUEST_XFER,OCP_CMD_PROT_CAP,
      {8'b0,interface_number},16'(max_read),empty,response,0,1);
    ocp_poll_observation();
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (!general.frontdoor_seen || !fsm_checker.general_frontdoor_completed) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_GENERAL_HOST", "GENERAL STALL lacks completed passive/firmware frontdoor evidence")
      #1ns;
    end
    if (fsm_checker.general_target_edges != 1)
      `uvm_fatal("OCP_GENERAL_TARGET", "Wire STALL does not substitute for the required MIRROR->PROT_STALL edge")
    ocp_do_check_error_status();
    general.ocp_check_general_complete();
    // Archive the checked GENERAL operation; the later IMAGE_LENGTH owner is
    // still its untouched, unarmed base model. Never reset acceptance credit.
    scoreboard.model.error_model = length_model;
    error_model = length_model;
    ocp_do_check_read(OCP_CMD_PROT_CAP,response);
    scoreboard.ocp_check_bytes(response,baseline,"full capabilities after firmware GENERAL");
    ocp_do_check_read(OCP_CMD_DEVICE_STATUS,response);
    if (response.size() != OCP_SPEC_MIN_LEN_DEVICE_STATUS ||
        response[1] !== OCP_PROTOCOL_ERROR_NONE)
      `uvm_fatal("OCP_GENERAL_RECOVERY", "GENERAL error returned after the checked read-clear")
    ocp_poll_observation();
    fsm_checker.general_recovery_checked = 1;
  endtask

  virtual function void ocp_configure_image_words(ref int words);
    super.ocp_configure_image_words(words);
    // The length-error model owns FIFO_DATA image-remainder overflow. Keep
    // the image smaller than both a legal two-DWORD request and FIFO space.
    if (max_write < 8 || fifo_max < 2 || fifo_depth < 2)
      `uvm_fatal("OCP_FSM_LENGTH", "Discovered geometry cannot isolate image length from physical FIFO capacity")
    if ($test$plusargs("usb_ocp_image_words") && words != 1)
      `uvm_fatal("OCP_FSM_LENGTH", "Transition testcase owns a one-DWORD image")
    words = 1;
  endfunction

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    bytes_t empty;
    bytes_t response;
    bytes_t baseline;
    baseline = data;
    super.ocp_do_check_post_capabilities(data);
    ocp_poll_observation();
    // USB 2.0 9.4.2: a genuine unclaimed DEV0 standard control leaves MIRROR.
    // Compare against this slot's earlier enumeration, not a hardcoded value.
    ocp_do_check_control(1,8'h80,svt_usb_types::GET_CONFIGURATION,0,0,1,empty,response);
    if (response.size() != 1 || response[0] !== configuration_value[1])
      `uvm_fatal("OCP_FSM_STANDARD", "DEV0 standard control changed its discovered configuration")
    ocp_poll_observation();

    if (fsm_checker.require_general_preemption)
      ocp_do_check_general_preemption(baseline);

  endtask

  virtual task ocp_do_check_pre_image();
    bytes_t response;
    bytes_t rejected;
    super.ocp_do_check_pre_image();
    ocp_poll_observation();
    // OCP 1.1 8.2.5/9.1/9.2: two DWORDs exceed the programmed one-DWORD
    // image remainder while fitting the USB-discovered FIFO/transfer limits.
    // The existing IMAGE_LENGTH model permits only FIFO_DATA, not FIFO_CTRL.
    if (scoreboard.model.image_words !== 32'd1 ||
        scoreboard.model.selected_cms !== cms ||
        scoreboard.model.accepted_bytes != 0 ||
        scoreboard.model.returned_bytes != 0 ||
        scoreboard.model.compared_bytes != 0)
      `uvm_fatal("OCP_FSM_LENGTH", "Overflow probe lacks completed one-DWORD CMS programming and an empty byte ledger")
    rejected = '{8'h91,8'h32,8'h73,8'h14,8'h55,8'hb6,8'hf7,8'h98};
    error_model.ocp_configure_request(usb_ocp_protocol_error_model::IMAGE_LENGTH,
      usb_cfg.remote_device_cfg[1].device_address,interface_number,
      OCP_CMD_INDIRECT_FIFO_DATA,scoreboard.model.control[1].epoch,
      scoreboard.model.control[1].generation+1,observer.next_order,rejected);
    ocp_do_check_control(1,8'h21,OCP_BREQUEST_XFER,OCP_CMD_INDIRECT_FIFO_DATA,
      {8'b0,interface_number},16'(rejected.size()),rejected,response,0,1);
    ocp_do_check_error_status();
    if (scoreboard.model.accepted_bytes != 0 ||
        scoreboard.model.returned_bytes != 0 ||
        scoreboard.model.compared_bytes != 0 ||
        scoreboard.model.image_words !== 32'd1 ||
        scoreboard.model.selected_cms !== cms)
      `uvm_fatal("OCP_FSM_LENGTH", "Rejected overflow changed the image/CMS or accepted/returned/compared byte ledger")
    `uvm_info("OCP_FSM_LENGTH", "Checked FIFO_DATA image overflow: image=1 DWORD request=2 DWORDs, no acceptance, STALL/error03/read-clear",UVM_LOW)
    // No reset, drain substitution, or forced state. The inherited flow now
    // sends the one-DWORD image, compares DMA bytes, and activates it.
  endtask

  virtual task ocp_do_check_host_completion();
    super.ocp_do_check_host_completion();
    if (fsm_checker == null || !error_model.finished)
      `uvm_fatal("OCP_FSM_HOST", "Transition experiment did not complete its protocol recovery")
    fsm_checker.recovery_complete = 1;
  endtask
endclass
