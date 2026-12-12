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

class usb_ocp_ep0_retry_seq extends usb_ocp_bringup_seq;
  `uvm_object_utils(usb_ocp_ep0_retry_seq)
  usb_ocp_ep0_retry_host_seq host;

  function new(string name = "usb_ocp_ep0_retry_seq");
    super.new(name);
  endfunction

  virtual function usb_ocp_base_host_seq ocp_prepare_host();
    host = usb_ocp_ep0_retry_host_seq::type_id::create("host");
    if (!uvm_config_db#(usb_ocp_scoreboard)::get(p_sequencer,"","ocp_scoreboard",host.scoreboard))
      `uvm_fatal("OCP_EP0_RETRY_SUITE", "Missing mandatory per-scenario scoreboard")
    return host;
  endfunction

  virtual function usb_ocp_base_mcu_seq ocp_prepare_mcu();
    usb_ocp_ep0_retry_mcu_seq mcu;
    mcu = usb_ocp_ep0_retry_mcu_seq::type_id::create("mcu");
    mcu.host = host;
    return mcu;
  endfunction

  virtual function usb_ocp_base_caliptra_seq ocp_prepare_caliptra();
    usb_ocp_ep0_retry_caliptra_seq caliptra;
    caliptra = usb_ocp_ep0_retry_caliptra_seq::type_id::create("caliptra");
    caliptra.host = host;
    return caliptra;
  endfunction

  task ocp_do_check_write_commit(svt_usb_transfer selected);
    logic [31:0] write_index;
    logic [31:0] initial_index;
    int unsigned expected_index;
    time deadline;
    ral_read32("retry_initial_write_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_1,initial_index);
    if (host.retry.loss_applied || host.retry.data_acks != 0 || $isunknown(initial_index) ||
        (host.nak_mode != "out" && initial_index !== 0))
      `uvm_fatal("OCP_EP0_RETRY_BOUNDARY", "Missing unambiguous pre-acceptance public WRITE_INDEX")
    expected_index = host.retry.original.setup_data_w_length /
                     usb_ocp_ep0_retry_host_seq::DWORD_BYTES;
    if (expected_index == 0 || expected_index >= host.fifo_depth)
      `uvm_fatal("OCP_EP0_RETRY_BOUNDARY", "Selected chunk cannot qualify an unambiguous WRITE_INDEX advance")
    expected_index = (initial_index+expected_index)%host.fifo_depth;
    wait (host.retry.loss_applied || host.retry.original != selected);
    if (host.retry.original != selected)
      `uvm_fatal("OCP_EP0_RETRY_BOUNDARY", "Selected WRITE retired without its required handshake loss")
    deadline = $time + usb_ocp_ep0_retry_host_seq::STATUS_OBSERVATION_TIMEOUT;
    // OCP 1.1 9.2 INDIRECT_FIFO_STATUS: Write Index counts accepted DWORDs.
    // An AXI read preserves the CONTROL transfer; a USB read would replace it.
    do begin
      ral_read32("retry_write_index",
        p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_1,write_index);
      if (host.retry.ocp_post_loss_token_seen() || $time >= deadline)
        `uvm_fatal("OCP_EP0_RETRY_BOUNDARY", "Public write commit was not observed before repeated OUT")
      if (write_index === expected_index) break;
      #1us;
    end while (1);
    host.retry.write_committed_before_retry = 1;
    `uvm_info("OCP_EP0_RETRY_COMMIT", $sformatf(
      "Public WRITE_INDEX=%0d before repeated OUT; expected from original payload=%0d",
      write_index,expected_index), UVM_NONE)
    // USB 2.0 8.6.4: discard the duplicate, without another FIFO write.
    // Keep the host paused through this read so later writes cannot hide it.
    wait (host.retry.status_acked);
    ral_read32("retry_final_write_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_1,write_index);
    if (write_index !== expected_index)
      `uvm_fatal("OCP_EP0_RETRY_DUPLICATE", $sformatf(
        "WRITE_INDEX=%0h after duplicate/Status, expected original commit only=%0d",
        write_index,expected_index))
    `uvm_info("OCP_EP0_RETRY_NONCOMMIT", $sformatf(
      "Public WRITE_INDEX=%0d unchanged after duplicate DATA and acknowledged Status",
      write_index), UVM_NONE)
    host.retry.write_noncommit_checked = 1;
  endtask

  task ocp_do_check_read_status_indices(svt_usb_transfer selected);
    logic [31:0] initial_write_index;
    logic [31:0] initial_read_index;
    logic [31:0] write_index;
    logic [31:0] read_index;
    ral_read32("read_status_initial_write_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_1,initial_write_index);
    ral_read32("read_status_initial_read_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_2,initial_read_index);
    if ($isunknown({initial_write_index,initial_read_index}) || host.retry.loss_applied)
      `uvm_fatal("OCP_EP0_RETRY_STATUS", "Read STATUS lacks pre-loss public FIFO-index baselines")
    host.retry.read_status_baseline_checked = 1;
    wait (host.retry.data_acks >= 2 || host.retry.original != selected);
    if (host.retry.original != selected)
      `uvm_fatal("OCP_EP0_RETRY_STATUS", "Read STATUS retired without two accepting wire handshakes")
    ral_read32("read_status_final_write_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_1,write_index);
    ral_read32("read_status_final_read_index",
      p_sequencer.reg_model.combo.recovery.INDIRECT_FIFO_STATUS_2,read_index);
    if (write_index !== initial_write_index || read_index !== initial_read_index)
      `uvm_fatal("OCP_EP0_RETRY_STATUS", "Retried PROT_CAP OUT STATUS changed public FIFO indices")
    ocp_poll_check_final_ack_retirement();
    host.retry.read_status_noncommit_checked = 1;
    `uvm_info("OCP_EP0_RETRY_STATUS_NONCOMMIT", $sformatf(
      "Repeated OUT STATUS preserves WRITE_INDEX=%0d READ_INDEX=%0d",
      write_index,read_index), UVM_NONE)
  endtask

  task ocp_poll_check_final_ack_retirement();
    uvm_reg status_reg;
    int unsigned state_lsb;
    logic [31:0] status;
    time deadline;
    wait (host.retry.status_acked);
    status_reg = p_sequencer.reg_model.combo.recovery.CALIPTRA_STATUS;
    state_lsb = p_sequencer.reg_model.combo.recovery.CALIPTRA_STATUS.POST_SYNC_ARB_STATE.get_lsb_pos();
    deadline = $time + usb_ocp_ep0_retry_host_seq::STATUS_OBSERVATION_TIMEOUT;
    // Read over AXI so a replacement USB SETUP cannot mask failed retirement.
    do begin
      ral_read32("final_ack_arb_state",status_reg,status);
      if (status[state_lsb +: $bits(usb_ocp_arb_state_e)] === USB_OCP_ARB_IDLE) begin
        host.retry.final_ack_retired = 1;
        `uvm_info("OCP_FINAL_IN_RETIRED", "OUT STATUS retired the read before any new SETUP", UVM_NONE)
        return;
      end
      #1us;
    end while ($time < deadline);
    `uvm_fatal("OCP_FINAL_IN_RETIRE", $sformatf(
      "DUT accepted OUT STATUS but did not retire the read: POST_SYNC_ARB_STATE=%0d",
      status[state_lsb +: $bits(usb_ocp_arb_state_e)]))
  endtask

  task ocp_do_check_selected_requests();
    svt_usb_transfer selected;
    wait (host != null && host.retry != null);
    while (!host.completed) begin
      wait (host.completed || host.retry.original != null);
      if (host.completed) return;
      selected = host.retry.original;
      if (host.retry.final_ack_status)
        ocp_poll_check_final_ack_retirement();
      else if (!host.retry.skip_loss && !host.status_probe) begin
        if (host.retry.kind == usb_ocp_ep0_retry_control::WRITE_RETRY)
          ocp_do_check_write_commit(selected);
        else if (host.retry.kind == usb_ocp_ep0_retry_control::READ_STATUS_RETRY)
          ocp_do_check_read_status_indices(selected);
      end
      wait (host.completed || host.retry.original != selected);
    end
  endtask

  task body();
    fork
      super.body();
      ocp_do_check_selected_requests();
    join
  endtask
endclass
