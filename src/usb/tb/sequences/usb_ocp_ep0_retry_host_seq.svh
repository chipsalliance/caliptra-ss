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

class usb_ocp_ep0_retry_host_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_ep0_retry_host_seq)
  localparam int unsigned IMAGE_WORDS = 32;
  localparam int unsigned DWORD_BYTES = 4;
  localparam int unsigned RETRY_PAYLOAD_BYTES = 64;
  localparam time STATUS_OBSERVATION_TIMEOUT = 100us;
  localparam time RETRY_RECOVERY_TIMEOUT = 250us;
  localparam int unsigned SCENARIO_COUNT = 12;
  typedef struct {
    string name;
    string mode;
    string nak_mode;
    bit single_dword;
  } scenario_t;
  scenario_t scenarios[$];
  int scenario_order[$];
  bit [SCENARIO_COUNT-1:0] executed_scenarios;
  bit [SCENARIO_COUNT-1:0] passed_scenarios;
  bit suite_mode;
  int unsigned scenario_generation;
  int unsigned caliptra_ready_generation;
  int unsigned caliptra_completed_generation;
  usb_ocp_scoreboard scoreboard;
  usb_ocp_ep0_retry_control retry;
  usb_ocp_ep0_retry_callback protocol_callback;
  usb_ocp_ep0_retry_packet_callback packet_callback;
  usb_ocp_ep0_retry_timeout_catcher timeout_catcher;
  string mode = "all";
  string nak_mode;
  int unsigned write_offset;
  bit status_probe;
  bit read_probe;
  bit write_selected;
  bit single_dword_write;
  bit watchdog_canary;
  int unsigned read_cases;
  int unsigned write_cases;

  constraint retry_image_c {
    foreach (image[i])
      image[i] == 8'(i ^ (i >> 8) ^ 8'ha5 ^ (suite_mode ? scenario_generation : 0));
  }

  function new(string name = "usb_ocp_ep0_retry_host_seq");
    super.new(name);
  endfunction

  virtual function void ocp_configure_image_words(ref int words);
    words = IMAGE_WORDS;
    if (nak_mode == "out") begin
      if (fifo_depth < IMAGE_WORDS || fifo_depth % 64 != 0)
        `uvm_fatal("OCP_EP0_RETRY_NAK", "Discovered FIFO cannot support the native DMA batch hold")
      words += fifo_depth;
    end
  endfunction

  virtual function void ocp_configure_chunk_words(int offset, int words,
      int chunk_limit, ref int chunk_words);
    int unsigned retry_words;
    if (offset == 0) chunk_words = words < chunk_limit ? words : chunk_limit;
    write_offset = offset;
    if (nak_mode == "out") begin
      chunk_words = words-offset < chunk_limit ? words-offset : chunk_limit;
      if (offset < fifo_depth && chunk_words > fifo_depth-offset)
        chunk_words = fifo_depth-offset;
    end
    if ((mode inside {"both","write"}) &&
        offset == (nak_mode == "out" ? fifo_depth : 0)) begin
      retry_words = single_dword_write ? 1 : RETRY_PAYLOAD_BYTES/DWORD_BYTES;
      if (retry_words > chunk_limit || retry_words > words-offset ||
          retry_words >= fifo_depth)
        `uvm_fatal("OCP_EP0_RETRY_LENGTH", $sformatf(
          "Discovered profile cannot exercise the required %0d-byte retry: chunk_limit=%0d remaining=%0d depth=%0d DWORDs",
          retry_words*DWORD_BYTES,chunk_limit,words-offset,fifo_depth))
      chunk_words = retry_words;
    end
  endfunction

  function bit ocp_check_retry_selection(int device, bit host_to_device,
      logic [15:0] value);
    return device == 1 && mode != "control" &&
      (status_probe || read_probe ||
       ((mode inside {"both","write"}) && !write_selected &&
        (nak_mode != "out" || write_offset == fifo_depth) &&
        value == OCP_CMD_INDIRECT_FIFO_DATA && host_to_device));
  endfunction

  virtual task ocp_do_check_control(int device, logic [7:0] bm, logic [7:0] request,
      logic [15:0] value, logic [15:0] index, logic [15:0] length,
      bytes_t write_data, output bytes_t read_data,
      input bit expect_replacement = 0, input bit expect_protocol_stall = 0);
    int unsigned next_sof;
    if (ocp_check_retry_selection(device,!bm[7],value)) begin
      if (!packet_callback.checking_sof || packet_callback.stopped)
        `uvm_fatal("OCP_EP0_RETRY_SOF", "Selected retry has no active SOF admission")
      // Start the selected CONTROL after a real SOF, rather than spending
      // its unchanged watchdog queued behind the microframe EOF guard.
      next_sof = packet_callback.sof_count+1;
      fork
        begin
          fork
            begin wait (packet_callback.sof_count >= next_sof); end
            begin #(packet_callback.SOF_PERIOD+packet_callback.SOF_TOLERANCE+
                    packet_callback.SOF_OBSERVATION_TIMEOUT); end
          join_any
          disable fork;
        end
      join
      if (packet_callback.sof_count < next_sof)
        `uvm_fatal("OCP_EP0_RETRY_SOF", "Selected retry lacks a fresh transmitted SOF")
    end
    super.ocp_do_check_control(device,bm,request,value,index,length,
      write_data,read_data,expect_replacement,expect_protocol_stall);
  endtask

  virtual function void ocp_configure_control_request(svt_usb_transfer tr, int device);
    usb_ocp_ep0_retry_control::retry_kind_e kind;
    if (!ocp_check_retry_selection(device,
        tr.setup_data_bmrequesttype_dir == svt_usb_types::HOST_TO_DEVICE,
        tr.setup_data_w_value)) return;
    retry.status_probe = status_probe;
    if (status_probe) begin
      retry.ocp_configure_request(tr,usb_ocp_ep0_retry_control::WRITE_RETRY);
      return;
    end
    if (read_probe)
      kind = mode == "read_status" ? usb_ocp_ep0_retry_control::READ_STATUS_RETRY :
                                    usb_ocp_ep0_retry_control::READ_RETRY;
    else begin
      kind = usb_ocp_ep0_retry_control::WRITE_RETRY;
      write_selected = 1;
    end
    retry.ocp_configure_request(tr,kind);
  endfunction

  virtual task ocp_wait_peer_completion(svt_usb_transfer tr, int device);
    bit observed;
    if (tr != retry.original) return;
    if (watchdog_canary) begin
      `uvm_info("OCP_EP0_RETRY_WATCHDOG_CANARY",
        "Holding selected completion to exercise the independent watchdog", UVM_NONE)
      wait (retry.original != tr);
      return;
    end
    if (tr.status == svt_sequence_item::ACCEPT && !retry.status_acked) begin
      observed = 0;
      fork
        begin
          fork
            begin wait (retry.status_acked); observed = 1; end
            begin #(STATUS_OBSERVATION_TIMEOUT); end
          join_any
          disable fork;
        end
      join
      if (!observed)
        `uvm_error("OCP_EP0_RETRY_STATUS", "Native completion lacks an independently observed Status ACK")
    end
    if (retry.kind inside {usb_ocp_ep0_retry_control::READ_RETRY,
                           usb_ocp_ep0_retry_control::READ_STATUS_RETRY}) read_cases++;
    else if (!status_probe) write_cases++;
    if (retry.final_ack_status) begin
      retry.ocp_check_final_ack_status();
      wait (retry.final_ack_retired);
      retry.original = null;
      return;
    end
    if (status_probe) begin
      retry.ocp_check_status_probe();
      return;
    end
    if (nak_mode inside {"out","in"} &&
        (retry.data_naks == 0 || retry.loss_data_tokens < 2))
      `uvm_error("OCP_EP0_RETRY_NAK", "Selected native DATA/Status NAK boundary was not reached")
    if (retry.kind == usb_ocp_ep0_retry_control::WRITE_RETRY && retry.loss_applied)
      wait (retry.write_noncommit_checked);
    if (retry.kind == usb_ocp_ep0_retry_control::READ_STATUS_RETRY && retry.loss_applied)
      wait (retry.read_status_noncommit_checked);
    retry.ocp_check_completion();
  endtask

  virtual task ocp_do_control_interleave(svt_usb_transfer tr, int device);
    bit retired;
    if (tr != retry.original) return;
    retired = 0;
    fork
      begin
        fork
          begin wait (retry.original != tr); retired = 1; end
          begin #(RETRY_RECOVERY_TIMEOUT); end
        join_any
        disable fork;
      end
    join
    if (!retired) begin
      if (retry.final_ack_status)
        `uvm_fatal("OCP_FINAL_IN_STATUS", $sformatf(
          "OUT STATUS did not retire before watchdog: armed=%0b IN_DATA=%0d host_ACK=%0d OUT_ZLP=%0b DUT_accept=%0b",
          retry.final_ack_armed,retry.data_packets,retry.data_acks,
          retry.final_status_data,retry.status_acked))
      retry.ocp_check_completion();
      `uvm_fatal("OCP_EP0_RETRY_TIMEOUT", $sformatf(
        "Selected CONTROL retry did not recover within its independent %0t watchdog",
        RETRY_RECOVERY_TIMEOUT))
    end
  endtask

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    bytes_t repeated;
    bytes_t empty;
    if (nak_mode == "status") begin
      status_probe = 1;
      ocp_do_check_control(1,0,svt_usb_types::SET_CONFIGURATION,
                          configuration_value[1],0,0,empty,repeated);
      status_probe = 0;
    end
    if (mode == "write") return;
    read_probe = 1;
    if (nak_mode == "in") begin
      ocp_do_check_control(1,8'h80,svt_usb_types::GET_CONFIGURATION,
                          0,0,1,empty,repeated);
      read_probe = 0;
      if (repeated.size() != 1 || repeated[0] !== configuration_value[1])
        `uvm_fatal("OCP_EP0_RETRY_READ", "Retried configuration differs from protocol discovery")
      return;
    end
    ocp_do_check_read(OCP_CMD_PROT_CAP,repeated);
    read_probe = 0;
    if (repeated.size() != data.size())
      `uvm_fatal("OCP_EP0_RETRY_READ", "PROT_CAP changed length across the retry experiment")
    foreach (data[i])
      if (repeated[i] !== data[i])
        `uvm_fatal("OCP_EP0_RETRY_READ", "Retried PROT_CAP differs from preceding protocol discovery")
  endtask

  virtual task ocp_do_sof(bit on);
    if (!on) packet_callback.ocp_wait_check_sof_deadline();
    packet_callback.ocp_check_sof_window(on);
    super.ocp_do_sof(on);
  endtask

  function void ocp_check_scenario_options();
    if (single_dword_write && (!(mode inside {"both","write"}) || nak_mode == "status"))
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "One-DWORD DATA retry requires write/both mode without a Status-only probe")
    if (!(nak_mode inside {"","out","in","status"}) ||
        (nak_mode == "in" && mode != "read") ||
        (nak_mode inside {"out","status"} && mode != "write"))
      `uvm_fatal("OCP_EP0_RETRY_NAK", "Native NAK variants require their read/write retry mode")
    if (!(mode inside {"both","read","write","control","final_ack_status","read_status"}) ||
        ocp_cfg.full_speed)
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Select an owned EP0 retry mode in hub_bypass HS")
  endfunction

  function void ocp_configure_scenario(int id);
    if (retry.original != null)
      `uvm_fatal("OCP_EP0_RETRY_SUITE", "Previous selected CONTROL is still outstanding")
    mode = scenarios[id].mode;
    nak_mode = scenarios[id].nak_mode;
    single_dword_write = scenarios[id].single_dword;
    ocp_check_scenario_options();
    read_cases = 0;
    write_cases = 0;
    read_probe = 0;
    status_probe = 0;
    write_selected = 0;
    write_offset = 0;
    retry.status_probe = 0;
    retry.selected_transfer = null;
    retry.final_ack_status = mode == "final_ack_status";
    // Preserve ARM's time-zero receiver; only HIT is sticky evidence.
    uvm_event_pool::get_global(usb_ocp_ep0_retry_control::FINAL_ACK_HIT).reset();
  endfunction

  function void ocp_prepare_scenarios();
    scenarios = '{
      '{"both_64",             "both",             "",       0},
      '{"control",             "control",          "",       0},
      '{"read",                "read",             "",       0},
      '{"final_in_ack_status", "final_ack_status", "",       0},
      '{"write_64",            "write",            "",       0},
      '{"both_single_dword",   "both",             "",       1},
      '{"write_single_dword",  "write",            "",       1},
      '{"out_nak_64",          "write",            "out",    0},
      '{"out_nak_single_dword","write",            "out",    1},
      '{"read_in_nak",         "read",             "in",     0},
      '{"write_status_nak",    "write",            "status", 0},
      '{"read_status_lost_ack","read_status",      "",       0}
    };
    if (scenarios.size() != SCENARIO_COUNT)
      `uvm_fatal("OCP_EP0_RETRY_SUITE", "Mandatory scenario table is incomplete")
    foreach (scenarios[i]) scenario_order.push_back(i);
    scenario_order.shuffle();
    ocp_configure_scenario(scenario_order[0]);
  endfunction

  function void ocp_check_scenario_completion();
    int unsigned expected_bytes;
    if (read_cases != (mode inside {"both","read","final_ack_status","read_status"}) ||
        write_cases != (mode inside {"both","write"}))
      `uvm_fatal("OCP_EP0_RETRY_COVERAGE", "Selected native retry experiment did not complete")
    if (write_cases != 0) begin
      expected_bytes = single_dword_write ? DWORD_BYTES : RETRY_PAYLOAD_BYTES;
      if (retry.first_bytes.size() != expected_bytes)
        `uvm_fatal("OCP_EP0_RETRY_LENGTH", $sformatf(
          "Selected retry DATA payload has %0d observed bytes, required %0d",
          retry.first_bytes.size(),expected_bytes))
      `uvm_info("OCP_EP0_RETRY_PAYLOAD", $sformatf(
        "mode=%s nak=%s one_dword=%0b required=%0d observed=%0d",
        mode,nak_mode,single_dword_write,expected_bytes,retry.first_bytes.size()), UVM_NONE)
    end
    `uvm_info("OCP_EP0_RETRY_COMPLETE", $sformatf(
      "mode=%s one_dword=%0b read_cases=%0d write_cases=%0d; existing image/activation/drain checks retained",
      mode,single_dword_write,read_cases,write_cases), UVM_NONE)
  endfunction

  virtual task ocp_do_check_recovery();
    bytes_t reset;
    time deadline;
    int id;
    int errors_before;
    uvm_report_server reports;
    if (!suite_mode) begin
      super.ocp_do_check_recovery();
      return;
    end
    reports = uvm_report_server::get_server();
    foreach (scenario_order[i]) begin
      id = scenario_order[i];
      if (executed_scenarios[id])
        `uvm_fatal("OCP_EP0_RETRY_SUITE", "Scenario was selected twice")
      executed_scenarios[id] = 1;
      errors_before = reports.get_severity_count(UVM_ERROR);
      `uvm_info("OCP_EP0_RETRY_SCENARIO", $sformatf(
        "BEGIN id=%0d name=%s generation=%0d order=%p",
        id,scenarios[id].name,scenario_generation,scenario_order), UVM_NONE)
      deadline = $time + STATUS_OBSERVATION_TIMEOUT;
      while (caliptra_ready_generation != scenario_generation) begin
        if ($time >= deadline)
          `uvm_fatal("OCP_EP0_RETRY_SUITE", "Fresh firmware recovery baseline was not prepared")
        #1us;
      end
      super.ocp_do_check_recovery();
      deadline = $time + STATUS_OBSERVATION_TIMEOUT;
      while (caliptra_completed_generation != scenario_generation ||
             !scoreboard.ocp_check_drained()) begin
        if ($time >= deadline)
          `uvm_fatal("OCP_EP0_RETRY_SUITE", "Scenario lacks fresh producer completion/checker drain")
        #1us;
      end
      scoreboard.ocp_check_complete();
      ocp_check_scenario_completion();
      if (reports.get_severity_count(UVM_ERROR) != errors_before)
        `uvm_fatal("OCP_EP0_RETRY_SUITE", "Scenario reported a checking error")
      passed_scenarios[id] = 1;
      `uvm_info("OCP_EP0_RETRY_SCENARIO", $sformatf(
        "PASS id=%0d name=%s generation=%0d accepted=%0d returned=%0d compared=%0d",
        id,scenarios[id].name,scenario_generation,scoreboard.model.accepted_bytes,
        scoreboard.model.returned_bytes,scoreboard.model.compared_bytes), UVM_NONE)
      if (i+1 == scenario_order.size()) break;
      // OCP 1.1 9.2 INDIRECT_FIFO_CTRL: reset indices through USB.
      // Do not reset the model or stop persistent endpoint services.
      reset = '{cms,8'h01,0,0,0,0};
      ocp_do_check_write(OCP_CMD_INDIRECT_FIFO_CTRL,reset);
      deadline = $time + STATUS_OBSERVATION_TIMEOUT;
      while (!scoreboard.ocp_check_drained()) begin
        if ($time >= deadline)
          `uvm_fatal("OCP_EP0_RETRY_SUITE", "Observed FIFO reset did not retire")
        #1us;
      end
      ocp_configure_scenario(scenario_order[i+1]);
      scenario_generation++;
    end
    if (executed_scenarios !== '1 || passed_scenarios !== '1 ||
        reports.get_severity_count(UVM_ERROR) != 0 ||
        reports.get_severity_count(UVM_FATAL) != 0)
      `uvm_fatal("OCP_EP0_RETRY_SUITE", "Not every mandatory scenario completed without errors")
    `uvm_info("OCP_EP0_RETRY_SUITE", $sformatf(
      "All %0d scenarios passed; executed=0x%0h passed=0x%0h order=%p",
      SCENARIO_COUNT,executed_scenarios,passed_scenarios,scenario_order), UVM_NONE)
  endtask

  task body();
    usb_ocp_ep0_retry_observer retry_observer;
    resolve_host_context(1);
    void'($value$plusargs("usb_ocp_ep0_retry=%s",mode));
    void'($value$plusargs("usb_ocp_ep0_retry_nak=%s",nak_mode));
    single_dword_write = $test$plusargs("usb_ocp_ep0_retry_single_dword");
    retry = usb_ocp_ep0_retry_control::type_id::create("retry");
    suite_mode = mode == "all";
    if (suite_mode) begin
      if (nak_mode != "" || single_dword_write ||
          $test$plusargs("usb_ocp_ep0_retry_skip_loss") ||
          $test$plusargs("usb_ocp_ep0_retry_watchdog_canary"))
        `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Mandatory suite cannot be restricted by single-scenario controls")
      if (scoreboard == null)
        `uvm_fatal("OCP_EP0_RETRY_SUITE", "Missing mandatory per-scenario scoreboard")
      // Late software-owned probes must fit the unchanged CONTROL watchdog.
      if (ocp_cfg.idle_poll_max > STATUS_OBSERVATION_TIMEOUT)
        ocp_cfg.idle_poll_max = STATUS_OBSERVATION_TIMEOUT;
      scoreboard.model.repeat_recovery = 1;
      ocp_prepare_scenarios();
    end
    ocp_check_scenario_options();
    scenario_generation = 1;
    retry.final_ack_status = mode == "final_ack_status";
    retry.skip_loss = $test$plusargs("usb_ocp_ep0_retry_skip_loss");
    if (retry.final_ack_status && retry.skip_loss)
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Final-ACK STATUS mode requires DUT-side ACK corruption")
    watchdog_canary = $test$plusargs("usb_ocp_ep0_retry_watchdog_canary");
    if (retry.skip_loss && mode == "control")
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Missing-injection canary requires a retry experiment")
    if (watchdog_canary && (!retry.skip_loss || mode != "read"))
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Watchdog canary requires read mode without handshake loss")
    if (!$cast(retry_observer,observer))
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Missing injection-aware observer")
    retry_observer.control = retry;
    protocol_callback = usb_ocp_ep0_retry_callback::type_id::create("protocol_callback");
    packet_callback = usb_ocp_ep0_retry_packet_callback::type_id::create("packet_callback");
    protocol_callback.control = retry;
    packet_callback.control = retry;
    timeout_catcher = usb_ocp_ep0_retry_timeout_catcher::type_id::create("timeout_catcher");
    timeout_catcher.control = retry;
    if (host_agent.prot == null || host_agent.link_mon == null)
      `uvm_fatal("OCP_EP0_RETRY_SCOPE", "Native protocol or wire monitor unavailable")
    uvm_callbacks#(svt_usb_protocol)::add(host_agent.prot,protocol_callback);
    uvm_report_cb::add(host_agent.prot,timeout_catcher);
    uvm_callbacks#(svt_usb_link_monitor,svt_usb_link_monitor_callback)::add(
      host_agent.link_mon,packet_callback);
    fork
      packet_callback.ocp_poll_check_sof();
      begin
        super.body();
        packet_callback.stopped = 1;
      end
    join
    uvm_callbacks#(svt_usb_protocol)::delete(host_agent.prot,protocol_callback);
    uvm_report_cb::delete(host_agent.prot,timeout_catcher);
    uvm_callbacks#(svt_usb_link_monitor,svt_usb_link_monitor_callback)::delete(
      host_agent.link_mon,packet_callback);
    if (!suite_mode) ocp_check_scenario_completion();
  endtask
endclass
