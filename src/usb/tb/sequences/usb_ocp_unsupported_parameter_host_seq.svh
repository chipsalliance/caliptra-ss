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

class usb_ocp_unsupported_parameter_host_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_unsupported_parameter_host_seq)
  // OCP 1.1 9.2 scalar encodings not defined in the shared spec package.
  localparam logic [7:0] OCP_DR_RESET_NONE = 8'h00;
  localparam logic [7:0] OCP_DR_RESET_DEVICE = 8'h01;
  localparam logic [7:0] OCP_DR_RESET_MANAGEMENT = 8'h02;
  localparam logic [7:0] OCP_DR_FORCED_NONE = 8'h00;
  localparam logic [7:0] OCP_DR_FLASHLESS = 8'h0e;
  localparam logic [7:0] OCP_DR_FORCED_RECOVERY = 8'h0f;
  localparam logic [7:0] OCP_DR_MASTERING_DISABLED = 8'h00;
  localparam logic [7:0] OCP_DR_MASTERING_ENABLED = 8'h01;
  localparam logic [7:0] OCP_RC_NO_ACTIVATE_CODE = 8'h00;
  usb_ocp_scoreboard scoreboard;
  usb_ocp_unsupported_parameter_model parameter_model;
  int unsigned samples = 32;
  int unsigned host_cases;
  int unsigned host_positive;
  int unsigned host_parameter;
  int unsigned host_command;
  bit experiments_complete;

  function new(string name = "usb_ocp_unsupported_parameter_host_seq");
    super.new(name);
    host_cases = 0;
    host_positive = 0;
    host_parameter = 0;
    host_command = 0;
  endfunction

  task ocp_poll_check_parameter_observation();
    time deadline;
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (scoreboard.busy || !observer.ocp_check_snapshots_consumed() ||
           scoreboard.model.ready_controls.size() != 0 ||
           scoreboard.deferred_axi.size() != 0) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_PARAMETER_OBSERVATION", {parameter_model.ocp_prepare_marker(),
          " ordered observations did not retire; no synthetic completion"})
      #1ns;
    end
  endtask

  task ocp_do_check_parameter_service(int unsigned operation);
    time deadline;
    deadline = $time + ocp_cfg.control_transfer_timeout;
    if (parameter_model.service_requested)
      `uvm_fatal("OCP_PARAMETER_OWNER", "Host overlapped frontdoor service requests")
    parameter_model.service_complete = 0;
    parameter_model.service_operation = operation;
    parameter_model.service_requested = 1;
    while (!parameter_model.service_complete) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_PARAMETER_PREREQ", {parameter_model.ocp_prepare_marker(),
          $sformatf(" MCU frontdoor service=%0d timed out",operation)})
      #1ns;
    end
    ocp_poll_check_parameter_observation();
    if (operation == 2) parameter_model.ocp_check_snapshot();
  endtask

  // Independent host oracle: only bytes returned by this USB PROT_CAP read
  // can determine whether to submit an expected STATUS STALL probe.
  // OCP 1.1 9.1/9.2: mastering enable requires interface isolation.
  function logic [7:0] ocp_predict_parameter_error(bytes_t received_caps,
      logic [7:0] command, bytes_t data);
    logic [15:0] features;
    bit invalid;
    if (received_caps.size() != OCP_SPEC_LEN_PROT_CAP ||
        data.size() != (command == OCP_CMD_DEVICE_RESET ?
          OCP_SPEC_LEN_DEVICE_RESET : OCP_SPEC_LEN_RECOVERY_CTRL))
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Host prediction lacks actual USB capability/payload bytes")
    foreach (received_caps[i])
      if ($isunknown(received_caps[i]))
        `uvm_fatal("OCP_PARAMETER_PREREQ", "Host cannot classify unknown USB capability bytes")
    foreach (data[i])
      if ($isunknown(data[i]))
        `uvm_fatal("OCP_PARAMETER_PREREQ", "Host cannot classify unknown scalar bytes")
    features = {received_caps[OCP_OFF_PC_AGENT_CAPS_HI],received_caps[OCP_OFF_PC_AGENT_CAPS_LO]};
    if (command == OCP_CMD_RECOVERY_CTRL) begin
      invalid = 0;
      case (data[OCP_OFF_RC_IMG_SEL])
        OCP_RC_IMAGE_SEL_NONE: begin end
        OCP_RC_IMAGE_SEL_CMS:
          invalid = data[OCP_OFF_RC_CMS] >= received_caps[OCP_OFF_PC_CMS_COUNT];
        OCP_RC_IMAGE_SEL_LOCAL: invalid |= !features[OCP_CAP_LOCAL_C_IMAGE];
        default: invalid = 1;
      endcase
      invalid |= !(data[OCP_OFF_RC_ACTIVATE] inside {OCP_RC_NO_ACTIVATE_CODE,OCP_RC_ACTIVATE_CODE});
    end else if (command == OCP_CMD_DEVICE_RESET) begin
      if (!(features[OCP_CAP_FORCED_RECOVERY] || features[OCP_CAP_MGMT_RESET] ||
            features[OCP_CAP_DEVICE_RESET] || features[OCP_CAP_FLASHLESS_BOOT] ||
            features[OCP_CAP_INTERFACE_ISOLATION]))
        return OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND;
      invalid = 0;
      case (data[OCP_OFF_DR_RESET_CONTROL])
        OCP_DR_RESET_NONE: begin end
        OCP_DR_RESET_DEVICE: invalid |= !features[OCP_CAP_DEVICE_RESET];
        OCP_DR_RESET_MANAGEMENT: invalid |= !features[OCP_CAP_MGMT_RESET];
        default: invalid = 1;
      endcase
      case (data[OCP_OFF_DR_FORCED_RECOV])
        OCP_DR_FORCED_NONE: begin end
        OCP_DR_FLASHLESS: invalid |= !features[OCP_CAP_FLASHLESS_BOOT];
        OCP_DR_FORCED_RECOVERY: invalid |= !features[OCP_CAP_FORCED_RECOVERY];
        default: invalid = 1;
      endcase
      invalid |= !(data[OCP_OFF_DR_IFACE_CONTROL] inside {OCP_DR_MASTERING_DISABLED,OCP_DR_MASTERING_ENABLED});
      invalid |= data[OCP_OFF_DR_IFACE_CONTROL] == OCP_DR_MASTERING_ENABLED &&
        !features[OCP_CAP_INTERFACE_ISOLATION];
    end else
      `uvm_fatal("OCP_PARAMETER_OWNER", "Host oracle owns only scalar RESET/RECOVERY_CTRL")
    return invalid ? OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER : OCP_PROTOCOL_ERROR_NONE;
  endfunction

  virtual function void ocp_check_stall_result(usb_ocp_event observed);
    parameter_model.ocp_check_host_result(observed);
  endfunction

  virtual task ocp_wait_peer_completion(svt_usb_transfer tr, int device);
    time deadline;
    if (!parameter_model.case_open || device != 1 ||
        tr.setup_data_bmrequesttype_dir !== 0 ||
        tr.setup_data_w_value[7:0] !== parameter_model.setup[2]) return;
    // The native routed response is not sufficient evidence. Wait for its
    // ordered packet/native reconciliation; never manufacture retirement.
    deadline = $time + ocp_cfg.control_transfer_timeout;
    while (!parameter_model.native_checked) begin
      if ($time >= deadline)
        `uvm_fatal("OCP_PARAMETER_NATIVE", {parameter_model.ocp_prepare_marker(),
          " routed response lacks exact wire/native completion"})
      #1ns;
    end
  endtask

  task ocp_do_check_parameter_case(bytes_t received_caps, logic [7:0] command,
      bytes_t data, string label);
    bytes_t response;
    bytes_t empty;
    logic [7:0] predicted;
    predicted = ocp_predict_parameter_error(received_caps,command,data);
    ocp_poll_check_parameter_observation();
    parameter_model.ocp_configure_case(usb_cfg.remote_device_cfg[1].device_address,
      interface_number,scoreboard.model.control[1].epoch,
      scoreboard.model.control[1].generation+1,observer.next_order,command,data,label);
    if (parameter_model.capabilities !== received_caps ||
        parameter_model.expected_error !== predicted)
      `uvm_fatal("OCP_PARAMETER_PREDICTION", "Independent host and passive USB capability predictions disagree")
    host_cases++;
    case (predicted)
      OCP_PROTOCOL_ERROR_NONE: host_positive++;
      OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND: host_command++;
      OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER: host_parameter++;
    endcase
    `uvm_info("OCP_PARAMETER_HOST_PREDICT", $sformatf(
      "%s host_USB_caps=%p host_expected=%02h",
      parameter_model.ocp_prepare_marker(),received_caps,predicted),UVM_LOW)
    ocp_do_check_control(1,8'h21,OCP_BREQUEST_XFER,16'(command),
      {8'b0,interface_number},
      16'(command == OCP_CMD_DEVICE_RESET ? OCP_SPEC_LEN_DEVICE_RESET : OCP_SPEC_LEN_RECOVERY_CTRL),
      data,response,0,predicted != OCP_PROTOCOL_ERROR_NONE);
    ocp_poll_check_parameter_observation();
    if (!parameter_model.native_checked)
      `uvm_fatal("OCP_PARAMETER_NATIVE", "Scalar submission returned without native/wire completion")
    // All writable bytes must already be committed BEFORE any error-clear
    // recovery. Each round has two independent AXI scalar/EXT reads.
    ocp_do_check_parameter_service(2);
    ocp_do_check_control(1,8'h02,svt_usb_types::CLEAR_FEATURE,0,0,0,empty,response);
    ocp_poll_check_parameter_observation();
    // Ordinary standard SETUP must recover the pipe, without clearing the
    // OCP error. This must not fall back to platform/USB resets.
    ocp_do_check_control(1,8'h80,svt_usb_types::GET_CONFIGURATION,0,0,1,empty,response);
    if (response.size() != 1 || response[0] !== configuration_value[1])
      `uvm_fatal("OCP_PARAMETER_RECOVERY", "Ordinary SETUP failed to preserve discovered configuration")
    ocp_do_check_parameter_service(2);
    ocp_do_check_read(OCP_CMD_DEVICE_STATUS,response);
    ocp_do_check_read(OCP_CMD_DEVICE_STATUS,response);
    ocp_poll_check_parameter_observation();
    ocp_do_check_parameter_service(2);
    parameter_model.ocp_check_case_complete();
  endtask

  task ocp_do_check_parameter_sample(bytes_t received_caps);
    logic [15:0] features;
    bit all_reset_features;
    logic [7:0] valid_cms;
    logic [7:0] invalid_cms;
    logic [7:0] reserved;
    logic [7:0] unused_selectors[$];
    bytes_t data;
    int unsigned count;
    features = {received_caps[OCP_OFF_PC_AGENT_CAPS_HI],received_caps[OCP_OFF_PC_AGENT_CAPS_LO]};
    all_reset_features = features[OCP_CAP_DEVICE_RESET] && features[OCP_CAP_MGMT_RESET] &&
      features[OCP_CAP_FORCED_RECOVERY] && features[OCP_CAP_FLASHLESS_BOOT] &&
      features[OCP_CAP_INTERFACE_ISOLATION];
    count = received_caps[OCP_OFF_PC_CMS_COUNT];
    valid_cms = 8'($urandom_range(count-1,0));
    invalid_cms = 8'($urandom_range(255,count));
    // OCP 1.1 9.2: only memory-window selection consumes the CMS byte.
    // Activation stays inert, including supported LOCAL counterparts.
    data = '{8'(count),OCP_RC_IMAGE_SEL_CMS,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"cms_first_invalid");
    data = '{invalid_cms,OCP_RC_IMAGE_SEL_CMS,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"cms_random_invalid");
    data = '{8'hff,OCP_RC_IMAGE_SEL_CMS,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"cms_max_invalid");
    if (features[OCP_CAP_PUSH_C_IMAGE]) begin
      data = '{8'(count-1),OCP_RC_IMAGE_SEL_CMS,OCP_RC_NO_ACTIVATE_CODE};
      ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"cms_last_valid");
      data = '{valid_cms,OCP_RC_IMAGE_SEL_CMS,OCP_RC_NO_ACTIVATE_CODE};
      ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"cms_random_valid");
    end
    data = '{valid_cms,OCP_RC_IMAGE_SEL_LOCAL,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"local_selection");
    reserved = 8'($urandom_range(255,OCP_RC_IMAGE_SEL_LOCAL+1));
    data = '{valid_cms,reserved,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"reserved_image_selection");
    data = '{valid_cms,OCP_RC_IMAGE_SEL_NONE,OCP_RC_NO_ACTIVATE_CODE};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"inert_recovery");
    unused_selectors = '{8'(count)};
    if (count < 255) unused_selectors.push_back(8'hff);
    foreach (unused_selectors[i]) begin
      data = '{unused_selectors[i],OCP_RC_IMAGE_SEL_NONE,OCP_RC_NO_ACTIVATE_CODE};
      ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"inert_unused_cms");
      data = '{unused_selectors[i],OCP_RC_IMAGE_SEL_LOCAL,OCP_RC_NO_ACTIVATE_CODE};
      ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"local_unused_cms");
    end
    reserved = 8'($urandom_range(254,OCP_RC_NO_ACTIVATE_CODE+1));
    if (reserved >= OCP_RC_ACTIVATE_CODE) reserved++;
    data = '{valid_cms,OCP_RC_IMAGE_SEL_NONE,reserved};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_RECOVERY_CTRL,data,"reserved_activation");
    // FR0e/0f affect the next platform reset; reset0 is deliberately inert.
    data = '{OCP_DR_RESET_NONE,OCP_DR_FLASHLESS,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"flashless_next_reset");
    data = '{OCP_DR_RESET_NONE,OCP_DR_FORCED_RECOVERY,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"forced_recovery_next_reset");
    // Firmware intentionally consumes no reset actions in these register
    // isolation experiments, including supported 1/2 counterparts.
    data = '{OCP_DR_RESET_DEVICE,OCP_DR_FORCED_NONE,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"device_reset_selector");
    // Exactly one of the 32 advertisements enables all five reset features.
    // All retention/RTC checks for this real USB-set request have retired;
    // no reset consumer runs in this profile. Allow the MCU to acknowledge it.
    if (all_reset_features)
      ocp_do_check_parameter_service(4);
    data = '{OCP_DR_RESET_MANAGEMENT,OCP_DR_FORCED_NONE,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"management_reset_selector");
    reserved = 8'($urandom_range(255,OCP_DR_RESET_MANAGEMENT+1));
    if (all_reset_features)
      reserved = usb_ocp_unsupported_parameter_model::RESERVED_RESET_PARTIAL_ACK_SELECTOR;
    data = '{reserved,OCP_DR_FORCED_NONE,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"reserved_reset_selector");
    if (all_reset_features)
      ocp_do_check_parameter_service(usb_ocp_unsupported_parameter_model::RESET_PARTIAL_ACK_SERVICE);
    reserved = 8'($urandom_range(253,OCP_DR_FORCED_NONE+1));
    if (reserved >= OCP_DR_FLASHLESS) reserved += 2;
    data = '{OCP_DR_RESET_NONE,reserved,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"reserved_forced_recovery");
    data = '{OCP_DR_RESET_NONE,OCP_DR_FORCED_NONE,
      8'($urandom_range(255,OCP_DR_MASTERING_ENABLED+1))};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"reserved_mastering");
    data = '{OCP_DR_RESET_NONE,OCP_DR_FORCED_NONE,OCP_DR_MASTERING_DISABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"inert_reset_mastering_disabled");
    data = '{OCP_DR_RESET_NONE,OCP_DR_FORCED_NONE,OCP_DR_MASTERING_ENABLED};
    ocp_do_check_parameter_case(received_caps,OCP_CMD_DEVICE_RESET,data,"inert_reset_mastering_enabled");
  endtask

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    bytes_t initial_caps;
    bytes_t received_caps;
    logic [15:0] features;
    logic [4:0] permutation;
    logic [4:0] combination;
    initial_caps = data;
    if (data.size() != OCP_SPEC_LEN_PROT_CAP || data[OCP_OFF_PC_CMS_COUNT] == 0 ||
        !data[OCP_OFF_PC_AGENT_CAPS_LO][OCP_CAP_PUSH_C_IMAGE] ||
        !data[OCP_OFF_PC_AGENT_CAPS_HI][OCP_CAP_INDIRECT_FIFO-8])
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Inherited recovery hook needs a usable USB-discovered advertisement")
    // Seed retained RESET state from an explicit completed frontdoor write,
    // before any capability sample can reject the entire RESET command.
    ocp_do_check_parameter_service(3);
    parameter_model.sweeping = 1;
    // Enumerate reset-related combinations in randomized order, with random
    // counts and additional features. The host always rereads actual USB
    // bytes AFTER MCU frontdoor writes, never predicts from these intent bits.
    permutation = 5'($urandom_range(31,0));
    for (int unsigned i = 0; i < samples; i++) begin
      parameter_model.sample_id = i;
      combination = 5'(i) ^ permutation;
      features = 0;
      features[OCP_CAP_IDENTIFICATION] = 1;
      features[OCP_CAP_DEVICE_STATUS] = 1;
      features[OCP_CAP_FORCED_RECOVERY] = combination[0];
      features[OCP_CAP_MGMT_RESET] = combination[1];
      features[OCP_CAP_DEVICE_RESET] = combination[2];
      features[OCP_CAP_FLASHLESS_BOOT] = combination[3];
      features[OCP_CAP_INTERFACE_ISOLATION] = combination[4];
      features[OCP_CAP_LOCAL_C_IMAGE] = i < 2 ? 1'(i) : 1'($urandom_range(1,0));
      features[OCP_CAP_PUSH_C_IMAGE] = features[OCP_CAP_LOCAL_C_IMAGE] ? 1'($urandom_range(1,0)) : 1'b1;
      if (i == 1) features[OCP_CAP_PUSH_C_IMAGE] = 0;
      features[OCP_CAP_INDIRECT_CTRL] = features[OCP_CAP_PUSH_C_IMAGE] ? 1'b1 : 1'($urandom_range(1,0));
      features[OCP_CAP_INDIRECT_FIFO] = i < 2 ? 1'(i) : 1'($urandom_range(1,0));
      features[OCP_CAP_HW_STATUS] = 1'($urandom_range(1,0));
      features[OCP_CAP_VENDOR] = 1'($urandom_range(1,0));
      parameter_model.advertised_caps = features;
      case (i)
        0: parameter_model.advertised_count = 1;
        1: parameter_model.advertised_count = 255;
        default: parameter_model.advertised_count = 8'($urandom_range(255,1));
      endcase
      ocp_do_check_parameter_service(1);
      ocp_do_check_read(OCP_CMD_PROT_CAP,received_caps);
      ocp_poll_check_parameter_observation();
      ocp_do_check_parameter_sample(received_caps);
    end
    // Retained invalid controls are neutralized by firmware only after
    // commitment/retention/RTC checks. Restore the initial USB-confirmed
    // usable advertisement before inherited FIFO discovery and image flow.
    ocp_do_check_parameter_service(3);
    parameter_model.advertised_caps =
      {initial_caps[OCP_OFF_PC_AGENT_CAPS_HI],initial_caps[OCP_OFF_PC_AGENT_CAPS_LO]};
    parameter_model.advertised_count = initial_caps[OCP_OFF_PC_CMS_COUNT];
    parameter_model.restored = 1;
    ocp_do_check_parameter_service(1);
    ocp_do_check_read(OCP_CMD_PROT_CAP,received_caps);
    ocp_poll_check_parameter_observation();
    if (received_caps !== initial_caps)
      `uvm_fatal("OCP_PARAMETER_RESTORE", "Final USB discovery did not confirm complete initial usable advertisement")
    cms_count = received_caps[OCP_OFF_PC_CMS_COUNT];
    parameter_model.finished = 1;
    experiments_complete = 1;
  endtask

  virtual task ocp_do_check_host_completion();
    if (!experiments_complete || host_cases != parameter_model.cases ||
        host_positive != parameter_model.positive_cases ||
        host_parameter != parameter_model.parameter_cases ||
        host_command != parameter_model.command_cases)
      `uvm_fatal("OCP_PARAMETER_INCOMPLETE", "Host/model gates disagree or inherited recovery did not finish")
    parameter_model.ocp_check_complete();
    `uvm_info("OCP_PARAMETER_HOST_GATE", $sformatf(
      "host_cases=%0d positive00=%0d parameter02=%0d command01=%0d full randomized image recovery completed",
      host_cases,host_positive,host_parameter,host_command),UVM_LOW)
  endtask
endclass
