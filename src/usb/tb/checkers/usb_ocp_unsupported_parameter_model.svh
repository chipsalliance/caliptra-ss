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

class usb_ocp_unsupported_parameter_model extends uvm_object;
  `uvm_object_utils(usb_ocp_unsupported_parameter_model)
  typedef logic [7:0] bytes_t[$];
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
  localparam logic [7:0] RESERVED_RESET_PARTIAL_ACK_SELECTOR = 8'ha5;
  localparam int unsigned RESET_PARTIAL_ACK_SERVICE = 5;
  bytes_t capabilities;
  bytes_t payload;
  logic [7:0] setup[8];
  logic [6:0] address;
  int unsigned epoch;
  int unsigned generation;
  longint unsigned floor;
  longint unsigned setup_order;
  longint unsigned terminal_order;
  int unsigned native_instance;
  logic [7:0] expected_error;
  logic [OCP_SPEC_LEN_DEVICE_RESET*8-1:0] device_reset_expected;
  logic [OCP_SPEC_LEN_DEVICE_RESET*8-1:0] reset_case_expected;
  bit device_reset_initialized;
  longint unsigned device_reset_seed_order;
  bit command_data_accepted;
  bit command_data_reported;
  int unsigned command_data_bytes;
  string case_name;
  int unsigned sample_id;
  bit sweeping;
  bit case_open;
  bit setup_seen;
  bit committed;
  bit stall_seen;
  bit status_seen;
  bit native_checked;
  bit finished;
  bit restored;
  int unsigned status_reads;
  int unsigned status_native;
  int unsigned clear_generation;
  int unsigned clear_services;
  bit clear_native;
  bit ordinary_status;
  bit ordinary_native;
  int unsigned snapshot_round;
  int unsigned scalar_reads;
  int unsigned ext_reads;
  logic [31:0] first_ext;
  logic [31:0] retained_status;
  logic [31:0] cap_words[4];
  bit cap_written[4];
  longint unsigned cap_order;
  longint unsigned capability_order;
  int unsigned capability_reads;
  int unsigned sampled_reads;
  int unsigned cases;
  int unsigned positive_cases;
  int unsigned parameter_cases;
  int unsigned command_cases;
  int unsigned parameter_stalls;
  int unsigned command_stalls;
  int unsigned native_retirements;
  int unsigned missing_stalls;
  int unsigned errors;
  int unsigned predictions[string][OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER+1];
  int unsigned feature_samples[OCP_CAP_INDIRECT_FIFO+1][2];
  int unsigned count_edges[2];
  // Mailbox coordinates frontdoor operations only. Actual AXI completions
  // and USB bytes, not these flags/intent values, supply checker evidence.
  int unsigned service_operation;
  bit service_requested;
  bit service_complete;
  logic [15:0] advertised_caps;
  logic [7:0] advertised_count;

  function new(string name = "usb_ocp_unsupported_parameter_model");
    super.new(name);
    sample_id = 0;
    capability_reads = 0;
    sampled_reads = 0;
    cap_order = 0;
    capability_order = 0;
    cases = 0;
    positive_cases = 0;
    parameter_cases = 0;
    command_cases = 0;
    parameter_stalls = 0;
    command_stalls = 0;
    native_retirements = 0;
    missing_stalls = 0;
    errors = 0;
    feature_samples = '{default:'{default:0}};
    count_edges = '{default:0};
    service_operation = 0;
  endfunction

  function string ocp_prepare_marker();
    return $sformatf(
      "owner=usb_ocp_unsupported_parameter_test stage=2 sample=%0d case=%s addr=%0d epoch=%0d generation=%0d caps=%p payload=%p expected_error=%02h",
      sample_id,case_name,address,epoch,generation,capabilities,payload,expected_error);
  endfunction

  function void ocp_check_failure(string id, string detail);
    errors++;
    `uvm_error(id,{ocp_prepare_marker()," ",detail})
  endfunction

  // OCP 1.1 9.2 PROT_CAP/RESET/RECOVERY_CTRL. These bit positions and
  // encodings are protocol definitions, not design parameters or RDL resets.
  function logic [7:0] ocp_predict_error(logic [7:0] command, bytes_t data);
    logic [15:0] caps;
    bit unsupported;
    if (capabilities.size() != OCP_SPEC_LEN_PROT_CAP ||
        data.size() != (command == OCP_CMD_DEVICE_RESET ?
          OCP_SPEC_LEN_DEVICE_RESET : OCP_SPEC_LEN_RECOVERY_CTRL))
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Prediction requires received PROT_CAP and three scalar bytes")
    foreach (data[i])
      if ($isunknown(data[i]))
        `uvm_fatal("OCP_PARAMETER_PREREQ", "Scalar prediction cannot classify unknown payload bytes")
    caps = {capabilities[OCP_OFF_PC_AGENT_CAPS_HI],capabilities[OCP_OFF_PC_AGENT_CAPS_LO]};
    if (command == OCP_CMD_DEVICE_RESET) begin
      if (!(caps[OCP_CAP_FORCED_RECOVERY] || caps[OCP_CAP_MGMT_RESET] ||
            caps[OCP_CAP_DEVICE_RESET] || caps[OCP_CAP_FLASHLESS_BOOT] ||
            caps[OCP_CAP_INTERFACE_ISOLATION]))
        return OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND;
      unsupported = !(data[OCP_OFF_DR_RESET_CONTROL] inside
          {OCP_DR_RESET_NONE,OCP_DR_RESET_DEVICE,OCP_DR_RESET_MANAGEMENT}) ||
        (data[OCP_OFF_DR_RESET_CONTROL] == OCP_DR_RESET_DEVICE && !caps[OCP_CAP_DEVICE_RESET]) ||
        (data[OCP_OFF_DR_RESET_CONTROL] == OCP_DR_RESET_MANAGEMENT && !caps[OCP_CAP_MGMT_RESET]) ||
        !(data[OCP_OFF_DR_FORCED_RECOV] inside
          {OCP_DR_FORCED_NONE,OCP_DR_FLASHLESS,OCP_DR_FORCED_RECOVERY}) ||
        (data[OCP_OFF_DR_FORCED_RECOV] == OCP_DR_FLASHLESS && !caps[OCP_CAP_FLASHLESS_BOOT]) ||
        (data[OCP_OFF_DR_FORCED_RECOV] == OCP_DR_FORCED_RECOVERY && !caps[OCP_CAP_FORCED_RECOVERY]) ||
        !(data[OCP_OFF_DR_IFACE_CONTROL] inside {OCP_DR_MASTERING_DISABLED,OCP_DR_MASTERING_ENABLED}) ||
        (data[OCP_OFF_DR_IFACE_CONTROL] == OCP_DR_MASTERING_ENABLED &&
         !caps[OCP_CAP_INTERFACE_ISOLATION]);
    end else if (command == OCP_CMD_RECOVERY_CTRL) begin
      unsupported =
        (data[OCP_OFF_RC_IMG_SEL] == OCP_RC_IMAGE_SEL_CMS &&
         data[OCP_OFF_RC_CMS] >= capabilities[OCP_OFF_PC_CMS_COUNT]) ||
        !(data[OCP_OFF_RC_IMG_SEL] inside
          {OCP_RC_IMAGE_SEL_NONE,OCP_RC_IMAGE_SEL_CMS,OCP_RC_IMAGE_SEL_LOCAL}) ||
        (data[OCP_OFF_RC_IMG_SEL] == OCP_RC_IMAGE_SEL_LOCAL && !caps[OCP_CAP_LOCAL_C_IMAGE]) ||
        !(data[OCP_OFF_RC_ACTIVATE] inside {OCP_RC_NO_ACTIVATE_CODE,OCP_RC_ACTIVATE_CODE});
    end else
      `uvm_fatal("OCP_PARAMETER_OWNER", "Scalar owner cannot register another command")
    return unsupported ? OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER : OCP_PROTOCOL_ERROR_NONE;
  endfunction

  function void ocp_check_capabilities(bytes_t data, longint unsigned order);
    logic [15:0] caps;
    if (case_open || data.size() != OCP_SPEC_LEN_PROT_CAP)
      `uvm_fatal("OCP_PARAMETER_CAP", "Capability sample overlaps a case or has wrong length")
    foreach (data[i]) begin
      if ($isunknown(data[i]) || !cap_written[i/4] ||
          data[i] !== cap_words[i/4][(i%4)*8+:8])
        `uvm_fatal("OCP_PARAMETER_CAP", $sformatf(
          "USB PROT_CAP byte=%0d actual=%02h lacks matching completed AXI advertisement",i,data[i]))
    end
    caps = {data[OCP_OFF_PC_AGENT_CAPS_HI],data[OCP_OFF_PC_AGENT_CAPS_LO]};
    if (data[OCP_OFF_PC_MAGIC_START+0] !== OCP_SPEC_PROT_CAP_MAGIC[0] ||
        data[OCP_OFF_PC_MAGIC_START+1] !== OCP_SPEC_PROT_CAP_MAGIC[1] ||
        data[OCP_OFF_PC_MAGIC_START+2] !== OCP_SPEC_PROT_CAP_MAGIC[2] ||
        data[OCP_OFF_PC_MAGIC_START+3] !== OCP_SPEC_PROT_CAP_MAGIC[3] ||
        data[OCP_OFF_PC_MAGIC_START+4] !== OCP_SPEC_PROT_CAP_MAGIC[4] ||
        data[OCP_OFF_PC_MAGIC_START+5] !== OCP_SPEC_PROT_CAP_MAGIC[5] ||
        data[OCP_OFF_PC_MAGIC_START+6] !== OCP_SPEC_PROT_CAP_MAGIC[6] ||
        data[OCP_OFF_PC_MAGIC_END] !== OCP_SPEC_PROT_CAP_MAGIC[7] ||
        data[OCP_OFF_PC_VERSION_MAJOR] !== OCP_SPEC_VERSION_MAJOR ||
        data[OCP_OFF_PC_VERSION_MINOR] !== OCP_SPEC_VERSION_MINOR ||
        (caps & OCP_CAP_RESERVED_MASK) !== 0 ||
        !caps[OCP_CAP_IDENTIFICATION] || !caps[OCP_CAP_DEVICE_STATUS] ||
        !(caps[OCP_CAP_LOCAL_C_IMAGE] || caps[OCP_CAP_PUSH_C_IMAGE]) ||
        (caps[OCP_CAP_PUSH_C_IMAGE] && !caps[OCP_CAP_INDIRECT_CTRL]) ||
        data[OCP_OFF_PC_CMS_COUNT] == 0 ||
        order <= cap_order)
      `uvm_fatal("OCP_PARAMETER_CAP", "Invalid OCP 1.1 9.2 advertisement or unordered discovery")
    if ((!sweeping || restored) && (!caps[OCP_CAP_PUSH_C_IMAGE] || !caps[OCP_CAP_INDIRECT_FIFO]))
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Initial/restored advertisement must support inherited PUSH/FIFO recovery")
    capabilities = data;
    capability_order = order;
    capability_reads++;
    if (sweeping && !restored) begin
      sampled_reads++;
      for (int i = 0; i <= OCP_CAP_INDIRECT_FIFO; i++) feature_samples[i][caps[i]]++;
      if (data[OCP_OFF_PC_CMS_COUNT] == 1) count_edges[0]++;
      if (data[OCP_OFF_PC_CMS_COUNT] == 255) count_edges[1]++;
    end
    `uvm_info("OCP_PARAMETER_CAP", $sformatf(
      "owner=usb_ocp_unsupported_parameter_test stage=2 sample=%0d restored=%0b USB_PROT_CAP=%p order=%0d",
      sample_id,restored,data,order),UVM_LOW)
  endfunction

  function void ocp_configure_case(logic [6:0] addr, logic [7:0] iface,
      int unsigned current_epoch, int unsigned next_generation,
      longint unsigned order_floor, logic [7:0] command,
      bytes_t data, string label);
    if (!sweeping || case_open || finished || capability_order >= order_floor)
      `uvm_fatal("OCP_PARAMETER_OWNER", "Case lacks a retired USB capability sample or overlaps another case")
    address = addr;
    epoch = current_epoch;
    generation = next_generation;
    floor = order_floor;
    payload = data;
    expected_error = ocp_predict_error(command,data);
    if (!device_reset_initialized || device_reset_seed_order >= order_floor)
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Scalar sweep lacks prior completed frontdoor RESET initialization")
    reset_case_expected = device_reset_expected;
    case_name = label;
    setup = '{8'h21,OCP_BREQUEST_XFER,command,0,iface,0,
      8'(command == OCP_CMD_DEVICE_RESET ? OCP_SPEC_LEN_DEVICE_RESET : OCP_SPEC_LEN_RECOVERY_CTRL),0};
    case_open = 1;
    setup_seen = 0;
    committed = 0;
    stall_seen = 0;
    status_seen = 0;
    native_checked = 0;
    command_data_accepted = 0;
    command_data_reported = 0;
    command_data_bytes = 0;
    status_reads = 0;
    status_native = 0;
    clear_generation = 0;
    clear_services = 0;
    clear_native = 0;
    ordinary_status = 0;
    ordinary_native = 0;
    snapshot_round = 0;
    scalar_reads = 0;
    ext_reads = 0;
    if (!predictions.exists(label)) predictions[label] = '{default:0};
    predictions[label][expected_error]++;
    cases++;
    case (expected_error)
      OCP_PROTOCOL_ERROR_NONE: positive_cases++;
      OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND: command_cases++;
      OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER: parameter_cases++;
    endcase
    `uvm_info("OCP_PARAMETER_CASE",ocp_prepare_marker(),UVM_LOW)
  endfunction

  function bit ocp_check_owner(int device, usb_ocp_base_control c);
    return case_open && device == 1 && c != null && c.address === address &&
      c.epoch == epoch && c.generation == generation && c.setup === setup;
  endfunction

  function void ocp_capture_setup(int device, usb_ocp_base_control c);
    logic [7:0] expected_clear_setup[8] =
      '{8'h02,8'h01,8'h00,8'h00,8'h00,8'h00,8'h00,8'h00};
    if (!case_open || device != 1) return;
    if (!setup_seen) begin
      if (!ocp_check_owner(device,c) || c.status_setup_order < floor)
        `uvm_fatal("OCP_PARAMETER_OWNER", "Accepted SETUP differs from exact registered scalar owner")
      setup_seen = 1;
      setup_order = c.status_setup_order;
    end else if (c.setup[0] === 8'h02 && c.setup[1] === svt_usb_types::CLEAR_FEATURE) begin
      if (!native_checked || snapshot_round != 1 || clear_generation != 0 ||
          c.address !== address || c.epoch != epoch || c.generation != generation+1 ||
          c.setup !== expected_clear_setup)
        `uvm_fatal("OCP_PARAMETER_RECOVERY", "CLEAR_FEATURE precedes independent scalar/error-retention snapshot")
      clear_generation = c.generation;
    end
  endfunction

  function void ocp_capture_out(int device, usb_ocp_base_control c);
    if (!ocp_check_owner(device,c)) return;
    // Called only for fresh ACK/NYET-qualified OUT DATA, including a ZLP.
    // Defer reporting until real terminal wire/native reconciliation.
    if (expected_error === OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND) begin
      command_data_accepted = 1;
      command_data_bytes = c.data.size();
    end
  endfunction

  function bit ocp_capture_commit(int device, usb_ocp_base_control c);
    if (!ocp_check_owner(device,c)) return 0;
    if (!setup_seen || committed || c.data !== payload)
      `uvm_fatal("OCP_PARAMETER_COMMIT", "Full accepted scalar DATA is duplicate or differs from registered bytes")
    committed = 1;
    if (c.setup[2] === OCP_CMD_DEVICE_RESET &&
        expected_error !== OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND) begin
      // Supported-command parameter02 still commits the complete payload.
      // USB acceptance, never scalar readback, advances the retained state.
      device_reset_expected = {c.data[OCP_OFF_DR_IFACE_CONTROL],
        c.data[OCP_OFF_DR_FORCED_RECOV],c.data[OCP_OFF_DR_RESET_CONTROL]};
      reset_case_expected = device_reset_expected;
    end
    return 1;
  endfunction

  function void ocp_check_command_data();
    if (expected_error !== OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND ||
        !command_data_accepted || command_data_reported) return;
    if (!native_checked)
      `uvm_fatal("OCP_PARAMETER_NATIVE", "Command DATA violation lacks real terminal wire/native completion")
    command_data_reported = 1;
    ocp_check_failure("OCP_PARAMETER_COMMAND_DATA", $sformatf(
      "unsupported command accepted DATA bytes=%0d retained_RESET=%06h wire_STALL=%0b; real wire/native completion established; no command01 STALL coverage credit",
      command_data_bytes,reset_case_expected,stall_seen));
  endfunction

  function bit ocp_check_stall(int device, usb_ocp_base_control c,
      usb_ocp_event token, usb_ocp_event item, usb_ocp_event candidate);
    if (!ocp_check_owner(device,c)) return 0;
    if (expected_error == OCP_PROTOCOL_ERROR_NONE || !setup_seen || !c.active || c.status_acked ||
        stall_seen || item.host_tx !== 0 || item.packet_valid !== 1 ||
        token.endpoint !== 0 || token.address !== address ||
        token.order <= setup_order || item.order <= token.order)
      `uvm_fatal("OCP_PARAMETER_STAGE", {ocp_prepare_marker()," illegal/positive-case STALL"})
    // Parameter errors MUST commit all three bytes and reject IN STATUS.
    // OCP 1.1 9.1 distinguishes whole-command01 from parameter02.
    // Only command rejection without DATA acceptance earns command01 credit.
    // Reconcile a late STATUS STALL only to report its real failure,
    // never to award coverage.
    if (expected_error == OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER &&
        (token.pid != svt_usb_packet::IN || !committed || c.data !== payload))
      `uvm_fatal("OCP_PARAMETER_STAGE", {ocp_prepare_marker()," parameter error rejected DATA instead of STATUS"})
    if (expected_error == OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND &&
        !((token.pid == svt_usb_packet::IN && committed) ||
          (token.pid inside {svt_usb_packet::OUT,svt_usb_packet::PING} &&
           c.data.size() < OCP_SPEC_LEN_DEVICE_RESET &&
           (token.pid == svt_usb_packet::PING ||
            (candidate != null && candidate.host_tx === 1 && candidate.packet_valid === 1 &&
             candidate.pid inside {svt_usb_packet::DATA0,svt_usb_packet::DATA1})))))
      `uvm_fatal("OCP_PARAMETER_STAGE", "Unsupported-command STALL lacks legal DATA/STATUS transaction")
    stall_seen = 1;
    terminal_order = item.order;
    if (expected_error == OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER) parameter_stalls++;
    else if (!command_data_accepted) command_stalls++;
    `uvm_info("OCP_PARAMETER_STALL", $sformatf(
      "%s actual_stage=%s token=%s accepted_bytes=%0d",
      ocp_prepare_marker(),committed ? "STATUS" : "DATA",
      token.pid.name(),c.data.size()),UVM_LOW)
    return 1;
  endfunction

  function bit ocp_check_terminal_transfer(usb_ocp_event item, usb_ocp_base_control c);
    logic [`SVT_USB_RESULTS_STATUS_SIZE-1:0] allowed;
    if (!ocp_check_owner(1,c) || item.address !== address || item.setup !== setup)
      return 0;
    if (item.transfer_ok === 1 && item.results[4] === 0) return 0;
    allowed = 0;
    allowed[4] = 1;
    allowed[5] = 1;
    if (!stall_seen || native_checked || !c.active || c.status_acked ||
        item.endpoint !== 0 || item.transfer_start_order < floor ||
        item.transfer_start_order >= setup_order || item.order <= terminal_order ||
        item.native_aborted !== 1 || item.transfer_ok !== 0 || item.results[4] !== 1 ||
        (item.results & ~allowed) !== 0 ||
        item.bytes.size() < c.data.size() || item.bytes.size() > payload.size())
      `uvm_fatal("OCP_PARAMETER_NATIVE", {ocp_prepare_marker()," terminal STALL lacks exact ordered native retirement"})
    foreach (c.data[i])
      if (item.bytes[i] !== c.data[i])
        `uvm_fatal("OCP_PARAMETER_NATIVE", "Native bytes differ from canonical ACK-qualified prefix")
    native_checked = 1;
    native_instance = item.vendor_instance;
    native_retirements++;
    ocp_check_command_data();
    `uvm_info("OCP_PARAMETER_NATIVE", $sformatf(
      "%s SETUP_order=%0d terminal_order=%0d native_order=%0d serial=%0d instance=%0d wire_STALL=1",
      ocp_prepare_marker(),setup_order,terminal_order,item.order,
      item.transfer_serial,item.vendor_instance),UVM_LOW)
    return 1;
  endfunction

  function void ocp_capture_control(int device, usb_ocp_base_control c);
    logic [7:0] expected_configuration_setup[8] =
      '{8'h80,8'h08,8'h00,8'h00,8'h00,8'h00,8'h01,8'h00};
    if (ocp_check_owner(device,c)) begin
      if (!committed || c.data !== payload || stall_seen)
        `uvm_fatal("OCP_PARAMETER_NATIVE", "Successful STATUS lacks complete canonical scalar acceptance")
      status_seen = 1;
      terminal_order = c.status_complete_order;
    end
    if (case_open && device == 1 && clear_generation != 0 &&
        c.generation == clear_generation+1) begin
      if (c.address !== address || c.epoch != epoch || !clear_native ||
          c.setup !== expected_configuration_setup ||
          c.data.size() != 1 || c.data[0] !== c.configuration)
        `uvm_fatal("OCP_PARAMETER_RECOVERY", "Ordinary SETUP failed independently checked configuration recovery")
      ordinary_status = 1;
    end
  endfunction

  function void ocp_capture_crosscheck(int device, usb_ocp_base_control c,
      usb_ocp_event item);
    if (!case_open || device != 1) return;
    if (ocp_check_owner(device,c)) begin
      if (!status_seen || native_checked || item.order <= terminal_order ||
          item.endpoint !== 0 || item.transfer_start_order < floor ||
          item.transfer_start_order >= setup_order || item.native_aborted !== 0)
        `uvm_fatal("OCP_PARAMETER_NATIVE", "Successful native end lacks unique wire STATUS")
      native_checked = 1;
      native_instance = item.vendor_instance;
      native_retirements++;
      ocp_check_command_data();
      if (expected_error != OCP_PROTOCOL_ERROR_NONE) begin
        missing_stalls++;
        ocp_check_failure("OCP_PARAMETER_MISSING_STATUS_STALL",
          $sformatf(
            "actual=successful_STATUS_ACK SETUP_order=%0d STATUS_order=%0d native_order=%0d serial=%0d; real wire/native completion established; expected STALL and OCP error",
            setup_order,terminal_order,item.order,item.transfer_serial));
      end
    end else if (c.generation == clear_generation && clear_generation != 0)
      clear_native = 1;
    else if (clear_generation != 0 && c.generation == clear_generation+1) begin
      if (!ordinary_status || ordinary_native)
        `uvm_fatal("OCP_PARAMETER_RECOVERY", "Ordinary SETUP native end lacks unique wire completion")
      ordinary_native = 1;
    end else if (c.setup[0] === 8'ha1 && c.setup[2] === OCP_CMD_DEVICE_STATUS)
      status_native++;
  endfunction

  function void ocp_check_host_result(usb_ocp_event item);
    if (!native_checked || item.vendor_instance != native_instance ||
        item.address !== address || item.setup !== setup ||
        !((stall_seen && item.native_aborted === 1 && item.transfer_ok === 0 &&
           item.results[4] === 1) ||
          (status_seen && item.transfer_ok === 1 && item.results[4] === 0)))
      `uvm_fatal("OCP_PARAMETER_NATIVE", "Host consumed an unowned/unretired scalar completion")
  endfunction

  function bit ocp_check_status_owned(usb_ocp_base_control c);
    return case_open && native_checked && c.address === address && c.epoch == epoch;
  endfunction

  function void ocp_check_status(usb_ocp_base_control c);
    logic [7:0] expected;
    if (snapshot_round != 2 || !clear_native || !ordinary_native || clear_services != 1 ||
        status_reads >= 2 || c.generation != clear_generation+2+status_reads ||
        c.data.size() != OCP_SPEC_MIN_LEN_DEVICE_STATUS)
      `uvm_fatal("OCP_PARAMETER_RTC_ORDER", "USB error-clear read precedes scalar/EXT/ordinary SETUP recovery")
    expected = status_reads == 0 ? expected_error : OCP_PROTOCOL_ERROR_NONE;
    if (c.data[OCP_OFF_DS_PROT_ERROR] !== expected)
      ocp_check_failure(status_reads == 0 ?
        (expected_error == OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND ?
          "OCP_PARAMETER_COMMAND01" : "OCP_PARAMETER_ERROR02") :
        "OCP_PARAMETER_RTC",
        $sformatf("USB_DEVICE_STATUS read=%0d actual=%02h expected=%02h",
          status_reads+1,c.data[OCP_OFF_DS_PROT_ERROR],expected));
    status_reads++;
  endfunction

  function void ocp_capture_axi(usb_ocp_event item, string reg_name);
    int index;
    logic [31:0] word;
    logic [7:0] expected;
    int scalar_byte0;
    int scalar_byte1;
    int scalar_byte2;
    logic [OCP_SPEC_LEN_RECOVERY_CTRL*8-1:0] scalar_expected;
    if (item.manager != 0 ||
        !(reg_name inside {"PROT_CAP_0","PROT_CAP_1","PROT_CAP_2","PROT_CAP_3",
          "DEVICE_STATUS_0","RECOVERY_CTRL","DEVICE_RESET"})) return;
    if (item.response_ok !== 1 || item.bytes.size() != 4)
      `uvm_fatal("OCP_PARAMETER_AXI", "Scalar/capability evidence requires a successful AXI DWORD")
    word = {item.bytes[3],item.bytes[2],item.bytes[1],item.bytes[0]};
    if ($isunknown(word))
      `uvm_fatal("OCP_PARAMETER_AXI", "Unknown scalar/capability frontdoor value")
    if (reg_name == "DEVICE_RESET" && item.write_access) begin
      if (case_open)
        `uvm_fatal("OCP_PARAMETER_OWNER", "Firmware RESET write overlaps retained-state scalar checks")
      if (item.strobes.size() != 4)
        `uvm_fatal("OCP_PARAMETER_PREREQ", "RESET write lacks DWORD strobes")
      foreach (item.strobes[i])
        if (item.strobes[i] !== 1)
          `uvm_fatal("OCP_PARAMETER_PREREQ", "RESET neutralization requires all DWORD byte lanes")
      if (!device_reset_initialized) begin
        // The operation selector persists until ordered observations drain;
        // service_requested may already be cleared by the MCU at delivery.
        if (sweeping || finished || service_operation != 3 ||
            word !== OCP_EXT_RESET_W1C)
          `uvm_fatal("OCP_PARAMETER_PREREQ", "RESET baseline requires explicit full W1C and zero RW neighbors")
        device_reset_seed_order = item.order;
        device_reset_initialized = 1;
      end
      // FF in the request byte establishes known zero even from unknown prior
      // storage. USB DATA uses replacement in ocp_capture_commit instead.
      device_reset_expected = ocp_ext_scalar_next(device_reset_expected,
        word[23:0],OCP_EXT_RESET_W1C[23:0],3'b111);
    end else if (reg_name == "DEVICE_RESET" && !case_open &&
                 device_reset_initialized && word[23:0] !== device_reset_expected) begin
      `uvm_fatal("OCP_PARAMETER_PREREQ", "RESET readback differs from EXT W1C prediction")
    end
    if ($sscanf(reg_name,"PROT_CAP_%d",index) == 1) begin
      if (index < 0 || index > 3)
        `uvm_fatal("OCP_PARAMETER_CAP", "Invalid completed capability access")
      if (item.write_access) begin
        if (item.strobes.size() != 4)
          `uvm_fatal("OCP_PARAMETER_CAP", "Capability write lacks DWORD strobes")
        foreach (item.strobes[i])
          if (item.strobes[i] !== 1)
            `uvm_fatal("OCP_PARAMETER_CAP", "Capability write requires all byte lanes")
        cap_order = item.order;
      end
      // Immutable magic is independently read; writable advertisement
      // fields require actual completed programming, not intent/readback.
      if (item.write_access || index < 2) begin
        cap_words[index] = word;
        cap_written[index] = 1;
      end
    end
    if (!case_open || !native_checked || item.write_access) return;
    if (reg_name inside {"RECOVERY_CTRL","DEVICE_RESET"} &&
        reg_name == (setup[2] == OCP_CMD_RECOVERY_CTRL ? "RECOVERY_CTRL" : "DEVICE_RESET")) begin
      scalar_byte0 = setup[2] == OCP_CMD_RECOVERY_CTRL ? OCP_OFF_RC_CMS : OCP_OFF_DR_RESET_CONTROL;
      scalar_byte1 = setup[2] == OCP_CMD_RECOVERY_CTRL ? OCP_OFF_RC_IMG_SEL : OCP_OFF_DR_FORCED_RECOV;
      scalar_byte2 = setup[2] == OCP_CMD_RECOVERY_CTRL ? OCP_OFF_RC_ACTIVATE : OCP_OFF_DR_IFACE_CONTROL;
      scalar_expected = setup[2] === OCP_CMD_DEVICE_RESET ? reset_case_expected :
        {payload[scalar_byte2],payload[scalar_byte1],payload[scalar_byte0]};
      if (word[OCP_SPEC_LEN_RECOVERY_CTRL*8-1:0] !== scalar_expected)
        ocp_check_failure("OCP_PARAMETER_COMMIT", $sformatf(
          "AXI %s complete scalar actual=%06h expected=%02h%02h%02h before/after recovery",
          reg_name,word[OCP_SPEC_LEN_RECOVERY_CTRL*8-1:0],
          scalar_expected[scalar_byte2*8+:8],scalar_expected[scalar_byte1*8+:8],
          scalar_expected[scalar_byte0*8+:8]));
      scalar_reads++;
    end
    if (reg_name == "DEVICE_STATUS_0") begin
      expected = status_reads == 0 ? expected_error : OCP_PROTOCOL_ERROR_NONE;
      if (word[OCP_OFF_DS_PROT_ERROR*8+:8] !== expected)
        ocp_check_failure("OCP_PARAMETER_EXT_ERROR", $sformatf(
          "non-destructive EXT round=%0d read=%0d actual=%02h expected=%02h",
          snapshot_round,ext_reads,word[OCP_OFF_DS_PROT_ERROR*8+:8],expected));
      if (snapshot_round == 0 && ext_reads == 0)
        retained_status = word & ~(32'hff << (OCP_OFF_DS_PROT_ERROR*8));
      else if ((word & ~(32'hff << (OCP_OFF_DS_PROT_ERROR*8))) !== retained_status)
        ocp_check_failure("OCP_PARAMETER_EXT_RETENTION",
          "Recovery/clear changed non-protocol-error DEVICE_STATUS fields");
      if (ext_reads == 0) first_ext = word;
      else if (word !== first_ext)
        ocp_check_failure("OCP_PARAMETER_EXT_RETENTION", "Repeated EXT reads changed complete DEVICE_STATUS word");
      ext_reads++;
    end
  endfunction

  function void ocp_check_snapshot();
    if (!case_open || !native_checked || scalar_reads != 2 || ext_reads != 2)
      `uvm_fatal("OCP_PARAMETER_SNAPSHOT", "Snapshot lacks two scalar and two independent non-destructive EXT completions")
    if ((snapshot_round == 1 && !ordinary_native) ||
        (snapshot_round == 2 && status_native != 2) || snapshot_round >= 3)
      `uvm_fatal("OCP_PARAMETER_SNAPSHOT", "Snapshot precedes ordinary SETUP/RTC native retirement or is duplicate")
    snapshot_round++;
    scalar_reads = 0;
    ext_reads = 0;
  endfunction

  function void ocp_check_case_complete();
    if (expected_error === OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND &&
        (device_reset_expected !== reset_case_expected ||
         (command_data_accepted && !command_data_reported)))
      `uvm_fatal("OCP_PARAMETER_OWNER", "Command01 changed frozen RESET expectation or hid accepted DATA")
    if (!native_checked || (!committed && expected_error != OCP_PROTOCOL_ERROR_UNSUPPORTED_COMMAND) ||
        snapshot_round != 3 || status_reads != 2 || status_native != 2 ||
        !clear_native || !ordinary_native || clear_services != 1)
      `uvm_fatal("OCP_PARAMETER_INCOMPLETE", {ocp_prepare_marker()," missing commit/native/EXT/RTC/SETUP obligations"})
    `uvm_info("OCP_PARAMETER_CASE_DONE", $sformatf(
      "%s accepted_all_DATA=%0b STATUS_STALL=%0b native=%0b snapshots=%0d RTC=%0d/%0d ordinary_SETUP_native=%0b accumulated_errors=%0d",
      ocp_prepare_marker(),committed,stall_seen,native_checked,snapshot_round,
      status_reads,status_native,ordinary_native,errors),UVM_LOW)
    case_open = 0;
  endfunction

  function void ocp_check_complete();
    if (!finished || !restored || !device_reset_initialized || case_open || service_requested ||
        sampled_reads != 32 || capability_reads < sampled_reads+2 ||
        native_retirements != cases || positive_cases == 0 ||
        parameter_cases == 0 || command_cases == 0 || count_edges[0] == 0 || count_edges[1] == 0)
      `uvm_fatal("OCP_PARAMETER_INCOMPLETE", "Stage-2 gate lacks sweep/command distinction/native retirement/restoration")
    foreach (feature_samples[i])
      if (i inside {OCP_CAP_FORCED_RECOVERY,OCP_CAP_MGMT_RESET,OCP_CAP_DEVICE_RESET,
          OCP_CAP_INTERFACE_ISOLATION,OCP_CAP_LOCAL_C_IMAGE,OCP_CAP_PUSH_C_IMAGE,
          OCP_CAP_FLASHLESS_BOOT,OCP_CAP_INDIRECT_FIFO} &&
          (feature_samples[i][0] == 0 || feature_samples[i][1] == 0))
        `uvm_fatal("OCP_PARAMETER_COVERAGE", $sformatf("Feature bit %0d lacks both advertised states",i))
    if (!predictions.exists("inert_unused_cms") ||
        !predictions.exists("local_unused_cms"))
      `uvm_fatal("OCP_PARAMETER_COVERAGE", "Unused-CMS NONE/LOCAL probes were not submitted")
    if (predictions["inert_unused_cms"][OCP_PROTOCOL_ERROR_NONE] < sampled_reads ||
        predictions["local_unused_cms"][OCP_PROTOCOL_ERROR_NONE] == 0 ||
        predictions["local_unused_cms"][OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER] == 0)
      `uvm_fatal("OCP_PARAMETER_COVERAGE", "Unused CMS lacks NONE success or both LOCAL capability outcomes")
    foreach (predictions[label]) begin
      if (label inside {"local_selection","flashless_next_reset",
          "forced_recovery_next_reset","device_reset_selector","management_reset_selector",
          "inert_reset_mastering_enabled"} &&
          (predictions[label][OCP_PROTOCOL_ERROR_NONE] == 0 ||
           predictions[label][OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER] == 0))
        `uvm_fatal("OCP_PARAMETER_COVERAGE", {label," lacks supported/unsupported-parameter counterparts"})
      if (label inside {"cms_first_invalid","cms_random_invalid","cms_max_invalid",
          "reserved_image_selection","reserved_activation","reserved_reset_selector",
          "reserved_forced_recovery","reserved_mastering"} &&
          predictions[label][OCP_PROTOCOL_ERROR_UNSUPPORTED_PARAMETER] == 0)
        `uvm_fatal("OCP_PARAMETER_COVERAGE", {label," lacks parameter02 coverage"})
    end
    foreach (predictions[label])
      `uvm_info("OCP_PARAMETER_COVERAGE", $sformatf(
        "case=%s predictions[00,01,02]=%p",label,predictions[label]),UVM_LOW)
    `uvm_info("OCP_PARAMETER_GATE", $sformatf(
      "samples=%0d cases=%0d positive=%0d parameter02=%0d command01=%0d parameter_STATUS_STALL=%0d command_STALL=%0d missing_STALL=%0d native=%0d features=%p errors=%0d strict_pass=%0b restored=%0b; inherited full image/DMA/activation/drain gate also required",
      sampled_reads,cases,positive_cases,parameter_cases,command_cases,
      parameter_stalls,command_stalls,missing_stalls,native_retirements,
      feature_samples,errors,errors == 0 && parameter_stalls == parameter_cases &&
      command_stalls == command_cases,restored),UVM_LOW)
    if (parameter_stalls != parameter_cases || command_stalls != command_cases || errors != 0)
      `uvm_error("OCP_PARAMETER_GATE", "Stage-2 strict acceptance failed; earlier exact-owner diagnostics identify DUT violations")
  endfunction
endclass
