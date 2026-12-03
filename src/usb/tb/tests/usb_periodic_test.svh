//********************************************************************************
// SPDX-License-Identifier: Apache-2.0
//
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
//********************************************************************************

// Selects legal periodic packet/service profiles without duplicating speed-specific tests.
class usb_periodic_test extends usb_base_test;
  `uvm_component_utils(usb_periodic_test)

  localparam int unsigned HS_ISO_MAX_PACKET_BYTES = 1024;
  // USB 2.0 5.6.4/5.11.3: reserve both directions within the 90% FS frame budget.
  localparam int unsigned FS_ISO_PAIRED_PACKET_BYTES = 512;
  usb_transfer_type_e periodic_type = USB_TRANSFER_TYPE_INTERRUPT;
  usb_length_policy length_policy;
  protected bit policy_requested;
  protected int unsigned length_samples = usb_length_policy::DEFAULT_SAMPLES;
  protected usb_length_policy::mode_e length_mode = usb_length_policy::PACKET_HYBRID;
  protected bit [1:0] direction_mask = 2'b11;
  protected int unsigned selected_mps;
  protected int unsigned transactions = 1;
  protected usb_length_policy::ledger_t policy_limits;

  // HS enumeration and four single-transaction periodic transfers.
  function new(string name = "usb_periodic_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 6ms;
  endfunction

  // Preserve the original four-packet budget unless the packet policy is enabled.
  virtual function time full_speed_timeout();
    if (length_policy != null) return policy_limits.scenario_timeout;
    return USB_FS_ENUMERATION_BUDGET +
      (periodic_type == USB_TRANSFER_TYPE_ISOCHRONOUS ?
       usb_init_host_seq::ALTERNATE_SELECTION_REQUEST_COUNT * USB_FS_CONTROL_TRANSFER_TIMEOUT : 0) +
      4 * USB_FS_PERIODIC_TRANSFER_TIMEOUT + USB_FS_FRAME_PERIOD;
  endfunction

  // Parse one policy and a strict finite even sample count before constructing any policy/native objects.
  function void parse_length_policy();
    uvm_cmdline_processor clp;
    string policy_args[$];
    string sample_args[$];
    bit valid_samples;

    policy_requested = 1'b0;
    length_samples = usb_length_policy::DEFAULT_SAMPLES;
    clp = uvm_cmdline_processor::get_inst();
    void'(clp.get_arg_matches("/^\\+usb_length_policy($|=)/", policy_args));
    void'(clp.get_arg_matches("/^\\+usb_length_samples($|=)/", sample_args));
    if (policy_args.size() > 1 || sample_args.size() > 1) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Duplicate usb_length_policy or usb_length_samples arguments")
      return;
    end
    if (policy_args.size() === 0) begin
      if (sample_args.size() != 0) `uvm_fatal("USB_LENGTH_POLICY", "usb_length_samples requires an enabled usb_length_policy")
      return;
    end
    case (policy_args[0])
      "+usb_length_policy=PACKET_HYBRID": length_mode = usb_length_policy::PACKET_HYBRID;
      "+usb_length_policy=STREAM_HYBRID": length_mode = usb_length_policy::STREAM_HYBRID;
      "+usb_length_policy=HB_CLEAN": length_mode = usb_length_policy::HB_CLEAN;
      "+usb_length_policy=CAPACITY_CLEAN_RANDOM": length_mode = usb_length_policy::CAPACITY_CLEAN_RANDOM;
      "+usb_length_policy=CAPACITY_OVERFLOW_RANDOM": length_mode = usb_length_policy::CAPACITY_OVERFLOW_RANDOM;
      "+usb_length_policy=STANDALONE_ZERO": begin length_mode = usb_length_policy::STANDALONE_ZERO; length_samples = 0; end
      default: begin `uvm_fatal("USB_LENGTH_POLICY", "Unsupported packet/stream/HB/zero/capacity length policy") return; end
    endcase
    policy_requested = 1'b1;
    if (sample_args.size() === 0) return;
    valid_samples = 1'b0;
    for (int unsigned count = 0; count <= usb_length_policy::MAX_SAMPLES; count += 2) begin
      if (sample_args[0] == $sformatf("+usb_length_samples=%0d", count)) begin
        length_samples = count;
        valid_samples = 1'b1;
        break;
      end
    end
    if (!valid_samples) `uvm_fatal("USB_LENGTH_POLICY", "usb_length_samples requires an exact even decimal value 0..32")
  endfunction

  // Strictly parse an optional profile selector before native environment construction.
  function string profile_option(string key, string fallback);
    string arguments[$];
    string prefix;
    uvm_cmdline_processor clp;

    clp = uvm_cmdline_processor::get_inst();
    void'(clp.get_arg_matches({"/^\\+", key, "($|=)/"}, arguments));
    if (arguments.size() === 0) return fallback;
    prefix = {"+", key, "="};
    if (!policy_requested || arguments.size() != 1 || arguments[0].len() <= prefix.len() ||
        arguments[0].substr(0, prefix.len()-1) != prefix) begin
      `uvm_fatal("USB_LENGTH_POLICY", {key, " requires one explicit value and an enabled length policy"})
      return fallback;
    end
    return arguments[0].substr(prefix.len(), arguments[0].len()-1);
  endfunction

  // Construct one legal fixed descriptor profile; FS1023 directions run in separate configurations.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    int unsigned mps;
    string mode = "INTERRUPT";
    usb_length_policy::profile_e profile;
    usb_length_policy::profile_t packet_profile;
    time enumeration_budget;
    int unsigned alternate_controls;
    usb_endpoint_cfg endpoint;
    string selection;

    cfg.periodic_observation_enabled = 1'b1;
    void'($value$plusargs("usb_periodic_type=%s", mode));
    case (mode)
      "INTERRUPT": periodic_type = USB_TRANSFER_TYPE_INTERRUPT;
      "ISO": periodic_type = USB_TRANSFER_TYPE_ISOCHRONOUS;
      default: `uvm_fatal("USB_PERIODIC_TEST", $sformatf("+usb_periodic_type must be INTERRUPT or ISO, not '%s'", mode))
    endcase
    parse_length_policy();
    // Keep the legacy defaults; opt-in profiles validate alternate/reservation requirements below.
    mps = periodic_type == USB_TRANSFER_TYPE_ISOCHRONOUS ?
          (cfg.speed == USB_SPEED_FULL ? FS_ISO_PAIRED_PACKET_BYTES : HS_ISO_MAX_PACKET_BYTES) : `SVT_USB_FS_INTR_MAX_PACKET_SIZE;
    selection = profile_option("usb_periodic_mps", "DEFAULT");
    case (selection)
      "DEFAULT": selected_mps = mps;
      "64": selected_mps = 64;
      "512": selected_mps = 512;
      "1023": selected_mps = 1023;
      "1024": selected_mps = 1024;
      default: `uvm_fatal("USB_LENGTH_POLICY", "Periodic MPS requires 64,512,1023 or1024;3072 is a service aggregate")
    endcase
    mps = selected_mps;
    selection = profile_option("usb_periodic_direction", "BOTH");
    case (selection)
      "BOTH": direction_mask = 2'b11;
      "IN": direction_mask = 2'b01;
      "OUT": direction_mask = 2'b10;
      default: `uvm_fatal("USB_LENGTH_POLICY", "Periodic direction requires IN,OUT or BOTH")
    endcase
    selection = profile_option("usb_periodic_transactions", "1");
    case (selection)
      "1": transactions = 1;
      "2": transactions = 2;
      "3": transactions = 3;
      default: `uvm_fatal("USB_LENGTH_POLICY", "Periodic transactions requires1,2 or3")
    endcase
    if (policy_requested) begin
      if (transactions > 1) begin
        if (!(cfg.speed === USB_SPEED_HIGH) || !(mps === 1024)) `uvm_fatal("USB_LENGTH_POLICY", "HB requires HS packet MPS1024")
        if (transactions === 3 && direction_mask === 2'b11)
          `uvm_fatal("USB_LENGTH_POLICY", "Paired3072 reservations exceed the80% HS budget;select IN and OUT in separate runs")
        if (periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS)
          profile = transactions === 2 ? usb_length_policy::HS2 : usb_length_policy::HS3;
        else profile = transactions === 2 ? usb_length_policy::HI2 : usb_length_policy::HI3;
      end else if (periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS) begin
        if (cfg.speed === USB_SPEED_FULL) begin
          if (!(mps inside {512,1023}) || (mps === 1023 && direction_mask === 2'b11))
            `uvm_fatal("USB_LENGTH_POLICY", "FS ISO admits paired512 or separate unidirectional1023 profiles")
          profile = mps === 1023 ? usb_length_policy::S1023F : usb_length_policy::S512F;
        end else profile = usb_length_policy::S1024H;
      end else begin
        if (cfg.speed === USB_SPEED_FULL) profile = usb_length_policy::I64F;
        else profile = mps === 1024 ? usb_length_policy::I1024H : usb_length_policy::I64H;
      end
      packet_profile = usb_length_policy::profile_definition(profile);
      if (!(cfg.speed === packet_profile.speed) || !(periodic_type === packet_profile.transfer_type) || !(mps === packet_profile.mps)) begin
        `uvm_fatal("USB_LENGTH_POLICY", "Selection does not match a supported fixed periodic profile")
      end
      enumeration_budget = cfg.speed === USB_SPEED_FULL ? USB_FS_ENUMERATION_BUDGET : 3ms;
      alternate_controls = periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS || mps > 64 ?
        usb_init_host_seq::ALTERNATE_SELECTION_REQUEST_COUNT : 0;
      length_policy = usb_length_policy::type_id::create("length_policy", this);
      length_policy.configure(profile, length_mode, length_samples,
                              enumeration_budget, alternate_controls, cfg.transfer_timeout, direction_mask);
      policy_limits = length_policy.get_ledger();
      test_timeout = policy_limits.scenario_timeout;
      `uvm_info("USB_PERIODIC_TEST", $sformatf("Packet policy ready: profile=%s N=%0d operations=%0d Q=%0d op_bound=%0t default_budget=%0t",
        profile.name(), length_samples, policy_limits.logical_operations, policy_limits.accesses_per_packet,
        policy_limits.operation_timeout, policy_limits.scenario_timeout), UVM_LOW)
    end
    cfg.endpoint_cfgs.delete();
    for (int direction = 0; direction < 2; direction++) begin
      if (!direction_mask[direction]) continue;
      endpoint = usb_endpoint_cfg::create_endpoint(direction === 0 ? "ep1_periodic_in" : "ep1_periodic_out", 1,
        direction === 0 ? USB_DIRECTION_IN : USB_DIRECTION_OUT, periodic_type, mps, 1, 1'b1, 0, transactions - 1);
      endpoint.aggregate_isoc_service = periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS && transactions > 1;
      void'(cfg.add_endpoint(endpoint));
    end
  endfunction

  // Select stimulus; reusable native/passive DUT checking and memory/IRQ checks remain enabled for every periodic scenario.
  task run_phase(uvm_phase phase);
    usb_periodic_seq sequence_handle;
    phase.raise_objection(this);
    `uvm_info("USB_PERIODIC_TEST", $sformatf("Starting %s %s scenario M=%0d transactions=%0d directions=%02b",
      env_cfg.speed.name(), periodic_type.name(), selected_mps, transactions, direction_mask), UVM_LOW)
    env.wait_for_reset();
    sequence_handle = usb_periodic_seq::type_id::create("sequence_handle");
    sequence_handle.length_policy = length_policy;
    sequence_handle.start(env.virtual_sequencer);
    scenario_completed = sequence_handle.completed;
    `uvm_info("USB_PERIODIC_TEST", "Periodic sequence returned; entering final checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
