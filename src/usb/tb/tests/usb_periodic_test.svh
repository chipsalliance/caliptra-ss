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

// Selects an ordinary periodic layout without duplicating speed-specific tests.
class usb_periodic_test extends usb_base_test;
  `uvm_component_utils(usb_periodic_test)

  localparam int unsigned HS_ISO_MAX_PACKET_BYTES = 1024;
  // USB 2.0 5.6.4/5.11.3: reserve both directions within the 90% FS frame budget.
  localparam int unsigned FS_ISO_PAIRED_PACKET_BYTES = 512;
  usb_transfer_type_e periodic_type = USB_TRANSFER_TYPE_INTERRUPT;
  usb_length_policy length_policy;
  protected bit policy_requested;
  protected int unsigned length_samples = usb_length_policy::DEFAULT_SAMPLES;
  protected usb_length_policy::ledger_t policy_limits;

  // HS enumeration and four single-transaction periodic transfers.
  function new(string name = "usb_periodic_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 3ms;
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
    if (!(policy_args[0] == "+usb_length_policy=PACKET_HYBRID")) begin
      `uvm_fatal("USB_LENGTH_POLICY", "B1 supports exactly +usb_length_policy=PACKET_HYBRID; STREAM/HB/zero/upper are unavailable")
      return;
    end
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

  // Keep descriptor bInterval=1 and isoc_mult=0; builder maps native metadata.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    int unsigned mps;
    string mode = "INTERRUPT";
    usb_length_policy::profile_e profile;
    usb_length_policy::profile_t packet_profile;
    time enumeration_budget;
    int unsigned alternate_controls;

    void'($value$plusargs("usb_periodic_type=%s", mode));
    case (mode)
      "INTERRUPT": periodic_type = USB_TRANSFER_TYPE_INTERRUPT;
      "ISO": periodic_type = USB_TRANSFER_TYPE_ISOCHRONOUS;
      default: `uvm_fatal("USB_PERIODIC_TEST", $sformatf("+usb_periodic_type must be INTERRUPT or ISO, not '%s'", mode))
    endcase
    parse_length_policy();
    // USB 2.0 5.6.3/5.7.3: ordinary packets, with no HS high-bandwidth multiplier.
    // Keep interrupt MPS at 64 so it remains legal in the default interface.
    mps = periodic_type == USB_TRANSFER_TYPE_ISOCHRONOUS ?
          (cfg.speed == USB_SPEED_FULL ? FS_ISO_PAIRED_PACKET_BYTES : HS_ISO_MAX_PACKET_BYTES) : `SVT_USB_FS_INTR_MAX_PACKET_SIZE;
    if (policy_requested) begin
      if (periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS)
        profile = cfg.speed === USB_SPEED_FULL ? usb_length_policy::S512F : usb_length_policy::S1024H;
      else
        profile = cfg.speed === USB_SPEED_FULL ? usb_length_policy::I64F : usb_length_policy::I64H;
      packet_profile = usb_length_policy::profile_definition(profile);
      if (!(cfg.speed === packet_profile.speed) || !(periodic_type === packet_profile.transfer_type) || !(mps === packet_profile.mps)) begin
        `uvm_fatal("USB_LENGTH_POLICY", "Packet selection must match one fixed existing I64F/I64H/S512F/S1024H profile")
      end
      enumeration_budget = cfg.speed === USB_SPEED_FULL ? USB_FS_ENUMERATION_BUDGET : 3ms;
      alternate_controls = periodic_type === USB_TRANSFER_TYPE_ISOCHRONOUS ? usb_init_host_seq::ALTERNATE_SELECTION_REQUEST_COUNT : 0;
      length_policy = usb_length_policy::type_id::create("length_policy", this);
      length_policy.configure(profile, usb_length_policy::PACKET_HYBRID, length_samples,
                              enumeration_budget, alternate_controls, cfg.transfer_timeout);
      if (!length_policy.is_ready()) `uvm_fatal("USB_LENGTH_POLICY", "Packet policy did not seal a valid finite plan")
      policy_limits = length_policy.get_ledger();
      test_timeout = policy_limits.scenario_timeout;
      `uvm_info("USB_PERIODIC_TEST", $sformatf("Packet policy ready: profile=%s N=%0d operations=%0d Q=%0d op_bound=%0t default_budget=%0t",
        profile.name(), length_samples, policy_limits.logical_operations, policy_limits.accesses_per_packet,
        policy_limits.operation_timeout, policy_limits.scenario_timeout), UVM_LOW)
    end
    cfg.endpoint_cfgs.delete();
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_periodic_in", 1, USB_DIRECTION_IN, periodic_type, mps, 1, 1'b1, 0, 0)));
    void'(cfg.add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_periodic_out", 1, USB_DIRECTION_OUT, periodic_type, mps, 1, 1'b1, 0, 0)));
  endfunction

  // Keep stimulus and checking in their reusable sequences and native VIP.
  task run_phase(uvm_phase phase);
    usb_periodic_seq sequence_handle;
    phase.raise_objection(this);
    `uvm_info("USB_PERIODIC_TEST", $sformatf("Starting ordinary %s %s scenario", env_cfg.speed.name(), periodic_type.name()), UVM_LOW)
    env.wait_for_reset();
    sequence_handle = usb_periodic_seq::type_id::create("sequence_handle");
    sequence_handle.length_policy = length_policy;
    sequence_handle.start(env.virtual_sequencer);
    scenario_completed = sequence_handle.completed;
    `uvm_info("USB_PERIODIC_TEST", "Periodic sequence returned; entering final checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
