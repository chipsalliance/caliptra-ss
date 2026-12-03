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

// Exercises directed and weighted-random bulk lengths using native USB checks and shared
// supplemental packet-memory checks, without another host or checking engine.
class usb_transfer_length_seq extends usb_bulk_transfer_base_seq;
  `uvm_object_utils(usb_transfer_length_seq)

  localparam int unsigned LENGTH_CASE_COUNT = 5;
  localparam int unsigned TRANSFER_CASE_COUNT = 2 * LENGTH_CASE_COUNT;
  localparam int unsigned DEFAULT_RANDOM_ITERATIONS = 32;
  localparam int unsigned MAX_RANDOM_ITERATIONS = 256;
  localparam time HS_TRANSFER_TIMEOUT = 750us;
  localparam int unsigned UPPER_LENGTH_CASE_COUNT = 3;
  localparam int unsigned UPPER_TRANSFER_CASE_COUNT = 2 * UPPER_LENGTH_CASE_COUNT;
  localparam int unsigned UPPER_MAX_LENGTH = (1 << 14) + 1;
  localparam int unsigned UPPER_VIP_LOG2_TRANSACTIONS = 6;

  typedef struct {
    int unsigned small_bytes;
    int unsigned upper_bytes;
    int unsigned reserved_bytes;
    int unsigned upper_cases;
    time upper_timeout;
  } length_capacity_t;

  typedef enum bit {LENGTH_BOUNDARY, LENGTH_INTERIOR} length_bucket_e;
  int unsigned random_iterations = DEFAULT_RANDOM_ITERATIONS;
  bit sparse_upper = 1'b0;
  bit standalone_zero = 1'b0;
  int unsigned zero_checked_cases;
  int unsigned policy_mps;
  rand length_bucket_e random_bucket;
  rand usb_direction_e random_direction;
  rand int unsigned random_length;
  rand logic [7:0] random_payload_base;

  // Select the bucket before its differently sized length domains; other axes
  // have identical support for every bucket/length and remain independent.
  constraint length_policy_c {
    random_bucket dist {LENGTH_BOUNDARY := 60, LENGTH_INTERIOR := 40};
    random_direction dist {USB_DIRECTION_OUT := 1, USB_DIRECTION_IN := 1};
    random_length inside {[1:3 * policy_mps]};
    if (random_bucket == LENGTH_BOUNDARY)
      random_length inside {1, policy_mps - 1, policy_mps, policy_mps + 1, 2 * policy_mps, 2 * policy_mps + 1, 3 * policy_mps};
    else
      !(random_length inside {1, policy_mps - 1, policy_mps, policy_mps + 1, 2 * policy_mps, 2 * policy_mps + 1, 3 * policy_mps});
    random_payload_base dist {[0:255] := 1};
    solve random_bucket before random_direction;
    solve random_direction before random_length;
    solve random_length before random_payload_base;
  }

  logic [31:0] out_buffer = 32'h0000_1000;
  logic [31:0] in_buffer = 32'h0000_2000;
  int unsigned total_cases;
  int unsigned directed_cases;
  int unsigned random_cases;
  int unsigned upper_checked_cases;
  int unsigned upper_cases;
  int unsigned direction_hits[2];
  int unsigned bucket_hits[2];
  int unsigned alignment_hits[2];
  int unsigned direction_bucket_hits[2][2];
  int unsigned length_hits[int unsigned];
  protected int unsigned mps;
  protected int unsigned capacity;
  protected time case_timeout;
  protected length_capacity_t allocations;
  protected bit upper_case_checked[2][UPPER_LENGTH_CASE_COUNT];
  protected bit local_offsets_saved = 1'b0;
  protected logic [31:0] original_out_buffer;
  protected logic [31:0] original_in_buffer;
  protected usb_init_seq local_init_sequence;
  protected logic [31:0] original_setup_buffer;
  protected logic [31:0] original_ep0_out_buffer;
  protected logic [31:0] original_ep0_in_buffer;
  protected usb_env_cfg::local_placement_geometry_t local_geometry;
  protected int unsigned local_origin_hits[2][3][2];

  // Add P to a known original offset only after widened representability checks.
  function logic [31:0] local_buffer_offset(logic [31:0] original);
    logic [63:0] relocated;

    if ($isunknown(original)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Original local offset must be known")
    relocated = 64'(original) + local_geometry.origin;
    if (relocated > 64'hffff_ffff) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Relocated local offset cannot be represented")
    return 32'(relocated);
  endfunction

  // Capture pre-placement offsets once per object, including init reuse, without rebasing maps.
  function void apply_local_offsets(usb_init_seq init_sequence);
    local_geometry = p_sequencer.cfg.resolve_local_placement();
    if (!local_offsets_saved) begin
      original_out_buffer = out_buffer;
      original_in_buffer = in_buffer;
      local_offsets_saved = 1'b1;
    end
    if (local_init_sequence != init_sequence) begin
      local_init_sequence = init_sequence;
      original_setup_buffer = init_sequence.setup_buffer_offset;
      original_ep0_out_buffer = init_sequence.ep0_out_buffer_offset;
      original_ep0_in_buffer = init_sequence.ep0_in_buffer_offset;
    end
    out_buffer = local_buffer_offset(original_out_buffer);
    in_buffer = local_buffer_offset(original_in_buffer);
    init_sequence.setup_buffer_offset = local_buffer_offset(original_setup_buffer);
    init_sequence.ep0_out_buffer_offset = local_buffer_offset(original_ep0_out_buffer);
    init_sequence.ep0_in_buffer_offset = local_buffer_offset(original_ep0_in_buffer);
  endfunction

  // Construct the reusable length scenario through the factory.
  function new(string name = "usb_transfer_length_seq");
    super.new(name);
  endfunction

  // One allocation/deadline ledger serves preflight, operations and wrapper budgets.
  static function length_capacity_t capacity_ledger(int unsigned packet_bytes, bit upper_enabled);
    length_capacity_t ledger;
    usb_ep_entry_t descriptor;
    longint unsigned rounded_bytes;
    longint unsigned packets;

    // Static callers report through the global root, never an inherited sequence instance.
    if (!((packet_bytes === 64) || (packet_bytes === 512))) begin
      `uvm_fatal_context("USB_LENGTH", "Length allocation requires FS64 or HS512", uvm_pkg::uvm_root::get())
    end
    ledger.small_bytes = 3 * packet_bytes;
    ledger.upper_bytes = 0;
    ledger.reserved_bytes = ledger.small_bytes;
    ledger.upper_cases = 0;
    ledger.upper_timeout = 0;
    if (upper_enabled) begin
      if (!(packet_bytes === 512)) `uvm_fatal_context("USB_LENGTH_UPPER", "Sparse upper lengths require HS512", uvm_pkg::uvm_root::get())
      packets = (64'(UPPER_MAX_LENGTH) + packet_bytes - 1) / packet_bytes;
      rounded_bytes = packets * packet_bytes;
      if (rounded_bytes >= (64'd1 << $bits(descriptor.nbytes)) || rounded_bytes > 64'hffff_ffff) begin
        `uvm_fatal_context("USB_LENGTH_UPPER", "Rounded upper allocation cannot be represented without overflow", uvm_pkg::uvm_root::get())
      end
      ledger.upper_bytes = 32'(rounded_bytes);
      ledger.reserved_bytes = ledger.upper_bytes;
      ledger.upper_cases = UPPER_TRANSFER_CASE_COUNT;
      // Extend the existing three-packet diagnostic allowance, not a USB rate guarantee.
      ledger.upper_timeout = time'((packets + 2) / 3) * HS_TRANSFER_TIMEOUT;
    end
    return ledger;
  endfunction

  // Check installed host endpoint and payload limits, not only the requested bench options.
  function void validate_native_capacity(usb_endpoint_cfg endpoint);
    svt_configuration base_cfg;
    svt_usb_configuration native_cfg;
    svt_usb_endpoint_configuration native_endpoint;
    longint unsigned transfer_limit;
    longint unsigned payload_limit;
    int packet_shift;

    if (!endpoint.transfer_log2_transaction_valid ||
        !(endpoint.transfer_log2_transaction === UPPER_VIP_LOG2_TRANSACTIONS) || !endpoint.anchor_index_valid) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper endpoints require an anchored explicit native transfer-size permission")
    end
    p_sequencer.host_sequencer.get_cfg(base_cfg);
    if (!$cast(native_cfg, base_cfg)) `uvm_fatal("USB_LENGTH_UPPER", "Installed native host configuration is unavailable")
    if (!(native_cfg.remote_device_cfg_size === 1)) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper profile requires one native remote device")
    end
    if (native_cfg.remote_device_cfg[0] === null) `uvm_fatal("USB_LENGTH_UPPER", "Native remote device configuration is null")
    if (!(endpoint.anchor_index < native_cfg.remote_device_cfg[0].num_endpoints)) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper endpoint anchor lies outside the native endpoint array")
    end
    native_endpoint = native_cfg.remote_device_cfg[0].endpoint_cfg[endpoint.anchor_index];
    if (native_endpoint === null) `uvm_fatal("USB_LENGTH_UPPER", "Installed native endpoint configuration is null")
    if (!(native_endpoint.max_packet_size === mps) ||
        !(native_endpoint.transfer_log2_transaction === UPPER_VIP_LOG2_TRANSACTIONS)) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Installed native endpoint MPS/transfer-size permission differs from the admitted profile")
    end
    // SVT 0.0.11 endpoint transfer_log2_transaction and payload reasonable_byte_count.
    packet_shift = svt_usb_types::get_max_packet_size_shift();
    if ($isunknown(packet_shift) || packet_shift < 0 || packet_shift > 9) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Native payload packet-size shift is outside its documented range")
    end
    transfer_limit = 64'(native_endpoint.max_packet_size) << native_endpoint.transfer_log2_transaction;
    payload_limit = (64'd1024 >> packet_shift) << 10;
    if (transfer_limit < UPPER_MAX_LENGTH || payload_limit < UPPER_MAX_LENGTH) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper length exceeds an effective native transfer/payload bound")
    end
    `uvm_info("USB_LENGTH_UPPER",
      $sformatf("%s native admission: MPS=%0d log2_transactions=%0d transfer_limit=%0d payload_limit=%0d shift=%0d required=%0d",
        endpoint.short_name(), native_endpoint.max_packet_size, native_endpoint.transfer_log2_transaction,
        transfer_limit, payload_limit, packet_shift, UPPER_MAX_LENGTH), UVM_LOW)
  endfunction

  // Validate complete guarded allocations and EP0/list ranges before enumeration.
  function void validate_layout(usb_init_seq init_sequence, int unsigned capacity);
    logic [63:0] starts[6];
    logic [63:0] sizes[6];
    longint unsigned memory_bytes;
    longint unsigned rounded_arm;
    longint unsigned allocation_bytes;
    longint unsigned allocation_end_out;
    longint unsigned allocation_end_in;
    usb_ep_entry_t descriptor;
    bit local_enabled;
    string labels[6];

    if ($isunknown(p_sequencer.cfg.local_placement)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement policy must be known")
    local_enabled = p_sequencer.cfg.local_placement.enabled;
    if ($isunknown({out_buffer, in_buffer, capacity, p_sequencer.cfg.endpoint_list_base,
                    p_sequencer.cfg.ep0_out_cfg.max_packet_size, p_sequencer.cfg.ep0_in_cfg.max_packet_size,
                    init_sequence.setup_buffer_offset, init_sequence.ep0_out_buffer_offset, init_sequence.ep0_in_buffer_offset})) begin
      `uvm_fatal("USB_LENGTH", "All packet-memory locations must be known")
    end
    if ((!local_enabled && p_sequencer.cfg.address_epochs == null && !(p_sequencer.cfg.endpoint_list_base === 32'b0)) ||
        out_buffer < GUARD_BYTES || in_buffer < GUARD_BYTES ||
        !(capacity % PACKET_POINTER_BYTES === 0) ||
        !(out_buffer[5:0] === 6'b0) || !(in_buffer[5:0] === 6'b0)) begin
      `uvm_fatal("USB_LENGTH", "Require the existing zero list base and aligned bulk buffers with space for leading guards")
    end
    memory_bytes = 64'(USB_DEV0_RAM_DEPTH) * (64'(USB_PACKET_RAM_DATA_WIDTH) / 64'd8);
    starts = '{64'(endpoint_list_base()), 64'(init_sequence.setup_buffer_offset),
               64'(init_sequence.ep0_out_buffer_offset), 64'(init_sequence.ep0_in_buffer_offset),
               64'(out_buffer) - GUARD_BYTES, 64'(in_buffer) - GUARD_BYTES};
    sizes = '{64'(p_sequencer.cfg.endpoint_list_bytes()), 64'd8,
              64'(p_sequencer.cfg.ep0_out_cfg.max_packet_size), 64'(p_sequencer.cfg.ep0_in_cfg.max_packet_size),
              64'(capacity) + 64'd2 * 64'(GUARD_BYTES), 64'(capacity) + 64'd2 * 64'(GUARD_BYTES)};
    labels = '{"endpoint list", "EP0 SETUP", "EP0 OUT", "EP0 IN", "guarded bulk OUT", "guarded bulk IN"};
    validate_packet_intervals(starts, sizes, labels, memory_bytes, local_enabled, local_geometry.origin, local_geometry.window_bytes);
    if (local_enabled) begin
      if ($isunknown({mps, p_sequencer.cfg.endpoint_list_base}) || mps === 0 ||
          !(64'(p_sequencer.cfg.endpoint_list_base) === local_geometry.origin) ||
          !(p_sequencer.cfg.endpoint_list_base % 256 === 0)) begin
        `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local layout must retain its selected aligned list and known nonzero MPS")
      end
      for (int index = 1; index < 4; index++) begin
        if (!(starts[index] % 64 === 0)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "SETUP and EP0 buffers must be 64-byte aligned")
      end
      rounded_arm = ((64'(capacity) + 64'(mps) - 64'd1) / 64'(mps)) * 64'(mps);
      allocation_bytes = ((64'(capacity) + 64'd63) / 64'd64) * 64'd64;
      allocation_end_out = 64'(out_buffer) + allocation_bytes;
      allocation_end_in = 64'(in_buffer) + allocation_bytes;
      if (rounded_arm > 64'(capacity) || allocation_bytes > 64'(capacity) ||
          rounded_arm >= (64'd1 << $bits(descriptor.nbytes)) ||
          allocation_end_out > 64'hffff_ffff || allocation_end_in > 64'hffff_ffff ||
          (allocation_end_out >> 6) >= (64'd1 << $bits(descriptor.buffer_offset)) ||
          (allocation_end_in >> 6) >= (64'd1 << $bits(descriptor.buffer_offset)) ||
          !(((allocation_end_out >> 6) << 6) === allocation_end_out) || !(((allocation_end_in >> 6) << 6) === allocation_end_in)) begin
        `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "OUT arm and bench allocation ends must fit capacity, NBytes and address fields")
      end
      for (int index = 1; index < 6; index++) begin
        longint unsigned address;
        longint unsigned allocation_end;

        address = index < 4 ? starts[index] : starts[index] + 64'(GUARD_BYTES);
        if ((address >> 6) >= (64'd1 << $bits(descriptor.buffer_offset)) ||
            !(((address >> 6) << 6) === address)) begin
          `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Absolute descriptor pointer must round-trip without truncation")
        end
        if (index == 2 || index == 3) begin
          allocation_end = address + ((sizes[index] + 64'd63) / 64'd64) * 64'd64;
          if (allocation_end > memory_bytes || allocation_end > local_geometry.origin + local_geometry.window_bytes ||
              allocation_end > 64'hffff_ffff ||
              (allocation_end >> 6) >= (64'd1 << $bits(descriptor.buffer_offset)) ||
              !(((allocation_end >> 6) << 6) === allocation_end)) begin
            `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "EP0 allocation end must remain representable within the selected aperture/window")
          end
          void'(endpoint_entry(1'b0, 1'b0, 0, 32'(allocation_end)));
        end
      end
      void'(endpoint_entry(1'b0, 1'b0, 32'(rounded_arm), out_buffer));
    end
    void'(endpoint_entry(1'b0, 1'b0, 0, init_sequence.setup_buffer_offset));
    void'(endpoint_entry(1'b0, 1'b0, p_sequencer.cfg.ep0_out_cfg.max_packet_size, init_sequence.ep0_out_buffer_offset));
    void'(endpoint_entry(1'b0, 1'b0, p_sequencer.cfg.ep0_in_cfg.max_packet_size, init_sequence.ep0_in_buffer_offset));
    void'(endpoint_entry(1'b0, 1'b0, capacity, out_buffer));
    void'(endpoint_entry(1'b0, 1'b0, capacity, in_buffer));
    // Encode bench allocation ends as a conservative layout bound,not an expected hardware cursor.
    void'(endpoint_entry(1'b0, 1'b0, 0, out_buffer + capacity));
    void'(endpoint_entry(1'b0, 1'b0, 0, in_buffer + capacity));
    `uvm_info("USB_LENGTH", $sformatf("Validated disjoint list/EP0/bulk layout: OUT=0x%08h IN=0x%08h capacity=%0d guards=%0d",
      out_buffer, in_buffer, capacity, GUARD_BYTES), UVM_LOW)
  endfunction

  // Describe one guarded length case; the common executor owns all host/DUT checks.
  task run_length_case(usb_endpoint_cfg endpoint, int unsigned bytes, int unsigned capacity,
                       logic [7:0] payload_base, time timeout, string phase_label);
    bulk_op_t request;
    bulk_check_state_t state;
    logic [31:0] address;
    int unsigned armed_bytes;
    bit in_direction;
    string label;

    in_direction = endpoint.direction === USB_DIRECTION_IN;
    address = in_direction ? in_buffer : out_buffer;
    armed_bytes = in_direction ? bytes : bytes === 0 ? endpoint.max_packet_size :
      ((bytes + endpoint.max_packet_size - 1) / endpoint.max_packet_size) * endpoint.max_packet_size;
    if ((bytes === 0 && !standalone_zero) || bytes > capacity || armed_bytes > capacity) begin
      `uvm_fatal("USB_LENGTH", "Length case exceeds its validated allocation or requests an unenabled standalone ZLP")
    end
    label = $sformatf("%s case %0d/%0d %s L=%0d", phase_label, checked_cases + 1, total_cases, endpoint.short_name(), bytes);
    `uvm_info("USB_LENGTH", $sformatf("%s starting: speed=%s M=%0d NBytes=%0d residual=%0d payload_base=0x%02h timeout=%0t",
      label, p_sequencer.cfg.speed.name(), endpoint.max_packet_size, armed_bytes, armed_bytes - bytes, payload_base, timeout), UVM_LOW)
    request = make_op(endpoint, bytes, label, timeout);
    request.payload_base = payload_base;
    request.host_timeout = timeout;
    request.standalone_zero = bytes === 0;
    request.exact_count_no_zlp = in_direction && bytes != 0 && ((bytes % endpoint.max_packet_size) === 0);
    request.buffers.push_back(make_buffer(address, capacity, armed_bytes, bytes, USB_PACKET_GUARDED));
    execute_op(request, state);
    `uvm_info("USB_LENGTH", $sformatf("%s completed host/response, interrupt, writeback and memory checks", label), UVM_LOW)
  endtask

  // Disable an already-retired endpoint and acknowledge its remaining status.
  task disable_retired_endpoint(usb_endpoint_cfg endpoint);
    usb_ep_entry_t entry;

    read_endpoint_entry(endpoint, entry);
    if (!(entry.active === 1'b0)) `uvm_fatal("USB_LENGTH", "Teardown encountered an active descriptor")
    entry.disabled = 1'b1;
    write_endpoint_entry(endpoint, entry);
    check_endpoint_entry_writeback(endpoint, entry, "Length teardown Disabled readback mismatch");
    clear_endpoint_interrupt(endpoint);
  endtask

  // Retain the length report namespace under the one common body().
  virtual function string report_id();
    return "USB_LENGTH";
  endfunction

  // Admission, policy bookkeeping and layout remain length-specific.
  virtual function void preflight(usb_init_seq init_sequence);
    local_origin_hits = '{default:'{default:'{default:0}}};
    directed_cases = 0;
    random_cases = 0;
    upper_checked_cases = 0;
    zero_checked_cases = 0;
    upper_cases = 0;
    upper_case_checked = '{default:'{default:0}};
    direction_hits = '{default:0};
    bucket_hits = '{default:0};
    alignment_hits = '{default:0};
    direction_bucket_hits = '{default:'{default:0}};
    length_hits.delete();
    if (!(random_iterations inside {[1:MAX_RANDOM_ITERATIONS]})) begin
      `uvm_fatal("USB_LENGTH", "Random iterations must be in [1,256]")
    end
    if (!(p_sequencer.cfg.speed inside {USB_SPEED_HIGH, USB_SPEED_FULL})) begin
      `uvm_fatal("USB_LENGTH", "Length profile supports only hub_bypass HS and FS")
    end
    mps = p_sequencer.cfg.speed === USB_SPEED_FULL ? 64 : 512;
    if (!(out_endpoint.transfer_type === USB_TRANSFER_TYPE_BULK) || !(in_endpoint.transfer_type === USB_TRANSFER_TYPE_BULK) ||
        !(out_endpoint.max_packet_size === mps) || !(in_endpoint.max_packet_size === mps) ||
        !in_endpoint.allow_aligned_transfer_without_zero_length) begin
      `uvm_fatal("USB_LENGTH", "Require default EP1 bulk MPS and profile-specific IN exact-count permission")
    end
    if (sparse_upper && !(p_sequencer.cfg.speed === USB_SPEED_HIGH)) begin
      `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper lengths are enabled only for hub_bypass HS512")
    end
    allocations = capacity_ledger(mps, sparse_upper);
    capacity = allocations.small_bytes;
    total_cases = TRANSFER_CASE_COUNT + random_iterations + allocations.upper_cases + (standalone_zero ? 2 : 0);
    if (sparse_upper) begin
      out_buffer = 32'h0000_1000;
      in_buffer = 32'h0000_6000;
      validate_native_capacity(out_endpoint);
      validate_native_capacity(in_endpoint);
      `uvm_info("USB_LENGTH_UPPER", $sformatf("Upper policy enabled: cases=%0d small_capacity=%0d upper_capacity=%0d per_window_bound=%0t",
        allocations.upper_cases, capacity, allocations.upper_bytes, allocations.upper_timeout), UVM_LOW)
    end
    if (p_sequencer.cfg.local_placement.enabled) begin
      if (sparse_upper) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement is incompatible with sparse upper allocation 16896")
      apply_local_offsets(init_sequence);
    end
    policy_mps = mps;
    case_timeout = p_sequencer.cfg.speed === USB_SPEED_FULL ? USB_FS_BULK_PAIR_TIMEOUT : HS_TRANSFER_TIMEOUT;
    `uvm_info("USB_LENGTH", $sformatf("Starting %s lengths: M=%0d directed=%0d random=%0d total=%0d timeout=%0t; validating layout",
      p_sequencer.cfg.speed.name(), mps, TRANSFER_CASE_COUNT, random_iterations, total_cases, case_timeout), UVM_LOW)
    `uvm_info("USB_LENGTH_RANDOM", "Policy v1: direction OUT:IN=1:1 bucket boundary:interior=60:40; conditional uniform L, byte base=0..255",
      UVM_LOW)
    validate_layout(init_sequence, allocations.reserved_bytes);
  endfunction

  // No second enumeration or mode switch; this hook only admits the session policy.
  virtual task configure_session();
    logic [31:0] mode_value;
    logic [31:0] endpoint_mask;
    logic [31:0] observed_list;
    logic [31:0] observed_data;

    if (p_sequencer.cfg.local_placement.enabled || p_sequencer.cfg.address_epochs != null) begin
      check_packet_layout_registers("After enumeration", programmed_list_base(), programmed_data_base(), observed_list, observed_data);
    end
    endpoint_mask = out_endpoint.csr_bit_mask() | in_endpoint.csr_bit_mask();
    ral_read32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, mode_value);
    if (!((mode_value & endpoint_mask) === 32'b0)) `uvm_fatal("USB_LENGTH", "Length profile requires single-buffer EP1")
    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, mode_value);
    if (!((mode_value & endpoint_mask) === 32'b0)) `uvm_fatal("USB_LENGTH", "Length profile requires EP1 buffer zero")
  endtask

  // Emit the same ten anchors/N random operations, then optional sparse upper anchors.
  virtual task run_scenario();
    int unsigned lengths[LENGTH_CASE_COUNT];

    lengths = '{1, mps - 1, mps, mps + 1, 2 * mps + 1};
    `uvm_info("USB_LENGTH", "Enumeration and single-buffer policy ready; starting serial bulk cases with native USB checking", UVM_LOW)
    foreach (lengths[index]) begin
      run_length_case(out_endpoint, lengths[index], capacity, 8'(8'h21 + index * 8'h13), case_timeout, "DIRECTED");
      directed_cases++;
      run_length_case(in_endpoint, lengths[index], capacity, 8'(8'ha1 + index * 8'h13), case_timeout, "DIRECTED");
      directed_cases++;
    end
    `uvm_info("USB_LENGTH_RANDOM", $sformatf("Directed cases validated=%0d; starting %0d constrained-random iterations",
      directed_cases, random_iterations), UVM_LOW)
    for (int unsigned iteration = 0; iteration < random_iterations; iteration++) begin
      if (!this.randomize()) `uvm_fatal("USB_LENGTH_RANDOM", "Length policy randomization failed; no retry")
      `uvm_info("USB_LENGTH_RANDOM", $sformatf("Selected iteration=%0d/%0d bucket=%s direction=%s L=%0d base=0x%02h; not yet validated",
        iteration + 1, random_iterations, random_bucket.name(), random_direction.name(), random_length, random_payload_base), UVM_LOW)
      run_length_case(random_direction === USB_DIRECTION_IN ? in_endpoint : out_endpoint,
                      random_length, capacity, random_payload_base, case_timeout, "RANDOM");
      // These semantic hits are credited only after every case check has passed.
      random_cases++;
      direction_hits[random_direction]++;
      bucket_hits[random_bucket]++;
      alignment_hits[(random_length % mps) === 0]++;
      direction_bucket_hits[random_direction][random_bucket]++;
      if (!length_hits.exists(random_length)) length_hits[random_length] = 0;
      length_hits[random_length]++;
    end
    if (sparse_upper) begin
      `uvm_info("USB_LENGTH_UPPER", "Small cases checked; starting six upper anchors, excluded from random hit counts", UVM_LOW)
      for (int unsigned index = 0; index < UPPER_LENGTH_CASE_COUNT; index++) begin
        int unsigned bytes;

        bytes = UPPER_MAX_LENGTH - (UPPER_LENGTH_CASE_COUNT - 1) + index;
        run_length_case(out_endpoint, bytes, allocations.upper_bytes, 8'(8'h41 + index * 8'h13), allocations.upper_timeout, "UPPER");
        upper_case_checked[USB_DIRECTION_OUT][index] = 1'b1;
        upper_checked_cases++;
        run_length_case(in_endpoint, bytes, allocations.upper_bytes, 8'(8'hc1 + index * 8'h13), allocations.upper_timeout, "UPPER");
        upper_case_checked[USB_DIRECTION_IN][index] = 1'b1;
        upper_checked_cases++;
      end
      `uvm_info("USB_LENGTH_UPPER", "Six upper operations checked; bin credit waits for descriptor/IRQ cleanup", UVM_LOW)
    end
    if (standalone_zero) begin
      `uvm_info("USB_LENGTH_ZERO", "Positive lengths checked; starting independent OUT and IN ZLPs with no preceding data", UVM_LOW)
      run_length_case(out_endpoint, 0, capacity, 8'h21, case_timeout, "STANDALONE_ZERO");
      zero_checked_cases++;
      run_length_case(in_endpoint, 0, capacity, 8'h91, case_timeout, "STANDALONE_ZERO");
      zero_checked_cases++;
    end
  endtask

  // Single-buffer length operations have one data-entry check per logical transfer.
  virtual function void check_totals();
    if (!(directed_cases === TRANSFER_CASE_COUNT) || !(random_cases === random_iterations) ||
        !(upper_checked_cases === allocations.upper_cases) || !(zero_checked_cases === (standalone_zero ? 2 : 0)) ||
        !(host_completions === total_cases) || !(routed_responses === total_cases) || !(checked_cases === total_cases) ||
        !(data_buffer_checks === total_cases) || !(zlp_buffer_checks === 0) || !(executed_ops === total_cases)) begin
      `uvm_fatal("USB_LENGTH", "Length profile did not complete all directed/random/upper host, response and memory cases")
    end
    foreach (upper_case_checked[direction, index]) begin
      if (!(upper_case_checked[direction][index] === sparse_upper)) begin
        `uvm_fatal("USB_LENGTH_UPPER", "Sparse upper direction/length checks are incomplete")
      end
    end
    `uvm_info("USB_LENGTH_RANDOM", $sformatf("Validated random bins: OUT=%0d IN=%0d boundary=%0d interior=%0d nonaligned=%0d aligned=%0d distinct_L=%0d",
      direction_hits[0], direction_hits[1], bucket_hits[0], bucket_hits[1], alignment_hits[0], alignment_hits[1], length_hits.num()), UVM_LOW)
    `uvm_info("USB_LENGTH_RANDOM", $sformatf("Validated direction/bucket cross: OUT/B=%0d OUT/I=%0d IN/B=%0d IN/I=%0d; not packet coverage",
      direction_bucket_hits[0][0], direction_bucket_hits[0][1], direction_bucket_hits[1][0], direction_bucket_hits[1][1]), UVM_LOW)
  endfunction

  // Length-only descriptor/IRQ/status teardown is not imposed on the legacy leaf.
  virtual task cleanup_session();
    logic [31:0] mode_value;
    logic [31:0] endpoint_mask;
    logic [31:0] interrupt_mask;
    logic [31:0] observed_list;
    logic [31:0] observed_data;

    endpoint_mask = out_endpoint.csr_bit_mask() | in_endpoint.csr_bit_mask();
    `uvm_info("USB_LENGTH", "All length cases checked; disabling retired EP1 descriptors and interrupts", UVM_LOW)
    disable_retired_endpoint(out_endpoint);
    disable_retired_endpoint(in_endpoint);
    interrupt_mask = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.INTEN.EP_INT_EN, endpoint_mask);
    ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, mode_value);
    ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, mode_value & ~interrupt_mask);
    ral_read32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, mode_value);
    if (!((mode_value & interrupt_mask) === 32'b0)) `uvm_fatal("USB_LENGTH", "EP1 interrupts remain enabled after teardown")
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, mode_value);
    if (!((mode_value & endpoint_mask) === 32'b0)) `uvm_fatal("USB_LENGTH", "EP1 status remains pending after teardown")
    if (p_sequencer.cfg.local_placement.enabled || p_sequencer.cfg.address_epochs != null)
      check_packet_layout_registers("After cleanup before origin credit", programmed_list_base(), programmed_data_base(), observed_list, observed_data);
    if (p_sequencer.cfg.local_placement.enabled) begin
      local_origin_hits[p_sequencer.cfg.speed === USB_SPEED_FULL][p_sequencer.cfg.local_placement.index][USB_DIRECTION_OUT] = 1;
      local_origin_hits[p_sequencer.cfg.speed === USB_SPEED_FULL][p_sequencer.cfg.local_placement.index][USB_DIRECTION_IN] = 1;
      `uvm_info("USB_LOCAL_LAYOUT",
        $sformatf("Validated static local bins after all operations/layout recheck/cleanup: speed=%s origin=%0d P=0x%0h OUT=%0d IN=%0d checked=%0d",
          p_sequencer.cfg.speed.name(), p_sequencer.cfg.local_placement.index, local_geometry.origin,
          local_origin_hits[p_sequencer.cfg.speed === USB_SPEED_FULL][p_sequencer.cfg.local_placement.index][USB_DIRECTION_OUT],
          local_origin_hits[p_sequencer.cfg.speed === USB_SPEED_FULL][p_sequencer.cfg.local_placement.index][USB_DIRECTION_IN], checked_cases), UVM_LOW)
    end
    if (sparse_upper) begin
      upper_cases = upper_checked_cases;
      `uvm_info("USB_LENGTH_UPPER",
        $sformatf("Validated upper bins after cleanup: OUT={%0b,%0b,%0b} IN={%0b,%0b,%0b} L={16383,16384,16385} cases=%0d; not packet coverage",
          upper_case_checked[USB_DIRECTION_OUT][0], upper_case_checked[USB_DIRECTION_OUT][1], upper_case_checked[USB_DIRECTION_OUT][2],
          upper_case_checked[USB_DIRECTION_IN][0], upper_case_checked[USB_DIRECTION_IN][1], upper_case_checked[USB_DIRECTION_IN][2],
          upper_cases), UVM_LOW)
    end
    if (standalone_zero)
      `uvm_info("USB_LENGTH_ZERO", $sformatf("Standalone OUT/IN ZLPs checked=%0d after native/response/IRQ/exact entry/guards and cleanup",
        zero_checked_cases), UVM_LOW)
  endtask

  // The common lifecycle has already completed cleanup before this checkpoint.
  virtual function void report_completion();
    super.report_completion();
    `uvm_info("USB_LENGTH", $sformatf("Length profile complete after teardown: directed=%0d random=%0d host=%0d responses=%0d memory_cases=%0d pending=0",
      directed_cases, random_cases, host_completions, routed_responses, checked_cases), UVM_LOW)
    if (sparse_upper) begin
      `uvm_info("USB_LENGTH_UPPER", $sformatf("Upper profile complete: checked=%0d credited_after_cleanup=%0d reserved_capacity=%0d",
        upper_checked_cases, upper_cases, allocations.reserved_bytes), UVM_LOW)
    end
  endfunction
endclass
