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

// Immutable packet/service plans and weighted legal domains; execution/checking stay in existing sequences and VIP.
class usb_length_policy extends uvm_object;
  `uvm_object_utils(usb_length_policy)

  localparam string VERSION = "LENGTH_HYBRID_V4";
  localparam int unsigned ANCHOR_COUNT = 8;
  localparam int unsigned DEFAULT_SAMPLES = 8;
  localparam int unsigned MAX_SAMPLES = 32;
  localparam int unsigned CLASS_COUNT = 5;
  localparam time HS_SERVICE_PERIOD = 125us;

  typedef enum {PACKET_HYBRID, STREAM_HYBRID, HB_CLEAN, STANDALONE_ZERO, UPPER_SWEEP,
                CAPACITY_CLEAN_RANDOM, CAPACITY_OVERFLOW_RANDOM} mode_e;
  typedef enum {B64, B512, I64F, I64H, I1024H, S512F, S1023F, S1024H, HI2, HI3, HS2, HS3} profile_e;
  typedef enum {MIN, PACKET_EDGE, SERVICE_EDGE, MEMORY_EDGE, OTHER} class_e;
  typedef struct packed {bit packet_mode; bit stream_mode; bit hb_mode; bit zero_mode; bit upper_mode; bit capacity_random_mode;} capabilities_t;
  typedef struct {
    bit enabled;
    bit over_capacity;
    int unsigned armed_bytes;
    int unsigned wire_bytes;
    int unsigned footprint_bytes;
  } capacity_t;
  typedef struct {
    bit valid;
    int unsigned wire_bytes;
    int unsigned armed_bytes;
    int unsigned footprint_bytes;
    int unsigned residual_bytes;
  } service_plan_t;
  typedef struct {
    usb_speed_e speed;
    usb_transfer_type_e transfer_type;
    int unsigned mps;
    int unsigned transactions;
    int unsigned aggregate;
    int unsigned interval;
    time service_period;
  } profile_t;
  typedef struct {
    usb_direction_e direction;
    bit sampled;
    class_e length_class;
    int unsigned draw_ordinal;
    int unsigned logical_bytes;
    int unsigned native_transfers;
    int unsigned entries;
    int unsigned data_packets;
    // Data-bearing intervals exclude additional legal NAK polls during firmware entry service.
    int unsigned service_intervals;
    int unsigned armed_bytes;
    int unsigned footprint_bytes;
    int unsigned residual_bytes;
    logic [7:0] payload_base;
    capacity_t capacity;
  } case_t;
  typedef struct {
    longint unsigned anchor_operations;
    longint unsigned logical_operations;
    longint unsigned native_transfers;
    longint unsigned responses;
    longint unsigned entries;
    longint unsigned data_packets;
    longint unsigned service_intervals;
    longint unsigned payload_upper_bound;
    longint unsigned allocation_bytes;
    longint unsigned accesses_per_packet;
    time operation_timeout;
    time scenario_timeout;
  } ledger_t;
  typedef int unsigned length_queue_t[$];

  protected mode_e selected_mode;
  protected profile_e selected_profile;
  protected profile_t definition;
  protected int unsigned samples;
  protected bit [1:0] directions = 2'b11;
  protected int unsigned domain_max;
  protected bit configuration_started;
  protected bit sealed;
  protected bit building;
  protected case_t cases[$];
  protected longint unsigned planned_payload;
  protected ledger_t limits;
  protected length_queue_t values[CLASS_COUNT];
  protected int unsigned class_sizes[CLASS_COUNT];
  protected int unsigned weights[CLASS_COUNT];
  protected int unsigned weight_total;
  protected rand class_e random_class;
  protected rand int unsigned random_index;
  protected rand logic [7:0] random_payload;

  // Solve the class before its cardinality-dependent uniform index, then the payload.
  constraint packet_distribution_c {
    random_class dist {MIN := weights[MIN], PACKET_EDGE := weights[PACKET_EDGE], SERVICE_EDGE := weights[SERVICE_EDGE],
                       MEMORY_EDGE := weights[MEMORY_EDGE], OTHER := weights[OTHER]};
    random_index < class_sizes[random_class];
    random_payload inside {[0:255]};
    solve random_class before random_index;
    solve random_index before random_payload;
  }

  // Construct only for an explicitly enabled policy; legacy consumers retain their original RNG path.
  function new(string name = "usb_length_policy");
    super.new(name);
  endfunction

  // Keep the small-MPS HS interrupt logical buffer's independently retired firmware packet entries.
  static function bit packet_entries_required(profile_e profile, mode_e mode);
    profile_t geometry;

    geometry = profile_definition(profile);
    return mode === STREAM_HYBRID && geometry.speed === USB_SPEED_HIGH &&
      geometry.transfer_type === USB_TRANSFER_TYPE_INTERRUPT && geometry.mps < 1024;
  endfunction

  // Ordinary interrupt streams retain one logical buffer while the host submits one native request per service.
  function bit service_sized_interrupt_requests();
    return selected_mode === STREAM_HYBRID && definition.transfer_type === USB_TRANSFER_TYPE_INTERRUPT;
  endfunction

  // Use NBytes exhaustion only where a nonzero aligned partial OUT has no short-packet retirement trigger.
  static function int unsigned armed_service_bytes(profile_t geometry, usb_direction_e direction, int unsigned wire_bytes);
    if (direction === USB_DIRECTION_IN) return wire_bytes;
    if (wire_bytes > 0 && wire_bytes < geometry.aggregate && wire_bytes % geometry.mps === 0) return wire_bytes;
    return geometry.aggregate;
  endfunction

  // Capacity families use one legal aggregate ISO service per draw, independently of the ordinary stream modes.
  static function bit capacity_mode(mode_e mode);
    return mode inside {CAPACITY_CLEAN_RANDOM, CAPACITY_OVERFLOW_RANDOM};
  endfunction

  // Upper descriptor sweeps remain in the existing bulk length executor.
  static function capabilities_t capabilities();
    return '{packet_mode:1'b1, stream_mode:1'b1, hb_mode:1'b1, zero_mode:1'b1, upper_mode:1'b0, capacity_random_mode:1'b1};
  endfunction

  // FS1023 is admitted only by a unidirectional configuration; 3072 is an aggregate, never a packet MPS.
  static function profile_t profile_definition(profile_e profile);
    profile_t result;

    result.transactions = 1;
    result.interval = 1;
    case (profile)
      I64F: begin result.speed = USB_SPEED_FULL; result.transfer_type = USB_TRANSFER_TYPE_INTERRUPT; result.mps = 64; end
      I64H: begin result.speed = USB_SPEED_HIGH; result.transfer_type = USB_TRANSFER_TYPE_INTERRUPT; result.mps = 64; end
      I1024H: begin result.speed = USB_SPEED_HIGH; result.transfer_type = USB_TRANSFER_TYPE_INTERRUPT; result.mps = 1024; end
      S512F: begin result.speed = USB_SPEED_FULL; result.transfer_type = USB_TRANSFER_TYPE_ISOCHRONOUS; result.mps = 512; end
      S1023F: begin result.speed = USB_SPEED_FULL; result.transfer_type = USB_TRANSFER_TYPE_ISOCHRONOUS; result.mps = 1023; end
      S1024H: begin result.speed = USB_SPEED_HIGH; result.transfer_type = USB_TRANSFER_TYPE_ISOCHRONOUS; result.mps = 1024; end
      HI2, HI3, HS2, HS3: begin
        result.speed = USB_SPEED_HIGH;
        result.transfer_type = profile inside {HI2,HI3} ? USB_TRANSFER_TYPE_INTERRUPT : USB_TRANSFER_TYPE_ISOCHRONOUS;
        result.mps = 1024;
        result.transactions = profile inside {HI2,HS2} ? 2 : 3;
      end
      default: begin
        `uvm_fatal_context("USB_LENGTH_POLICY", "Unsupported periodic length profile", uvm_pkg::uvm_root::get())
        return result;
      end
    endcase
    result.aggregate = result.mps * result.transactions;
    result.service_period = result.speed === USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : HS_SERVICE_PERIOD;
    return result;
  endfunction

  // Pure widened runtime/allocation arithmetic; the wrapper supplies its existing enumeration/control counts.
  static function ledger_t capacity_ledger(profile_e profile, int unsigned count, time enumeration_budget,
                                           int unsigned alternate_controls, time access_timeout,
                                           mode_e mode = PACKET_HYBRID, bit [1:0] direction_mask = 2'b11);
    ledger_t result;
    profile_t packet_profile;
    logic [127:0] budget;
    int unsigned direction_count;
    int unsigned anchors_per_direction;
    int unsigned services_per_operation;
    bit combined_interrupt;
    bit packet_entries;
    bit capacity_random;

    result = '{default:0};
    packet_profile = profile_definition(profile);
    capacity_random = capacity_mode(mode);
    if ($isunknown({count, enumeration_budget, alternate_controls, access_timeout}) ||
        count > MAX_SAMPLES || !(count % 2 === 0) || enumeration_budget === 0 || access_timeout === 0 || direction_mask === 0 ||
        !(mode inside {PACKET_HYBRID,STREAM_HYBRID,HB_CLEAN,STANDALONE_ZERO,CAPACITY_CLEAN_RANDOM,CAPACITY_OVERFLOW_RANDOM}) ||
        (capacity_random && (count === 0 || !(profile inside {HS2,HS3}))) ||
        (mode === CAPACITY_OVERFLOW_RANDOM && direction_mask != 2'b10) ||
        (mode === STANDALONE_ZERO && count != 0) ||
        (mode === HB_CLEAN && packet_profile.transactions === 1) ||
        (mode inside {PACKET_HYBRID,STREAM_HYBRID} && packet_profile.transactions != 1) ||
        (profile === S1023F && direction_mask === 2'b11) ||
        (packet_profile.transactions === 3 && direction_mask === 2'b11) ||
        !((alternate_controls === 0 && packet_profile.transfer_type === USB_TRANSFER_TYPE_INTERRUPT && packet_profile.mps <= 64) ||
          (alternate_controls === 2 && (packet_profile.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS || packet_profile.mps > 64)))) begin
      `uvm_fatal_context("USB_LENGTH_POLICY", "Ledger requires legal profile/mode, finite bounds and even N0..32 (capacity N2..32)", uvm_pkg::uvm_root::get())
      return result;
    end
    direction_count = int'(direction_mask[0]) + int'(direction_mask[1]);
    anchors_per_direction = capacity_random ? 0 : mode === PACKET_HYBRID ? 4 : mode === STREAM_HYBRID ? 7 : mode === HB_CLEAN ? 10 : 1;
    services_per_operation = mode inside {STREAM_HYBRID,HB_CLEAN} ? 3 : 1;
    combined_interrupt = mode === STREAM_HYBRID && packet_profile.transfer_type === USB_TRANSFER_TYPE_INTERRUPT;
    packet_entries = packet_entries_required(profile, mode);
    result.anchor_operations = 64'(anchors_per_direction) * direction_count;
    result.logical_operations = result.anchor_operations + 64'(count);
    result.native_transfers = result.logical_operations * services_per_operation;
    result.responses = result.native_transfers;
    result.entries = combined_interrupt && !packet_entries ? result.logical_operations : result.native_transfers;
    result.data_packets = result.logical_operations * services_per_operation * packet_profile.transactions;
    result.service_intervals = result.logical_operations * services_per_operation;
    result.payload_upper_bound = mode === PACKET_HYBRID ?
      64'(direction_count) * (64'd2 * packet_profile.mps + 64'd13) + 64'(count) * packet_profile.mps :
      result.logical_operations * services_per_operation * packet_profile.aggregate;
    result.allocation_bytes = ((64'(packet_profile.aggregate) * (combined_interrupt ? 64'd3 : 64'd1) + 64'd63) / 64'd64) * 64'd64;
    result.accesses_per_packet = 64'd3 * ((result.allocation_bytes + 64'd128 + 64'd3) / 64'd4) +
      64'd32 * (packet_entries ? 64'(services_per_operation) : 64'd1);
    result.operation_timeout = 64'd3 * USB_FS_PERIODIC_TRANSFER_TIMEOUT;
    budget = 128'(enumeration_budget) + 128'(alternate_controls) * 128'(USB_FS_CONTROL_TRANSFER_TIMEOUT) +
      128'(result.native_transfers) * (128'(result.operation_timeout) + 128'(result.accesses_per_packet) * 128'(access_timeout)) +
      128'(packet_profile.service_period) + 128'd16 * 128'(access_timeout);
    if ($isunknown(budget) || budget === 0 || budget > 128'hffff_ffff_ffff_ffff) begin
      `uvm_fatal_context("USB_LENGTH_POLICY", "Packet budget cannot be narrowed to time without overflow", uvm_pkg::uvm_root::get())
      return result;
    end
    result.scenario_timeout = time'(budget);
    return result;
  endfunction

  // Ordered classification intersects the finite domain first and deduplicates all family aliases.
  protected function class_e classify(int unsigned bytes);
    int unsigned m;
    int unsigned a;

    m = definition.mps;
    a = definition.aggregate;
    if (bytes === 1) return MIN;
    if (bytes inside {m-1, m, m+1}) return PACKET_EDGE;
    if (bytes inside {2*m-1, 2*m, 2*m+1, 3*m-1, 3*m, a-1, a, a+1, 2*a-1, 2*a, 2*a+1}) return SERVICE_EDGE;
    if (bytes inside {3,4,5,63,64,65,127,128,129,255,256,257,511,512,513,1023,1024,1025}) return MEMORY_EDGE;
    return OTHER;
  endfunction

  // Randomization is private to construction; the sealed transaction plan cannot be regenerated.
  function void pre_randomize();
    if (!building || sealed) `uvm_fatal("USB_LENGTH_POLICY", "Randomize only while constructing an unsealed finite plan")
  endfunction

  // Count logical bytes, native IRPs, descriptor retirements, DATA packets and poll intervals separately.
  protected function void append_case(usb_direction_e direction, int unsigned bytes, logic [7:0] base,
                                      bit sampled, class_e length_class, int unsigned draw_ordinal);
    case_t entry;

    if ($isunknown({direction, bytes, base}) || !(direction inside {USB_DIRECTION_IN, USB_DIRECTION_OUT}) ||
        !uses_direction(direction) || bytes > domain_max || (bytes === 0 && selected_mode === PACKET_HYBRID) ||
        cases.size() >= limits.logical_operations) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Length plan case is outside its admitted finite domain")
      return;
    end
    entry.direction = direction;
    entry.sampled = sampled;
    // Zero is a guaranteed standalone anchor, not a member of any weighted positive domain.
    entry.length_class = length_class;
    entry.draw_ordinal = draw_ordinal;
    entry.logical_bytes = bytes;
    entry.service_intervals = bytes === 0 ? 1 : (bytes + definition.aggregate - 1) / definition.aggregate;
    entry.native_transfers = entry.service_intervals;
    entry.entries = service_sized_interrupt_requests() && !packet_entries_required(selected_profile, selected_mode) ?
      1 : entry.service_intervals;
    entry.data_packets = bytes === 0 ? 1 : (bytes + definition.mps - 1) / definition.mps;
    entry.armed_bytes = 0;
    entry.footprint_bytes = entry.service_intervals * definition.aggregate;
    for (int unsigned service_index = 0; service_index < entry.service_intervals; service_index++) begin
      int unsigned remaining;
      int unsigned wire_bytes;

      remaining = bytes - service_index * definition.aggregate;
      wire_bytes = remaining > definition.aggregate ? definition.aggregate : remaining;
      entry.armed_bytes += armed_service_bytes(definition, direction, wire_bytes);
    end
    entry.residual_bytes = entry.armed_bytes - bytes;
    entry.payload_base = base;
    entry.capacity = '{default:0};
    cases.push_back(entry);
    planned_payload += 64'(bytes);
  endfunction

  // Keep the original paired anchor ordering and payloads when both directions are enabled.
  protected function void append_directions(int unsigned bytes, logic [7:0] in_base, logic [7:0] out_base);
    if (uses_direction(USB_DIRECTION_IN)) append_case(USB_DIRECTION_IN, bytes, in_base, 1'b0, classify(bytes), 0);
    if (uses_direction(USB_DIRECTION_OUT)) append_case(USB_DIRECTION_OUT, bytes, out_base, 1'b0, classify(bytes), 0);
  endfunction

  // Build once before VIP construction: guaranteed boundaries followed by stratified weighted positive draws.
  function void configure(profile_e profile, mode_e mode, int unsigned count, time enumeration_budget,
                          int unsigned alternate_controls, time access_timeout, bit [1:0] direction_mask = 2'b11);
    uvm_cmdline_processor clp;
    string seed;
    int unsigned original_weights[CLASS_COUNT] = '{10,30,20,20,20};
    usb_capacity_policy capacity_draw;

    if (configuration_started) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Length policy can only be configured once")
      return;
    end
    configuration_started = 1'b1;
    limits = capacity_ledger(profile, count, enumeration_budget, alternate_controls, access_timeout, mode, direction_mask);
    if (limits.logical_operations === 0 || limits.scenario_timeout === 0) return;
    selected_profile = profile;
    selected_mode = mode;
    definition = profile_definition(profile);
    directions = direction_mask;
    domain_max = mode inside {STREAM_HYBRID,HB_CLEAN} ? 3 * definition.aggregate : definition.mps;
    samples = count;
    planned_payload = 0;
    weight_total = 0;
    if (capacity_mode(mode)) begin
      domain_max = definition.aggregate;
      clp = uvm_cmdline_processor::get_inst();
      if (clp.get_arg_value("+ntb_random_seed=", seed) == 0) seed = "NOT_SUPPLIED; see simulator replay header";
      capacity_draw = usb_capacity_policy::type_id::create("capacity_draw");
      capacity_draw.configure(definition.mps, definition.transactions, mode === CAPACITY_OVERFLOW_RANDOM);
      `uvm_info("USB_LENGTH_POLICY",
        $sformatf("%s mode=%s profile=%s directions=%02b samples=%0d seed_arg=%s; constructing independent capacity/wire/footprint plan",
          VERSION, mode.name(), profile.name(), directions, samples, seed), UVM_LOW)
      for (int unsigned draw = 0; draw < samples; draw++) begin
        usb_direction_e direction;
        int unsigned index;

        if (!capacity_draw.randomize()) `uvm_fatal("USB_CAPACITY_POLICY", "Capacity/wire/payload randomization failed; no retry or reroll")
        direction = directions === 2'b01 || (directions === 2'b11 && draw % 2 === 0) ? USB_DIRECTION_IN : USB_DIRECTION_OUT;
        append_case(direction, capacity_draw.wire_bytes, capacity_draw.payload_base, 1'b1, OTHER, draw + 1);
        index = cases.size() - 1;
        cases[index].capacity = '{enabled:1'b1, over_capacity:(mode === CAPACITY_OVERFLOW_RANDOM),
          armed_bytes:capacity_draw.armed_bytes, wire_bytes:capacity_draw.wire_bytes, footprint_bytes:definition.aggregate};
        cases[index].armed_bytes = capacity_draw.armed_bytes;
        // Oversized residual/retirement policy is deliberately unasserted; the capacity record selects reclaim/redzone checking instead.
        cases[index].residual_bytes = 0;
        `uvm_info("USB_CAPACITY_POLICY", $sformatf("Plan draw=%0d/%0d direction=%s armed=%0d wire=%0d footprint=%0d over_capacity=%0b base=%02h",
          draw + 1, samples, direction.name(), capacity_draw.armed_bytes, capacity_draw.wire_bytes,
          definition.aggregate, cases[index].capacity.over_capacity, capacity_draw.payload_base), UVM_LOW)
      end
    end else begin
      for (int unsigned bytes = 1; bytes <= domain_max; bytes++) values[classify(bytes)].push_back(bytes);
      foreach (values[index]) begin
        class_sizes[index] = values[index].size();
        weights[index] = class_sizes[index] === 0 ? 0 : original_weights[index];
        weight_total += weights[index];
      end
      if (weight_total === 0) begin
        `uvm_fatal("USB_LENGTH_POLICY", "Length randomization requires a nonempty weighted domain")
        return;
      end
      clp = uvm_cmdline_processor::get_inst();
      if (clp.get_arg_value("+ntb_random_seed=", seed) == 0) seed = "NOT_SUPPLIED; see simulator replay header";
      `uvm_info("USB_LENGTH_POLICY", $sformatf("%s mode=%s profile=%s directions=%02b M/n/A=%0d/%0d/%0d N=%0d seed_arg=%s budget=%0t",
        VERSION, mode.name(), profile.name(), directions, definition.mps, definition.transactions, definition.aggregate,
        samples, seed, limits.scenario_timeout), UVM_LOW)
      foreach (values[index]) begin
        class_e bucket;
        string domain;

        bucket = class_e'(index);
        domain = bucket === OTHER ? $sformatf("[1:%0d] minus preceding classes", domain_max) : $sformatf("%p", values[index]);
        `uvm_info("USB_LENGTH_POLICY", $sformatf("Class=%s set=%s cardinality=%0d weight=%0d/%0d effective=%0.1f%% empty_removed=%0b",
          bucket.name(), domain, class_sizes[index], weights[index], weight_total, 100.0 * weights[index] / weight_total,
          class_sizes[index] === 0), UVM_LOW)
      end
      if (mode === STANDALONE_ZERO) append_directions(0, 8'h91, 8'h21);
      else begin
        append_directions(definition.mps, 8'h91, 8'h21);
        append_directions(13, 8'hb1, 8'h41);
        append_directions(1, 8'hd1, 8'h61);
        append_directions(definition.mps - 1, 8'hf1, 8'h81);
        if (mode inside {STREAM_HYBRID,HB_CLEAN}) append_directions(definition.mps + 1, 8'h19, 8'ha9);
        if (mode === STREAM_HYBRID) append_directions(2 * definition.mps + 1, 8'h39, 8'hc9);
        if (mode === HB_CLEAN) begin
          append_directions(definition.aggregate - 1, 8'h39, 8'hc9);
          append_directions(definition.aggregate, 8'h59, 8'he9);
          append_directions(definition.aggregate + 1, 8'h79, 8'h09);
          append_directions(2 * definition.aggregate + 1, 8'h99, 8'h29);
        end
        if (mode inside {STREAM_HYBRID,HB_CLEAN}) append_directions(0, 8'hb9, 8'h49);
      end
      building = 1'b1;
      for (int unsigned draw = 0; draw < samples; draw++) begin
        if (!this.randomize()) begin
          building = 1'b0;
          `uvm_fatal("USB_LENGTH_POLICY", "Packet class/index/payload randomization failed; no retry or reroll")
          return;
        end
        append_case(directions === 2'b01 || (directions === 2'b11 && draw % 2 === 0) ? USB_DIRECTION_IN : USB_DIRECTION_OUT,
                    values[random_class][random_index],
                    random_payload, 1'b1, random_class, draw + 1);
      end
      building = 1'b0;
    end
    if (!(64'(cases.size()) === limits.logical_operations) || planned_payload > limits.payload_upper_bound) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Finite packet plan exceeds its count/payload ledger")
      return;
    end
    limits.native_transfers = 0;
    limits.entries = 0;
    limits.data_packets = 0;
    limits.service_intervals = 0;
    foreach (cases[index]) begin
      limits.native_transfers += cases[index].native_transfers;
      limits.entries += cases[index].entries;
      limits.data_packets += cases[index].data_packets;
      limits.service_intervals += cases[index].service_intervals;
    end
    limits.responses = limits.native_transfers;
    sealed = 1'b1;
    `uvm_info("USB_LENGTH_POLICY",
      $sformatf("Plan sealed: anchors=%0d samples=%0d logical/native/responses/entries=%0d/%0d/%0d/%0d bytes=%0d expected_DATA/services=%0d/%0d",
        limits.anchor_operations, samples, cases.size(), limits.native_transfers, limits.responses, limits.entries,
        planned_payload, limits.data_packets, limits.service_intervals), UVM_LOW)
  endfunction

  // Bit0 is IN and bit1 OUT; the test uses this same mask to construct only legal active endpoints.
  function bit uses_direction(usb_direction_e direction);
    return directions[direction === USB_DIRECTION_IN ? 0 : 1];
  endfunction

  // Keep the original PACKET payloads unchanged; stream services add packet-distinct tags.
  function bit tags_packets();
    return selected_mode inside {STREAM_HYBRID,HB_CLEAN,CAPACITY_CLEAN_RANDOM,CAPACITY_OVERFLOW_RANDOM};
  endfunction

  // Identify the explicitly enabled capacity policy for final checked-family totals.
  function bit has_capacity_cases();
    return capacity_mode(selected_mode);
  endfunction

  // Keep the oversized ownership/redzone family distinct from nominal data-integrity checks.
  function bit has_over_capacity_cases();
    return selected_mode === CAPACITY_OVERFLOW_RANDOM;
  endfunction

  // Read-only plan access returns copies, never a mutable queue or operation handle.
  function case_t get_case(int unsigned index);
    case_t result;

    if (!sealed || index >= cases.size()) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Packet plan access requires a sealed valid index")
      return result;
    end
    return cases[index];
  endfunction

  // Return sealed C/W/F for one service, or the unchanged logical interrupt buffer spanning native requests.
  function service_plan_t get_service_plan(int unsigned index, int unsigned service_index, bit logical_interrupt_buffer = 1'b0);
    case_t request;
    service_plan_t result;
    int unsigned remaining;

    result = '{default:0};
    request = get_case(index);
    if (!sealed || service_index >= request.service_intervals || (logical_interrupt_buffer &&
        (!service_sized_interrupt_requests() || service_index != 0 || request.capacity.enabled))) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Service plan requires a sealed valid service or a complete logical interrupt buffer")
      return result;
    end
    result.valid = 1'b1;
    if (logical_interrupt_buffer) begin
      result.wire_bytes = request.logical_bytes;
      result.armed_bytes = request.armed_bytes;
      result.footprint_bytes = request.footprint_bytes;
      result.residual_bytes = request.residual_bytes;
    end else begin
      remaining = request.logical_bytes - service_index * definition.aggregate;
      result.wire_bytes = remaining > definition.aggregate ? definition.aggregate : remaining;
      result.armed_bytes = request.capacity.enabled ? request.capacity.armed_bytes :
        armed_service_bytes(definition, request.direction, result.wire_bytes);
      result.footprint_bytes = request.capacity.enabled ? request.capacity.footprint_bytes : definition.aggregate;
      result.residual_bytes = request.capacity.over_capacity ? 0 : result.armed_bytes - result.wire_bytes;
    end
    return result;
  endfunction

  // Indicate that configuration and the finite plan are complete.
  function bit is_ready();
    return sealed;
  endfunction

  // Return the fixed profile geometry as a value, not mutable policy storage.
  function profile_t get_profile();
    return definition;
  endfunction

  // Identify the selected matrix row for replay diagnostics.
  function profile_e get_profile_id();
    return selected_profile;
  endfunction

  // Return exact sealed-plan counts with conservative pre-environment allocation/time bounds.
  function ledger_t get_ledger();
    return limits;
  endfunction

  // Expose the exact stratified draw count, including an intentional zero sweep.
  function int unsigned sample_count();
    return samples;
  endfunction

  // Bound sequence iteration by the sealed finite plan size.
  function int unsigned case_count();
    return cases.size();
  endfunction

  // Return the exact selected payload sum, distinct from its conservative upper bound.
  function longint unsigned payload_bytes();
    return planned_payload;
  endfunction

  // Distinguish an empty removed class from an admitted but unhit sampled class.
  function int unsigned class_size(class_e bucket);
    return class_sizes[bucket];
  endfunction
endclass
