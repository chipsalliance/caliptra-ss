// SPDX-License-Identifier: Apache-2.0

// Immutable packet plans and weighted legal domains; execution/checking stay in existing sequences and VIP.
class usb_length_policy extends uvm_object;
  `uvm_object_utils(usb_length_policy)

  localparam string VERSION = "PACKET_HYBRID_V1";
  localparam int unsigned ANCHOR_COUNT = 8;
  localparam int unsigned DEFAULT_SAMPLES = 8;
  localparam int unsigned MAX_SAMPLES = 32;
  localparam int unsigned CLASS_COUNT = 5;
  localparam time HS_SERVICE_PERIOD = 125us;

  typedef enum {PACKET_HYBRID, STREAM_HYBRID, HB_CLEAN, STANDALONE_ZERO, UPPER_SWEEP} mode_e;
  typedef enum {B64, B512, I64F, I64H, I1024H, S512F, S1024H, HI2, HI3, HS2, HS3} profile_e;
  typedef enum {MIN, PACKET_EDGE, SERVICE_EDGE, MEMORY_EDGE, OTHER} class_e;
  typedef struct packed {bit packet_mode; bit stream_mode; bit hb_mode; bit zero_mode; bit upper_mode;} capabilities_t;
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
    int unsigned native_intended_bytes;
    int unsigned expected_actual_bytes;
    int unsigned packet_bytes;
    int unsigned native_transfers;
    int unsigned responses;
    int unsigned entries;
    int unsigned data_packets;
    int unsigned service_intervals;
    int unsigned armed_bytes;
    int unsigned residual_bytes;
    int unsigned pointer_units;
    logic [7:0] payload_base;
  } case_t;
  typedef struct {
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

  // Advertise future capabilities explicitly as unavailable rather than falling back.
  static function capabilities_t capabilities();
    return '{packet_mode:1'b1, stream_mode:1'b0, hb_mode:1'b0, zero_mode:1'b0, upper_mode:1'b0};
  endfunction

  // Only the four existing ordinary packet profiles are admitted; paired FS ISO retains its 512-byte reservation per direction.
  static function profile_t profile_definition(profile_e profile);
    profile_t result;

    result.transactions = 1;
    result.interval = 1;
    case (profile)
      I64F: begin result.speed = USB_SPEED_FULL; result.transfer_type = USB_TRANSFER_TYPE_INTERRUPT; result.mps = 64; end
      I64H: begin result.speed = USB_SPEED_HIGH; result.transfer_type = USB_TRANSFER_TYPE_INTERRUPT; result.mps = 64; end
      S512F: begin result.speed = USB_SPEED_FULL; result.transfer_type = USB_TRANSFER_TYPE_ISOCHRONOUS; result.mps = 512; end
      S1024H: begin result.speed = USB_SPEED_HIGH; result.transfer_type = USB_TRANSFER_TYPE_ISOCHRONOUS; result.mps = 1024; end
      default: begin
        `uvm_fatal_context("USB_LENGTH_POLICY", "B1 admits only I64F/I64H/S512F/S1024H packet profiles", uvm_pkg::uvm_root::get())
        return result;
      end
    endcase
    result.aggregate = result.mps;
    result.service_period = result.speed === USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : HS_SERVICE_PERIOD;
    return result;
  endfunction

  // Pure widened runtime/allocation arithmetic; the wrapper supplies its existing enumeration/control counts.
  static function ledger_t capacity_ledger(profile_e profile, int unsigned count, time enumeration_budget,
                                           int unsigned alternate_controls, time access_timeout);
    ledger_t result;
    profile_t packet_profile;
    logic [127:0] budget;

    result = '{default:0};
    packet_profile = profile_definition(profile);
    if ($isunknown({count, enumeration_budget, alternate_controls, access_timeout}) ||
        count > MAX_SAMPLES || !(count % 2 === 0) || enumeration_budget === 0 || access_timeout === 0 ||
        (packet_profile.transfer_type === USB_TRANSFER_TYPE_INTERRUPT && !(alternate_controls === 0)) ||
        (packet_profile.transfer_type === USB_TRANSFER_TYPE_ISOCHRONOUS && !(alternate_controls === 2))) begin
      `uvm_fatal_context("USB_LENGTH_POLICY", "Packet ledger requires even N0..32 and finite admitted setup/access bounds", uvm_pkg::uvm_root::get())
      return result;
    end
    result.logical_operations = 64'(ANCHOR_COUNT) + 64'(count);
    result.native_transfers = result.logical_operations;
    result.responses = result.logical_operations;
    result.entries = result.logical_operations;
    result.data_packets = result.logical_operations;
    result.service_intervals = result.logical_operations;
    result.payload_upper_bound = 64'd4 * 64'(packet_profile.mps) + 64'd26 + 64'(count) * 64'(packet_profile.mps);
    result.allocation_bytes = ((64'(packet_profile.mps) + 64'd63) / 64'd64) * 64'd64;
    result.accesses_per_packet = 64'd3 * ((result.allocation_bytes + 64'd128 + 64'd3) / 64'd4) + 64'd32;
    result.operation_timeout = 64'd3 * USB_FS_PERIODIC_TRANSFER_TIMEOUT;
    budget = 128'(enumeration_budget) + 128'(alternate_controls) * 128'(USB_FS_CONTROL_TRANSFER_TIMEOUT) +
      128'(result.logical_operations) * (128'(result.operation_timeout) + 128'(result.accesses_per_packet) * 128'(access_timeout)) +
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

  // Add one positive packet with explicit logical/native/descriptor accounting, not an executing request.
  protected function void append_case(usb_direction_e direction, int unsigned bytes, logic [7:0] base,
                                      bit sampled, class_e length_class, int unsigned draw_ordinal);
    case_t entry;

    if ($isunknown({direction, bytes, base}) || !(direction inside {USB_DIRECTION_IN, USB_DIRECTION_OUT}) ||
        bytes === 0 || bytes > definition.mps || cases.size() >= ANCHOR_COUNT + MAX_SAMPLES) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Packet plan case is outside its admitted positive finite domain")
      return;
    end
    entry.direction = direction;
    entry.sampled = sampled;
    entry.length_class = length_class;
    entry.draw_ordinal = draw_ordinal;
    entry.logical_bytes = bytes;
    entry.native_intended_bytes = bytes;
    entry.expected_actual_bytes = bytes;
    entry.packet_bytes = bytes;
    entry.native_transfers = 1;
    entry.responses = 1;
    entry.entries = 1;
    entry.data_packets = 1;
    entry.service_intervals = 1;
    entry.armed_bytes = direction === USB_DIRECTION_OUT ? definition.mps : bytes;
    entry.residual_bytes = entry.armed_bytes - bytes;
    entry.pointer_units = (bytes + 63) / 64;
    entry.payload_base = base;
    cases.push_back(entry);
    planned_payload += 64'(bytes);
  endfunction

  // Build once before VIP construction: eight stable anchors followed by stratified weighted draws.
  function void configure(profile_e profile, mode_e mode, int unsigned count, time enumeration_budget,
                          int unsigned alternate_controls, time access_timeout);
    uvm_cmdline_processor clp;
    string seed;
    int unsigned domain_total;
    int unsigned original_weights[CLASS_COUNT] = '{10,30,20,20,20};

    if (configuration_started || !(mode === PACKET_HYBRID) || !(profile inside {I64F,I64H,S512F,S1024H})) begin
      `uvm_fatal("USB_LENGTH_POLICY", "B1 requires a fresh PACKET_HYBRID policy; STREAM/HB/zero/upper are unavailable")
      return;
    end
    configuration_started = 1'b1;
    limits = capacity_ledger(profile, count, enumeration_budget, alternate_controls, access_timeout);
    if (limits.logical_operations === 0 || limits.scenario_timeout === 0) return;
    selected_profile = profile;
    selected_mode = mode;
    definition = profile_definition(profile);
    samples = count;
    planned_payload = 0;
    weight_total = 0;
    domain_total = 0;
    for (int unsigned bytes = 1; bytes <= definition.mps; bytes++) values[classify(bytes)].push_back(bytes);
    foreach (values[index]) begin
      class_sizes[index] = values[index].size();
      weights[index] = class_sizes[index] === 0 ? 0 : original_weights[index];
      weight_total += weights[index];
      domain_total += class_sizes[index];
    end
    if (!(domain_total === definition.mps) || !(weight_total === 80) || !(class_sizes[SERVICE_EDGE] === 0)) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Packet disjoint domain/empty-class renormalization is inconsistent")
      return;
    end
    clp = uvm_cmdline_processor::get_inst();
    if (clp.get_arg_value("+ntb_random_seed=", seed) == 0) seed = "NOT_SUPPLIED; see simulator replay header";
    `uvm_info("USB_LENGTH_POLICY", $sformatf("%s scope=PACKET profile=%s M/n/A=%0d/%0d/%0d N=%0d seed_arg=%s budget=%0t capabilities=PACKET_only",
      VERSION, profile.name(), definition.mps, definition.transactions, definition.aggregate, samples, seed, limits.scenario_timeout), UVM_LOW)
    foreach (values[index]) begin
      class_e bucket;
      string domain;

      bucket = class_e'(index);
      domain = bucket === OTHER ? $sformatf("[1:%0d] minus preceding classes", definition.mps) : $sformatf("%p", values[index]);
      `uvm_info("USB_LENGTH_POLICY", $sformatf("Class=%s set=%s cardinality=%0d weight=%0d/%0d effective=%0.1f%% empty_removed=%0b",
        bucket.name(), domain, class_sizes[index], weights[index], weight_total, 100.0 * weights[index] / weight_total, class_sizes[index] === 0), UVM_LOW)
    end
    append_case(USB_DIRECTION_IN, definition.mps, 8'h91, 1'b0, classify(definition.mps), 0);
    append_case(USB_DIRECTION_OUT, definition.mps, 8'h21, 1'b0, classify(definition.mps), 0);
    append_case(USB_DIRECTION_IN, 13, 8'hb1, 1'b0, classify(13), 0);
    append_case(USB_DIRECTION_OUT, 13, 8'h41, 1'b0, classify(13), 0);
    append_case(USB_DIRECTION_IN, 1, 8'hd1, 1'b0, MIN, 0);
    append_case(USB_DIRECTION_OUT, 1, 8'h61, 1'b0, MIN, 0);
    append_case(USB_DIRECTION_IN, definition.mps - 1, 8'hf1, 1'b0, PACKET_EDGE, 0);
    append_case(USB_DIRECTION_OUT, definition.mps - 1, 8'h81, 1'b0, PACKET_EDGE, 0);
    building = 1'b1;
    for (int unsigned draw = 0; draw < samples; draw++) begin
      if (!this.randomize()) begin
        building = 1'b0;
        `uvm_fatal("USB_LENGTH_POLICY", "Packet class/index/payload randomization failed; no retry or reroll")
        return;
      end
      append_case(draw % 2 === 0 ? USB_DIRECTION_IN : USB_DIRECTION_OUT, values[random_class][random_index],
                  random_payload, 1'b1, random_class, draw + 1);
    end
    building = 1'b0;
    if (!(64'(cases.size()) === limits.logical_operations) || planned_payload > limits.payload_upper_bound) begin
      `uvm_fatal("USB_LENGTH_POLICY", "Finite packet plan exceeds its count/payload ledger")
      return;
    end
    sealed = 1'b1;
    `uvm_info("USB_LENGTH_POLICY", $sformatf("Plan sealed: anchors=%0d samples=%0d logical/native/responses/entries=%0d bytes=%0d expected_DATA/services=%0d",
      ANCHOR_COUNT, samples, cases.size(), planned_payload, limits.data_packets), UVM_LOW)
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

  // Return the same pure ledger used for pre-environment timeout selection.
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
