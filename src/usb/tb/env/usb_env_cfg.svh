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
//
//
// Configuration for the compound USB unitbench. usb_base_test creates this
// object, fills its defaults, and publishes it to usb_env through
// uvm_config_db. It holds only bench-level data: the advertised endpoint
// layout, the enumerated device address, the DEV0 endpoint-list placement,
// the LPM and resume timing policies, and the bench-wide timeouts.
// usb_vip_cfg_builder translates it into the Synopsys SVT agent configurations,
// so no VIP type is declared here.

class usb_env_cfg extends uvm_object;
  `uvm_object_utils(usb_env_cfg)

  // Default leaves the shared scaled timers unchanged. Legacy HIRD=1 restores
  // paired drive/checker timing only; discovery and wake authorization are separate.
  typedef enum int {
    USB_LPM_TIMING_DEFAULT,
    USB_LPM_TIMING_LEGACY_HIRD1
  } usb_lpm_timing_policy_e;
  usb_lpm_timing_policy_e lpm_timing_policy = USB_LPM_TIMING_DEFAULT;

  // Resume compatibility is independent of LPM timing. Default keeps the native
  // scaled preset; FS host and L2 remote wake retain their existing opt-ins.
  typedef enum int {
    USB_RESUME_TIMING_DEFAULT,
    USB_RESUME_TIMING_FS_HOST,
    USB_RESUME_TIMING_L2_REMOTE_WAKE
  } usb_resume_timing_policy_e;
  usb_resume_timing_policy_e resume_timing_policy = USB_RESUME_TIMING_DEFAULT;

  // Flag used when disabling expected-timeout in the VIP to engage scoped UTMI
  // silence checking. Note that the VIP knob has impacts on all expectations
  // and should be used with care.
  bit vip_disable_expected_timeout_check = 1'b0;

  // VIP anchor of the control endpoint. SVT requires endpoint_cfg[0] to be
  // the default control endpoint and models it as one bidirectional entry,
  // so both EP0 direction objects carry this anchor.
  localparam int unsigned CONTROL_ANCHOR_INDEX = 0;

  // EPLISTSTART.EP_LIST_PRG holds address bits [31:8], so the endpoint list
  // must start on a 256-byte boundary.
  localparam int unsigned ENDPOINT_LIST_ALIGNMENT = 256;

  // EP0 control endpoint, one object per direction. USB 2.0 fixes EP0 as the
  // default control pipe and the DEV0 endpoint list fixes its OUT, SETUP, and
  // IN entries at the head, so it is held apart from the generic endpoints.
  // The objects share usb_endpoint_cfg with the generic endpoints, so lookup
  // and DUT addressing are uniform.
  usb_endpoint_cfg ep0_out_cfg;
  usb_endpoint_cfg ep0_in_cfg;

  // Generic endpoints (EP1-EP15; bulk, interrupt, or isochronous), in VIP
  // anchor order after the control endpoint. Sequences resolve every endpoint
  // through get_endpoint() rather than literal anchor or physical indices, so
  // this list can be reordered or extended without touching any sequence.
  //
  // usb_base_test fills both with build_endpoint_cfgs() defaults; a test that
  // needs a different layout edits them in usb_base_test::configure_env_cfg()
  // before usb_env builds the VIP configuration.
  usb_endpoint_cfg endpoint_cfgs[$];

  // AXI manager delay randomization for every native and RAL request. A test
  // that needs exact stimulus clears it in configure_env_cfg();
  // +usb_axi_delay_random=0|1 overrides the test, and usb_env writes the
  // resolved value back here before building the managers.
  bit axi_delay_random = 1'b1;

  // AXI bus clock and reset shared by all four managers and both filter
  // policies. usb_env points it at the combo manager VIF; sequences wait on
  // the bus through the helpers below instead of a virtual interface.
  virtual aaxi_intf bus_vif;

  // Negotiated bus selection; translated to vendor types only in the builder.
  usb_speed_e speed = USB_SPEED_HIGH;

  // Hub_bypass device (or upstream hub) address assigned by SET_ADDRESS.
  bit [6:0] device_address = USB_DEFAULT_DEVICE_ADDRESS;

  // Opt-in compound topology; disabled selects hub_bypass. Bit 0 selects DEV0,
  // bit 1 selects DEV1. device_address identifies the hub in this mode;
  // children use the next two addresses. The upper two USB addresses park
  // unenumerated VIP slots.
  bit hub_enabled = 1'b0;
  bit [1:0] active_devices = 2'b01;
  // Common baseline is memory-only; explicit FRONTDOOR remains the programming-coverage/rollback selection.
  usb_hub_image_init_mode_e hub_image_init = USB_HUB_IMAGE_MEMORY;
  usb_hub_image_verify_mode_e hub_image_verify = USB_HUB_IMAGE_LOCAL_MEMORY;

  // Return the address assigned by INIT, independently of DUT reset state.
  function bit [6:0] init_device_address(int unsigned index);
    return hub_enabled ? 7'(int'(device_address) + index + 1) : device_address;
  endfunction

  // Stable VIP slots preserve physical port identity throughout enumeration.
  function int unsigned init_device_anchor(int unsigned index);
    return hub_enabled ? index + 1 : 0;
  endfunction

  // These addresses are never used in USB requests.
  static function bit [6:0] init_parked_address(int unsigned index);
    return 7'(127 - index);
  endfunction

  // DEV0 packet-memory byte offset of the endpoint list (EPLISTSTART).
  logic [31:0] endpoint_list_base = 32'h0000_0000;
  // Optional immutable epoch plan; list/data programming is separate from the CPU-local packet-memory layout.
  usb_address_epoch_cfg address_epochs;
  logic [31:0] address_list_base = 0;
  logic [31:0] address_data_base = 0;
  // Enable reusable DUT-facing DATA/SOF observation only for consumers that publish periodic service expectations.
  bit periodic_observation_enabled;
  string periodic_source_id;
  int unsigned periodic_progress_interval = 16;

  typedef struct packed {
    logic enabled;
    logic [31:0] index;
  } local_placement_policy_t;
  typedef struct {
    longint unsigned aperture;
    longint unsigned window_bytes;
    longint unsigned origin;
  } local_placement_geometry_t;
  local_placement_policy_t local_placement = '0;

  // Resolve the opt-in geometry before narrowing any local byte address.
  function local_placement_geometry_t resolve_local_placement();
    local_placement_geometry_t geometry;

    geometry = '{default:0};
    if ($isunknown(local_placement)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement policy must be known")
    if (!local_placement.enabled) return geometry;
    if (!(local_placement.index inside {[0:2]})) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local origin index must be 0, 1 or 2")
    if ($isunknown({USB_DEV0_RAM_DEPTH, USB_PACKET_RAM_DATA_WIDTH}) ||
        USB_DEV0_RAM_DEPTH == 0 || USB_PACKET_RAM_DATA_WIDTH == 0 || USB_PACKET_RAM_DATA_WIDTH % 8 != 0) begin
      `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Packet RAM geometry must be known, positive and byte divisible")
    end
    if (!(USB_PACKET_RAM_DATA_WIDTH === 64)) begin
      `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Local placement requires the existing 64-bit RAM row access helpers")
    end
    geometry.aperture = (64'(USB_DEV0_RAM_DEPTH) * 64'(USB_PACKET_RAM_DATA_WIDTH)) / 64'd8;
    geometry.window_bytes = ((geometry.aperture / 64'd3) / 64'd256) * 64'd256;
    geometry.origin = 64'(local_placement.index) * geometry.window_bytes;
    if (geometry.aperture > 64'hffff_ffff || geometry.window_bytes == 0 ||
        64'd3 * geometry.window_bytes > geometry.aperture ||
        geometry.origin > geometry.aperture - geometry.window_bytes) begin
      `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Three aligned local windows must fit the representable packet RAM aperture")
    end
    return geometry;
  endfunction

  // Apply only the selected list origin; CPU maps and the data page stay unchanged.
  function void apply_local_placement();
    local_placement_geometry_t geometry;

    geometry = resolve_local_placement();
    if (local_placement.enabled) begin
      endpoint_list_base = 32'(geometry.origin);
      `uvm_info("USB_LOCAL_LAYOUT_CFG", $sformatf("Static local placement index=%0d S=0x%0h W=0x%0h P=0x%0h data_page=0",
        local_placement.index, geometry.aperture, geometry.window_bytes, geometry.origin), UVM_LOW)
    end
  endfunction

  // Bench-wide bounds. Adjust in usb_base_test::configure_env_cfg().
  //   reset_timeout            - usb_env manager reset release
  //   transfer_timeout         - every native and RAL access
  //   vbus_timeout             - VBUS detection before enumeration
  //   link_timeout             - host link enable after attach
  //   control_transfer_timeout - one host control transfer
  //   recovery_transfer_timeout - post-resume/error host transfer and DUT retirement
  time reset_timeout = USB_DEFAULT_RESET_TIMEOUT;
  time transfer_timeout = USB_DEFAULT_TRANSFER_TIMEOUT;
  time vbus_timeout = USB_DEFAULT_VBUS_TIMEOUT;
  time link_timeout = USB_DEFAULT_LINK_TIMEOUT;
  time control_transfer_timeout = USB_DEFAULT_CONTROL_TRANSFER_TIMEOUT;
  time recovery_transfer_timeout = USB_DEFAULT_RECOVERY_TRANSFER_TIMEOUT;

  function new(string name = "usb_env_cfg");
    super.new(name);
  endfunction

  // ---------------------------------------------------------------------------
  // Endpoint configuration construction and lookup
  // ---------------------------------------------------------------------------

  function int unsigned generic_endpoint_count();
    return endpoint_cfgs.size();
  endfunction

  typedef logic [USB_DEV0_NBPHYSEP+1:0] generic_endpoint_mask_t;

  // Return every potentially configured slot from fixture metadata, independent of configuration/alternate state.
  function generic_endpoint_mask_t potential_generic_endpoint_mask();
    generic_endpoint_mask_t mask;

    mask = '0;
    foreach (endpoint_cfgs[index]) begin
      usb_endpoint_cfg endpoint;
      int unsigned physical_index;

      endpoint = endpoint_cfgs[index];
      if (endpoint == null) begin
        `uvm_fatal("USB_INIT_POLICY", $sformatf("Generic policy endpoint metadata %0d is null", index))
        return 'x;
      end
      if ($isunknown({endpoint.ep_number, endpoint.direction, endpoint.transfer_type}) || endpoint.ep_number == 0 || endpoint.ep_number > 15 ||
          !(endpoint.direction inside {USB_DIRECTION_OUT, USB_DIRECTION_IN}) ||
          !(endpoint.transfer_type inside {USB_TRANSFER_TYPE_BULK, USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS})) begin
        `uvm_fatal("USB_INIT_POLICY", $sformatf("Generic policy endpoint metadata %0d has no valid non-control identity", index))
        return 'x;
      end
      physical_index = endpoint.physical_index();
      if (physical_index >= USB_DEV0_NBPHYSEP + 2) begin
        `uvm_fatal("USB_INIT_POLICY", $sformatf("Generic policy endpoint metadata %0d exceeds the implemented slot count", index))
        return 'x;
      end
      if (!(mask[physical_index] === 1'b0)) begin
        `uvm_fatal("USB_INIT_POLICY", $sformatf("Generic policy endpoint metadata duplicates physical slot %0d", physical_index))
        return 'x;
      end
      mask[physical_index] = 1'b1;
    end
    return mask;
  endfunction

  // Append one generic endpoint and hand back its configuration so a caller
  // can adjust any remaining field before the endpoints are applied.
  function usb_endpoint_cfg add_endpoint(usb_endpoint_cfg endpoint);
    if (endpoint == null) begin
      `uvm_fatal("USB_CFG", "Cannot add a null endpoint configuration")
    end
    endpoint_cfgs.push_back(endpoint);
    return endpoint;
  endfunction

  // Build both EP0 direction objects with a shared maximum packet size.
  function void build_control_endpoint_cfgs(int unsigned max_packet_size = `SVT_USB_HS_CONTROL_MAX_PACKET_SIZE);
    ep0_out_cfg = usb_endpoint_cfg::create_endpoint("ep0_control_out", 0, USB_DIRECTION_OUT, USB_TRANSFER_TYPE_CONTROL, max_packet_size, 1, 1'b0, 0);
    ep0_in_cfg = usb_endpoint_cfg::create_endpoint("ep0_control_in", 0, USB_DIRECTION_IN, USB_TRANSFER_TYPE_CONTROL, max_packet_size, 1, 1'b0, 0);
  endfunction

  // The bench's default device: EP0 for enumeration plus a bulk IN/OUT pair
  // on EP1. A test advertises a different device by editing endpoint_cfgs
  // (or overriding this function) without editing any sequence.
  virtual function void build_endpoint_cfgs();
    build_control_endpoint_cfgs();
    endpoint_cfgs.delete();

    void'(add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_bulk_in", 1, USB_DIRECTION_IN, USB_TRANSFER_TYPE_BULK, bulk_max_packet_size())));
    // The device does not require a terminating zero-length packet after a
    // max-packet-aligned bulk OUT transfer; without this the VIP forces one.
    void'(add_endpoint(usb_endpoint_cfg::create_endpoint("ep1_bulk_out", 1, USB_DIRECTION_OUT, USB_TRANSFER_TYPE_BULK, bulk_max_packet_size(), 1, 1'b1)));
  endfunction

  // USB 2.0 sections 5.8.3 and 9.6.6; default bulk size follows bus speed.
  function int unsigned bulk_max_packet_size();
    return speed == USB_SPEED_FULL ? `SVT_USB_FS_BULK_MAX_PACKET_SIZE : `SVT_USB_HS_BULK_MAX_PACKET_SIZE;
  endfunction

  // USB 2.0 5.6.3/5.7.3 reserve nonzero ISO and large HS interrupt bandwidth
  // for a non-default alternate setting. Keep ordinary bulk/interrupt unchanged.
  function bit requires_alternate_setting();
    foreach (endpoint_cfgs[index]) begin
      if (endpoint_cfgs[index].transfer_type == USB_TRANSFER_TYPE_ISOCHRONOUS ||
          (speed == USB_SPEED_HIGH && endpoint_cfgs[index].transfer_type == USB_TRANSFER_TYPE_INTERRUPT &&
           endpoint_cfgs[index].max_packet_size > 64)) return 1'b1;
    end
    return 1'b0;
  endfunction

  // Select before rebuilding endpoint defaults; no DUT register forces speed.
  function void select_full_speed();
    speed = USB_SPEED_FULL;
    build_endpoint_cfgs();
    link_timeout = USB_FS_LINK_TIMEOUT;
    control_transfer_timeout = USB_FS_CONTROL_TRANSFER_TIMEOUT;
    recovery_transfer_timeout = USB_FS_TRANSFER_TIMEOUT;
  endfunction

  // Validate on-wire endpoint semantics independently of VIP-normalized metadata.
  function void validate_packet_size(usb_endpoint_cfg endpoint);
    int unsigned mult;
    bit valid_size;

    mult = endpoint.isoc_mult_valid ? endpoint.isoc_mult : 0;
    valid_size = 1'b0;
    case (endpoint.transfer_type)
      USB_TRANSFER_TYPE_CONTROL:
        valid_size = speed == USB_SPEED_FULL ? endpoint.max_packet_size inside {8, 16, 32, 64} :
                                              endpoint.max_packet_size == `SVT_USB_HS_CONTROL_MAX_PACKET_SIZE;
      USB_TRANSFER_TYPE_BULK:
        valid_size = speed == USB_SPEED_FULL ? endpoint.max_packet_size inside {8, 16, 32, 64} :
                                              endpoint.max_packet_size == `SVT_USB_HS_BULK_MAX_PACKET_SIZE;
      USB_TRANSFER_TYPE_INTERRUPT:
        valid_size = endpoint.max_packet_size inside {[1:1024]} &&
                     (speed != USB_SPEED_FULL || endpoint.max_packet_size <= `SVT_USB_FS_INTR_MAX_PACKET_SIZE);
      USB_TRANSFER_TYPE_ISOCHRONOUS:
        valid_size = endpoint.max_packet_size inside {[1:1024]} &&
                     (speed != USB_SPEED_FULL || endpoint.max_packet_size <= `SVT_USB_FS_ISOC_MAX_PACKET_SIZE);
    endcase
    // USB 2.0 Table 9-14 also constrains HS periodic packet size by multiplier.
    if (!valid_size || mult > 2 || (speed == USB_SPEED_FULL && mult != 0) ||
        (endpoint.transfer_type inside {USB_TRANSFER_TYPE_CONTROL, USB_TRANSFER_TYPE_BULK} && mult != 0) ||
        (speed === USB_SPEED_HIGH && endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS} &&
         ((mult === 1 && endpoint.max_packet_size < 513) || (mult === 2 && endpoint.max_packet_size < 683)))) begin
      `uvm_fatal("USB_CFG", $sformatf("Illegal %s packet size/mult: %s", speed.name(), endpoint.convert2string()))
    end
    if (endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) begin
      if (endpoint.interval == 0 ||
          endpoint.interval > ((speed == USB_SPEED_FULL && endpoint.transfer_type == USB_TRANSFER_TYPE_INTERRUPT) ? 255 : 16)) begin
        `uvm_fatal("USB_CFG", $sformatf("Illegal %s descriptor bInterval: %s", speed.name(), endpoint.convert2string()))
      end
    end else if (endpoint.interval > 255) begin
      `uvm_fatal("USB_CFG", "Descriptor bInterval exceeds one byte")
    end
    if (speed == USB_SPEED_FULL && endpoint.max_burst_size_valid && endpoint.max_burst_size != 0) begin
      `uvm_fatal("USB_CFG", "Ordinary FS endpoints cannot request bursts")
    end
  endfunction

  // ---------------------------------------------------------------------------
  // Validation
  // ---------------------------------------------------------------------------

  // Reject any configuration that cannot be represented before it reaches
  // the VIP or a sequence, so a mistake fails with its own diagnostic rather
  // than as an obscure VIP or CSR symptom.
  function void validate();
    if (address_epochs != null) begin
      if (local_placement.enabled || !(USB_PACKET_RAM_DATA_WIDTH === 64) || !(USB_DEV0_RAM_DEPTH === 8192) ||
          !(USB_EPUB === 32) || !(USB_DAUB === 32) || !(USB_DALB === 17) ||
          !(address_epochs.packet_bytes === bulk_max_packet_size()) ||
          address_epochs.reconfigure_timeout === 0 || address_epochs.reconfigure_timeout > USB_FS_FRAME_PERIOD ||
          address_epochs.command_timeout === 0 || $isunknown({address_list_base,address_data_base}) ||
          (address_list_base & ~usb_address_epoch_cfg::LIST_MASK) != 0 ||
          (address_data_base & ~usb_address_epoch_cfg::DATA_MASK) != 0 ||
          !(endpoint_list_base === (address_list_base & 32'h0000_ffff)))
        `uvm_fatal("USB_ADDRESS_CFG", "Address epochs require the declared compound map, legal base fields and bounded owned reconfiguration")
    end
    if (local_placement.enabled !== 1'b0) begin
      local_placement_geometry_t geometry;

      geometry = resolve_local_placement();
      if ($isunknown(USB_DEV0_NBPHYSEP)) `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Endpoint list geometry must be known")
      if ($isunknown(endpoint_list_base) || !(64'(endpoint_list_base) === geometry.origin)) begin
        `uvm_fatal("USB_LOCAL_LAYOUT_CFG", "Endpoint list must match the selected origin")
      end
    end
    if (!(hub_image_init === USB_HUB_IMAGE_MEMORY) && !(hub_image_init === USB_HUB_IMAGE_FRONTDOOR)) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "Invalid hub image transport enum")
    end
    if (!(hub_image_verify === USB_HUB_IMAGE_LOCAL_MEMORY) && !(hub_image_verify === USB_HUB_IMAGE_FRONTDOOR_READBACK)) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "Invalid hub image verification enum")
    end
    if (hub_image_init === USB_HUB_IMAGE_FRONTDOOR && hub_image_verify === USB_HUB_IMAGE_LOCAL_MEMORY) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "FRONTDOOR requires FRONTDOOR_READBACK")
    end
    if (!(speed inside {USB_SPEED_HIGH, USB_SPEED_FULL})) begin
      `uvm_fatal("USB_CFG", "Only HS and FS are supported")
    end
    if (!hub_enabled && active_devices[1]) begin
      `uvm_fatal("USB_CFG", "DEV1 cannot be upstream-active in hub_bypass topology")
    end
    if (hub_enabled && device_address inside {init_parked_address(0), init_parked_address(1)}) begin
      `uvm_fatal("USB_CFG", "Hub address collides with reserved remote-device parking metadata")
    end
    validate_endpoint_cfgs();
    if (device_address == 0) begin
      `uvm_fatal("USB_CFG", "device_address must be 1-127; address 0 is the default address before SET_ADDRESS")
    end
    if (endpoint_list_base % ENDPOINT_LIST_ALIGNMENT != 0) begin
      `uvm_fatal("USB_CFG", $sformatf("endpoint_list_base 0x%08h is not %0d-byte aligned as EPLISTSTART requires", endpoint_list_base, ENDPOINT_LIST_ALIGNMENT))
    end
    if (64'(endpoint_list_base) + endpoint_list_bytes() > USB_DEV0_RAM_DEPTH * (USB_PACKET_RAM_DATA_WIDTH / 8)) begin
      `uvm_fatal("USB_CFG", $sformatf("endpoint_list_base 0x%08h places the endpoint list beyond DEV0 packet memory", endpoint_list_base))
    end
    if (reset_timeout == 0 || transfer_timeout == 0 || vbus_timeout == 0 || link_timeout == 0 ||
        control_transfer_timeout == 0 || recovery_transfer_timeout == 0) begin
      `uvm_fatal("USB_CFG", $sformatf("Every bench timeout must be nonzero: %s", convert2string()))
    end
  endfunction

  // USB2 configuration + interface(s) + endpoints emitted by the common INIT fixture.
  function int unsigned init_configuration_bytes();
    return 9 + 9 + (requires_alternate_setting() ? 9 : 0) + 7 * endpoint_cfgs.size();
  endfunction

  // Explain fixture-only limits without rejecting otherwise valid generic cfgs.
  function string init_fixture_error();
    if ((!hub_enabled && active_devices !== 2'b01) ||
        (hub_enabled && !(active_devices inside {2'b01, 2'b11}))) begin
      return "Common INIT supports hub_bypass DEV0, hub DEV0, or hub DEV0+DEV1";
    end
    if (hub_enabled && device_address > 123) return "Common hub INIT requires base address 1-123 for its address allocation";
    if (hub_enabled && active_devices[1] &&
        (USB_DEV1_NBPHYSEP != USB_DEV0_NBPHYSEP || USB_DEV1_RAM_DEPTH != USB_DEV0_RAM_DEPTH)) begin
      return "Common INIT shared layout requires equal DEV0/DEV1 endpoint and SRAM geometry";
    end
    if (ep0_out_cfg == null || ep0_in_cfg == null) return "Common INIT requires both control endpoint configurations";
    if (ep0_out_cfg.max_packet_size !== 64 || ep0_in_cfg.max_packet_size !== 64 || init_configuration_bytes() > 64) begin
      return "Common INIT requires 64-byte EP0 and configuration data fitting in 64 bytes";
    end
    return "";
  endfunction

  // Apply generic safety first, then the explicit common initialization profile.
  function void validate_init_fixture();
    string reason;
    validate();
    reason = init_fixture_error();
    if (reason != "") `uvm_fatal("USB_INIT_PROFILE", reason)
    `uvm_info("USB_INIT_PROFILE", $sformatf("Common INIT profile valid: hub=%b active_devices=%02b configuration_bytes=%0d",
      hub_enabled, active_devices, init_configuration_bytes()), UVM_LOW)
  endfunction

  function void validate_endpoint_cfgs();
    bit physical_index_used[int unsigned];

    validate_control_endpoint_cfg(ep0_out_cfg, USB_DIRECTION_OUT);
    validate_control_endpoint_cfg(ep0_in_cfg, USB_DIRECTION_IN);
    if (ep0_out_cfg.max_packet_size != ep0_in_cfg.max_packet_size) begin
      `uvm_fatal("USB_CFG", $sformatf("EP0 OUT and IN maximum packet sizes differ (%0d vs %0d); the control pipe has one size", ep0_out_cfg.max_packet_size, ep0_in_cfg.max_packet_size))
    end

    foreach (endpoint_cfgs[index]) begin
      usb_endpoint_cfg endpoint;
      int unsigned physical_index;

      endpoint = endpoint_cfgs[index];
      if (endpoint == null) begin
        `uvm_fatal("USB_CFG", $sformatf("Generic endpoint configuration entry %0d is null", index))
      end
      if (endpoint.ep_number == 0 || endpoint.ep_number > 15) begin
        `uvm_fatal("USB_CFG", $sformatf("%s must use endpoint number 1-15; EP0 is configured through ep0_out_cfg/ep0_in_cfg", endpoint.convert2string()))
      end
      // DEV0 supports control transfers only on EP0; generic list entries
      // select only generic or periodic handling (Programmer's Guide 4.2.3).
      if (endpoint.transfer_type == USB_TRANSFER_TYPE_CONTROL) begin
        `uvm_fatal("USB_CFG", $sformatf("%s is a control endpoint; only EP0 may use control transfers", endpoint.convert2string()))
      end
      if (endpoint.max_packet_size == 0) begin
        `uvm_fatal("USB_CFG", $sformatf("%s has a zero maximum packet size", endpoint.convert2string()))
      end

      // NBPHYSEP counts only non-EP0 directions; the controller adds the two
      // EP0 halves, giving physical indices 0..NBPHYSEP+1.
      physical_index = endpoint.physical_index();
      if (physical_index >= USB_DEV0_NBPHYSEP + 2) begin
        `uvm_fatal("USB_CFG", $sformatf("%s exceeds the DEV0 physical endpoint count of %0d (NBPHYSEP=%0d plus EP0 OUT/IN)", endpoint.convert2string(), USB_DEV0_NBPHYSEP + 2, USB_DEV0_NBPHYSEP))
      end
      // Common VIP advertises these endpoints on an active downstream DEV1 too.
      // Different bank geometry is legal generically only when each endpoint fits.
      if (hub_enabled && active_devices[1] && physical_index >= USB_DEV1_NBPHYSEP + 2) begin
        `uvm_fatal("USB_CFG", $sformatf("%s exceeds active DEV1 physical endpoint capacity", endpoint.convert2string()))
      end
      if (physical_index_used.exists(physical_index)) begin
        `uvm_fatal("USB_CFG", $sformatf("%s duplicates an endpoint already claiming physical index %0d", endpoint.convert2string(), physical_index))
      end
      physical_index_used[physical_index] = 1'b1;
      validate_packet_size(endpoint);
    end
  endfunction

  // Require one EP0 direction object to describe exactly that direction.
  protected function void validate_control_endpoint_cfg(usb_endpoint_cfg endpoint, usb_direction_e direction);
    string label;

    label = (direction == USB_DIRECTION_IN) ? "ep0_in_cfg" : "ep0_out_cfg";
    if (endpoint == null) begin
      `uvm_fatal("USB_CFG", $sformatf("%s is null; the test must call build_endpoint_cfgs() or build_control_endpoint_cfgs()", label))
    end
    if (endpoint.ep_number != 0 || endpoint.direction != direction || endpoint.transfer_type != USB_TRANSFER_TYPE_CONTROL) begin
      `uvm_fatal("USB_CFG", $sformatf("%s must be EP0 %s CONTROL but is %s", label, (direction == USB_DIRECTION_IN) ? "IN" : "OUT", endpoint.convert2string()))
    end
    if (endpoint.max_packet_size == 0) begin
      `uvm_fatal("USB_CFG", $sformatf("%s has a zero maximum packet size", endpoint.convert2string()))
    end
    validate_packet_size(endpoint);
  endfunction

  // Record each endpoint's VIP anchor: the control endpoint at
  // CONTROL_ANCHOR_INDEX, then the generic endpoints in list order.
  // usb_vip_cfg_builder places each endpoint at exactly this anchor, so the
  // VIP array and the recorded index cannot disagree.
  function void assign_anchor_indices();
    ep0_out_cfg.anchor_index = CONTROL_ANCHOR_INDEX;
    ep0_out_cfg.anchor_index_valid = 1'b1;
    ep0_in_cfg.anchor_index = CONTROL_ANCHOR_INDEX;
    ep0_in_cfg.anchor_index_valid = 1'b1;
    foreach (endpoint_cfgs[index]) begin
      endpoint_cfgs[index].anchor_index = CONTROL_ANCHOR_INDEX + 1 + index;
      endpoint_cfgs[index].anchor_index_valid = 1'b1;
    end
  endfunction

  // Size of the DEV0 endpoint list: two 4-byte words per physical endpoint,
  // counting the two EP0 halves that NBPHYSEP excludes.
  function int unsigned endpoint_list_bytes();
    return (USB_DEV0_NBPHYSEP + 2) * 8;
  endfunction

  // Return the endpoint matching a protocol identity, or null when the bench
  // is not advertising it. EP0 resolves to its direction object, so callers
  // never special-case the control endpoint.
  function usb_endpoint_cfg find_endpoint(int unsigned ep_number, usb_direction_e direction);
    if (ep_number == 0) begin
      return (direction == USB_DIRECTION_IN) ? ep0_in_cfg : ep0_out_cfg;
    end
    foreach (endpoint_cfgs[index]) begin
      if (endpoint_cfgs[index].ep_number == ep_number && endpoint_cfgs[index].direction == direction) begin
        return endpoint_cfgs[index];
      end
    end
    return null;
  endfunction

  // Checked lookup for sequences. Failing here names the requested endpoint
  // and lists what the bench does advertise, so a mismatch is diagnosable
  // without reading the configuration source.
  function usb_endpoint_cfg get_endpoint(int unsigned ep_number, usb_direction_e direction);
    usb_endpoint_cfg endpoint;

    endpoint = find_endpoint(ep_number, direction);
    if (endpoint == null) begin
      `uvm_fatal("USB_CFG", $sformatf("EP%0d %s is not an advertised endpoint. Advertised endpoints: %s", ep_number, (direction == USB_DIRECTION_IN) ? "IN" : "OUT", describe_endpoint_cfgs()))
    end
    return endpoint;
  endfunction

  function string describe_endpoint_cfgs();
    string description;

    description = {(ep0_out_cfg == null) ? "EP0 OUT unset" : ep0_out_cfg.convert2string(), ", ", (ep0_in_cfg == null) ? "EP0 IN unset" : ep0_in_cfg.convert2string()};
    foreach (endpoint_cfgs[index]) begin
      description = {description, ", ", (endpoint_cfgs[index] == null) ? "null" : endpoint_cfgs[index].convert2string()};
    end
    return description;
  endfunction

  // ---------------------------------------------------------------------------
  // uvm_object methods
  // ---------------------------------------------------------------------------

  // Deep copy: endpoint objects are cloned so the copy can be edited without
  // affecting the original.
  virtual function void do_copy(uvm_object rhs);
    usb_env_cfg rhs_cfg;

    super.do_copy(rhs);
    if (!$cast(rhs_cfg, rhs)) begin
      `uvm_fatal("USB_CFG", "do_copy source is not a usb_env_cfg")
    end
    ep0_out_cfg = clone_endpoint(rhs_cfg.ep0_out_cfg);
    ep0_in_cfg = clone_endpoint(rhs_cfg.ep0_in_cfg);
    endpoint_cfgs.delete();
    foreach (rhs_cfg.endpoint_cfgs[index]) begin
      endpoint_cfgs.push_back(clone_endpoint(rhs_cfg.endpoint_cfgs[index]));
    end
    vip_disable_expected_timeout_check = rhs_cfg.vip_disable_expected_timeout_check;
    axi_delay_random = rhs_cfg.axi_delay_random;
    lpm_timing_policy = rhs_cfg.lpm_timing_policy;
    resume_timing_policy = rhs_cfg.resume_timing_policy;
    speed = rhs_cfg.speed;
    device_address = rhs_cfg.device_address;
    hub_enabled = rhs_cfg.hub_enabled;
    active_devices = rhs_cfg.active_devices;
    hub_image_init = rhs_cfg.hub_image_init;
    hub_image_verify = rhs_cfg.hub_image_verify;
    endpoint_list_base = rhs_cfg.endpoint_list_base;
    // The sealed epoch plan is shared read-only; only these current programmed bases change between owned epochs.
    address_epochs = rhs_cfg.address_epochs;
    address_list_base = rhs_cfg.address_list_base;
    address_data_base = rhs_cfg.address_data_base;
    local_placement = rhs_cfg.local_placement;
    reset_timeout = rhs_cfg.reset_timeout;
    transfer_timeout = rhs_cfg.transfer_timeout;
    vbus_timeout = rhs_cfg.vbus_timeout;
    link_timeout = rhs_cfg.link_timeout;
    control_transfer_timeout = rhs_cfg.control_transfer_timeout;
    recovery_transfer_timeout = rhs_cfg.recovery_transfer_timeout;
  endfunction

  protected static function usb_endpoint_cfg clone_endpoint(usb_endpoint_cfg endpoint);
    usb_endpoint_cfg copy;

    if (endpoint == null) begin
      return null;
    end
    if (!$cast(copy, endpoint.clone())) begin
      `uvm_fatal("USB_CFG", "Unable to clone an endpoint configuration")
    end
    return copy;
  endfunction

  virtual function bit do_compare(uvm_object rhs, uvm_comparer comparer);
    usb_env_cfg rhs_cfg;

    if (!$cast(rhs_cfg, rhs)) begin
      return 1'b0;
    end
    if (!super.do_compare(rhs, comparer) ||
        !compare_endpoint(ep0_out_cfg, rhs_cfg.ep0_out_cfg, comparer) ||
        !compare_endpoint(ep0_in_cfg, rhs_cfg.ep0_in_cfg, comparer) ||
        endpoint_cfgs.size() != rhs_cfg.endpoint_cfgs.size() ||
        vip_disable_expected_timeout_check !== rhs_cfg.vip_disable_expected_timeout_check ||
        axi_delay_random != rhs_cfg.axi_delay_random ||
        lpm_timing_policy !== rhs_cfg.lpm_timing_policy ||
        resume_timing_policy !== rhs_cfg.resume_timing_policy ||
        speed != rhs_cfg.speed ||
        device_address != rhs_cfg.device_address ||
        hub_enabled != rhs_cfg.hub_enabled ||
        active_devices !== rhs_cfg.active_devices ||
        hub_image_init !== rhs_cfg.hub_image_init ||
        hub_image_verify !== rhs_cfg.hub_image_verify ||
        endpoint_list_base !== rhs_cfg.endpoint_list_base ||
        address_epochs != rhs_cfg.address_epochs ||
        address_list_base !== rhs_cfg.address_list_base || address_data_base !== rhs_cfg.address_data_base ||
        local_placement !== rhs_cfg.local_placement ||
        reset_timeout != rhs_cfg.reset_timeout ||
        transfer_timeout != rhs_cfg.transfer_timeout ||
        vbus_timeout != rhs_cfg.vbus_timeout ||
        link_timeout != rhs_cfg.link_timeout ||
        control_transfer_timeout != rhs_cfg.control_transfer_timeout ||
        recovery_transfer_timeout != rhs_cfg.recovery_transfer_timeout) begin
      return 1'b0;
    end
    foreach (endpoint_cfgs[index]) begin
      if (!compare_endpoint(endpoint_cfgs[index], rhs_cfg.endpoint_cfgs[index], comparer)) begin
        return 1'b0;
      end
    end
    return 1'b1;
  endfunction

  protected static function bit compare_endpoint(usb_endpoint_cfg lhs, usb_endpoint_cfg rhs, uvm_comparer comparer);
    if (lhs == null || rhs == null) begin
      return lhs == rhs;
    end
    return lhs.compare(rhs, comparer);
  endfunction

  virtual function string convert2string();
    return $sformatf(
      {{"speed=%s axi_delay_random=%0b lpm_timing_policy=%s resume_timing_policy=%s ",
       "device_address=%0d hub=%0b active_devices=%02b image_requested=%s/%s endpoint_list_base=0x%08h ",
       "reset_timeout=%0t transfer_timeout=%0t vbus_timeout=%0t link_timeout=%0t ",
       "control_transfer_timeout=%0t recovery_transfer_timeout=%0t endpoints: %s"}},
      speed.name(),
      axi_delay_random,
      lpm_timing_policy.name(),
      resume_timing_policy.name(),
      device_address,
      hub_enabled,
      active_devices,
      hub_image_init.name(),
      hub_image_verify.name(),
      endpoint_list_base,
      reset_timeout,
      transfer_timeout,
      vbus_timeout,
      link_timeout,
      control_transfer_timeout,
      recovery_transfer_timeout,
      {describe_endpoint_cfgs(), local_placement.enabled ?
        $sformatf(" local_placement=enabled index=%0d", local_placement.index) : "",
        address_epochs != null ? $sformatf(" address_epochs=enabled logical_list=%08h data_page=%08h", address_list_base, address_data_base) : ""}
    );
  endfunction

  virtual function void do_print(uvm_printer printer);
    super.do_print(printer);
    printer.print_string("speed", speed.name());
    printer.print_field_int("axi_delay_random", axi_delay_random, 1, UVM_BIN);
    printer.print_string("lpm_timing_policy", lpm_timing_policy.name());
    printer.print_string("resume_timing_policy", resume_timing_policy.name());
    printer.print_field_int("device_address", device_address, $bits(device_address), UVM_DEC);
    printer.print_field_int("hub_enabled", hub_enabled, 1, UVM_BIN);
    printer.print_field_int("active_devices", active_devices, 2, UVM_BIN);
    printer.print_string("hub_image_init_requested", hub_image_init.name());
    printer.print_string("hub_image_verify_requested", hub_image_verify.name());
    printer.print_field_int("endpoint_list_base", endpoint_list_base, $bits(endpoint_list_base), UVM_HEX);
    printer.print_field_int("local_placement.enabled", local_placement.enabled, 1, UVM_BIN);
    printer.print_field_int("local_placement.index", local_placement.index, 32, UVM_DEC);
    printer.print_field_int("address_epochs.enabled", address_epochs != null, 1, UVM_BIN);
    printer.print_field_int("address_list_base", address_list_base, 32, UVM_HEX);
    printer.print_field_int("address_data_base", address_data_base, 32, UVM_HEX);
    printer.print_time("reset_timeout", reset_timeout);
    printer.print_time("transfer_timeout", transfer_timeout);
    printer.print_time("vbus_timeout", vbus_timeout);
    printer.print_time("link_timeout", link_timeout);
    printer.print_time("control_transfer_timeout", control_transfer_timeout);
    printer.print_time("recovery_transfer_timeout", recovery_transfer_timeout);
    printer.print_object("ep0_out_cfg", ep0_out_cfg);
    printer.print_object("ep0_in_cfg", ep0_in_cfg);
    foreach (endpoint_cfgs[index]) begin
      printer.print_object($sformatf("endpoint_cfgs[%0d]", index), endpoint_cfgs[index]);
    end
  endfunction

  // Wait for count AXI bus clock rising edges; a count of zero returns at once.
  task wait_bus_posedge(int unsigned count = 1);
    repeat (count) @(posedge bus_vif.ACLK);
  endtask

  // Wait for the next AXI bus clock falling edge.
  task wait_bus_negedge();
    @(negedge bus_vif.ACLK);
  endtask

  // Return 1 unless the AXI bus reset is known deasserted.
  function bit bus_in_reset();
    return bus_vif.ARESETn !== 1'b1;
  endfunction
endclass
