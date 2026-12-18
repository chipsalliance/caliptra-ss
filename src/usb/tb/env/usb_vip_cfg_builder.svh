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
// Translates usb_env_cfg into the paired Synopsys SVT USB 2.0 configurations:
// the local host installed on the host agent and the remote UTMI device PHY.
// This is the only bench object that names svt_usb_types endpoint values, so
// a VIP change is confined here. usb_env creates it through the factory, so
// a test can override the VIP setup without editing the environment.

class usb_vip_cfg_builder extends uvm_object;
  `uvm_object_utils(usb_vip_cfg_builder)

  // Finite simulation retry allowance; transfer and test deadlines remain independent.
  localparam int unsigned NAK_RETRY_LIMIT = 128;

  // Results of build(); usb_env installs host_cfg and derives the remote PHY
  // configuration from device_phy_cfg.
  svt_usb_agent_configuration host_cfg;
  svt_usb_agent_configuration device_phy_cfg;
  protected usb_speed_e bus_speed = USB_SPEED_HIGH;

  function new(string name = "usb_vip_cfg_builder");
    super.new(name);
  endfunction

  // SVT timing fields are real picoseconds.
  static function real vip_ps(time duration);
    return duration / 1ps;
  endfunction

  // Validate cfg, record its VIP anchors, and build both SVT configurations.
  virtual function void build(usb_env_cfg cfg);
    if (cfg == null) begin
      `uvm_fatal("USB_CFG", "usb_vip_cfg_builder::build() requires a usb_env_cfg")
    end
    cfg.validate();
    cfg.assign_anchor_indices();
    bus_speed = cfg.speed;

    host_cfg = new();
    device_phy_cfg = new();
    configure_topology();
    configure_endpoints(cfg);
    if (cfg.hub_enabled) configure_hub_devices(cfg);
    configure_timers();
    configure_resume_timers(cfg);
    configure_lpm_timers(cfg);
    configure_hs_chirp(cfg);
    configure_tracing();
    configure_coverage();
    // ULPI runs enable the native SVT ULPI protocol checks (svt_usb_physical_ulpi_check).
    // The attribute only enables checking; it does not change VIP behavior.
    host_cfg.usb_20_signal_interface_ulpi = (cfg.phy_if == USB_PHY_ULPI);
    device_phy_cfg.usb_20_signal_interface_ulpi = (cfg.phy_if == USB_PHY_ULPI);
    // Corrupt-PID rejection needs known-exception timeout handling AND the mandatory scoped UTMI silence check.
    // Apply at build time by bench choice; the native attribute is documented dynamic.
    host_cfg.disable_tend_to_end_delay_check_for_expected_timeout = cfg.vip_disable_expected_timeout_check;
    if (cfg.vip_disable_expected_timeout_check) begin
      `uvm_info("USB_BAD_PID_CFG", "Bad-PID rejection disables native expected-timeout handling and engages scoped DUT UTMI checking", UVM_LOW)
    end
    validate_vip_cfgs();
    `uvm_info("USB_CFG", $sformatf("Native USB2 configuration ready: bus=%s host=%s UTMI_capability=%s inactivity=%0.0f ps resume_policy=%s",
      bus_speed.name(), host_cfg.speed.name(), device_phy_cfg.speed.name(), host_cfg.tinactivity, cfg.resume_timing_policy.name()), UVM_LOW)
  endfunction

  // Describe remote identities, not additional PHY drivers. USB SVT's
  // remote_device_cfg and fix_anchors APIs keep hub/port identities separate.
  // Inactive ports retain parked metadata but never receive INIT traffic.
  protected virtual function void configure_hub_devices(usb_env_cfg cfg);
    svt_usb_device_configuration child;
    svt_usb_endpoint_configuration status_endpoint;
    for (int unsigned index = 0; index < 2; index++) begin
      if (!$cast(child, device_phy_cfg.local_device_cfg[0].clone())) begin
        `uvm_fatal("USB_CFG", "Cannot clone downstream USB device configuration")
      end
      child.device_address = cfg.init_parked_address(index);
      child.connected_hub_device_address = cfg.device_address;
      child.hub_port_number = index + 1;
      host_cfg.remote_device_cfg.push_back(child);
    end
    host_cfg.remote_device_cfg_size = host_cfg.remote_device_cfg.size();
    // Reserve a status endpoint manager at build time. This provisional
    // binding is never used for traffic; runtime discovery replaces its
    // metadata without changing native endpoint-manager cardinality.
    status_endpoint = new();
    status_endpoint.ep_number = 1;
    status_endpoint.direction = svt_usb_types::IN;
    status_endpoint.ep_type = svt_usb_types::INTERRUPT;
    status_endpoint.speed = host_cfg.speed;
    status_endpoint.max_packet_size = 1;
    // USB 2.0 5.7.3/11.12.4: the change bitmap alone completes a status-change poll.
    status_endpoint.allow_aligned_transfer_without_zero_length = 1;
    status_endpoint.interval = status_endpoint.get_endpoint_cfg_interval(bus_speed == USB_SPEED_FULL ? 8'hff : 8'd12);
    device_phy_cfg.local_device_cfg[0].endpoint_cfg = '{device_phy_cfg.local_device_cfg[0].endpoint_cfg[0], status_endpoint};
    device_phy_cfg.local_device_cfg[0].num_endpoints = 2;
    `uvm_info("USB_CFG", $sformatf("Hub topology ready: hub_anchor=0 DEV0_anchor=1 DEV1_anchor=2 active_devices=%02b",
      cfg.active_devices), UVM_LOW)
  endfunction

  // One local HS/FS host and one remote upstream peer (device or hub).
  // Both sides use 8-bit USB 2.0 only; the host uses TLM and the remote
  // device connects through UTMI. The device starts at the default address
  // zero for enumeration.
  protected virtual function void configure_topology();
    host_cfg.component_type = svt_usb_types::HOST;
    device_phy_cfg.component_type = svt_usb_types::DEVICE;
    host_cfg.top_layer = svt_usb_agent_configuration::PROTOCOL;
    device_phy_cfg.top_layer = svt_usb_agent_configuration::PROTOCOL;

    host_cfg.local_host_cfg = new();
    host_cfg.local_host_cfg.high_speed_capable = bus_speed != USB_SPEED_FULL;
    host_cfg.local_device_cfg_size = 0;

    device_phy_cfg.local_device_cfg_size = 1;
    device_phy_cfg.local_device_cfg[0] = new();
    device_phy_cfg.local_host_cfg = null;

    // Share the peer descriptions so both sides refer to the same device/host.
    host_cfg.remote_device_cfg_size = device_phy_cfg.local_device_cfg_size;
    host_cfg.remote_device_cfg = device_phy_cfg.local_device_cfg;
    host_cfg.remote_host_cfg = device_phy_cfg.local_host_cfg;
    device_phy_cfg.remote_host_cfg = host_cfg.local_host_cfg;
    device_phy_cfg.remote_device_cfg_size = host_cfg.local_device_cfg_size;

    host_cfg.capability = svt_usb_configuration::PLAIN;
    host_cfg.speed = bus_speed == USB_SPEED_FULL ? svt_usb_types::FS : svt_usb_types::HS;
    host_cfg.usb_20_signal_interface = svt_usb_configuration::USB_20_TLM;
    host_cfg.usb_ss_signal_interface = svt_usb_configuration::NO_SS_IF;
    host_cfg.usb_capability = svt_usb_configuration::USB_20_ONLY;
    host_cfg.utmi_data_width = 8;
    host_cfg.poweron_auto_attach_delay = vip_ps(20us);

    device_phy_cfg.capability = svt_usb_configuration::PLAIN;
    // SVT UTMI support requires HS capability even on a negotiated FS bus.
    device_phy_cfg.speed = svt_usb_types::HS;
    device_phy_cfg.usb_20_signal_interface = svt_usb_configuration::UTMI_IF;
    device_phy_cfg.usb_ss_signal_interface = svt_usb_configuration::NO_SS_IF;
    device_phy_cfg.usb_capability = svt_usb_configuration::USB_20_ONLY;
    device_phy_cfg.utmi_data_width = 8;
    device_phy_cfg.poweron_auto_attach_delay = vip_ps(20us);

    device_phy_cfg.local_device_cfg[0].connected_bus_speed = host_cfg.speed;
    device_phy_cfg.local_device_cfg[0].functionality_support = host_cfg.speed;
    if (bus_speed == USB_SPEED_FULL) begin
      device_phy_cfg.local_device_cfg[0].max_packet_size_0 = `SVT_USB_FS_CONTROL_MAX_PACKET_SIZE;
    end
    device_phy_cfg.local_device_cfg[0].device_address = 0;
    device_phy_cfg.local_device_cfg[0].connected_hub_device_address = 0;
    // The host abort budget must cover a maximum-size FS packet, not only
    // response onset. Native PHY/link turnaround checks remain independent.
    device_phy_cfg.local_device_cfg[0].device_timeout = vip_ps(bus_speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 50us);
  endfunction

  // Fill the VIP's endpoint_cfg[] array at the anchors recorded in cfg.
  protected virtual function void configure_endpoints(usb_env_cfg cfg);
    device_phy_cfg.local_device_cfg[0].num_endpoints = 1 + cfg.generic_endpoint_count();
    // SVT declares its bidirectional control endpoint as IN.
    configure_vip_endpoint(cfg.ep0_in_cfg);
    foreach (cfg.endpoint_cfgs[index]) begin
      configure_vip_endpoint(cfg.endpoint_cfgs[index]);
    end
    `uvm_info("USB_CFG", $sformatf("Applied control endpoint plus %0d generic endpoints: %s", cfg.generic_endpoint_count(), cfg.describe_endpoint_cfgs()), UVM_LOW)
  endfunction

  // Write one SVT endpoint_cfg[] slot.
  protected virtual function void configure_vip_endpoint(usb_endpoint_cfg endpoint);
    svt_usb_endpoint_configuration vip_endpoint;

    if (!endpoint.anchor_index_valid) begin
      `uvm_fatal("USB_CFG", $sformatf("%s has no VIP anchor; call usb_env_cfg::assign_anchor_indices() first", endpoint.convert2string()))
    end
    // Vendor configuration classes are not factory-registered, so new() is
    // used for every SVT object built here.
    vip_endpoint = new();
    vip_endpoint.ep_number = endpoint.ep_number;
    vip_endpoint.direction = (endpoint.direction == USB_DIRECTION_IN) ? svt_usb_types::IN : svt_usb_types::OUT;
    case (endpoint.transfer_type)
      USB_TRANSFER_TYPE_CONTROL:     vip_endpoint.ep_type = svt_usb_types::CONTROL;
      USB_TRANSFER_TYPE_BULK:        vip_endpoint.ep_type = svt_usb_types::BULK;
      USB_TRANSFER_TYPE_INTERRUPT:   vip_endpoint.ep_type = svt_usb_types::INTERRUPT;
      USB_TRANSFER_TYPE_ISOCHRONOUS: vip_endpoint.ep_type = svt_usb_types::ISOCHRONOUS;
      default: `uvm_fatal("USB_CFG", $sformatf("%s uses a transfer type with no SVT mapping in configure_vip_endpoint()", endpoint.convert2string()))
    endcase
    vip_endpoint.interval = endpoint.interval;
    vip_endpoint.max_packet_size = endpoint.max_packet_size;
    vip_endpoint.speed = host_cfg.speed;
    if (endpoint.transfer_type inside {USB_TRANSFER_TYPE_CONTROL, USB_TRANSFER_TYPE_BULK}) begin
      // USB2 8.4.5 defines NAK as flow control (8.5.3.1 for control status), so
      // retain native count-based abort, raised from the SVT default of 10.
      // SVT endpoint configuration reference: max_retry_due_to_nak.
      vip_endpoint.max_retry_due_to_nak = NAK_RETRY_LIMIT;
      `uvm_info("USB_NAK_CFG", $sformatf("%s NAK retry limit=%0d; native device/transfer/test deadlines unchanged",
        endpoint.convert2string(), vip_endpoint.max_retry_due_to_nak), UVM_LOW)
    end
    if (bus_speed == USB_SPEED_FULL &&
        endpoint.transfer_type inside {USB_TRANSFER_TYPE_INTERRUPT, USB_TRANSFER_TYPE_ISOCHRONOUS}) begin
      vip_endpoint.interval = vip_endpoint.get_endpoint_cfg_interval(8'(endpoint.interval));
    end
    if (endpoint.max_burst_size_valid) begin
      vip_endpoint.max_burst_size = endpoint.max_burst_size;
    end
    if (endpoint.isoc_mult_valid) begin
      case (endpoint.isoc_mult)
        0: vip_endpoint.isoc_mult = svt_usb_endpoint_configuration::ISOC_MULT_ZERO;
        1: vip_endpoint.isoc_mult = svt_usb_endpoint_configuration::ISOC_MULT_ONE;
        2: vip_endpoint.isoc_mult = svt_usb_endpoint_configuration::ISOC_MULT_TWO;
        default: `uvm_fatal("USB_CFG", $sformatf("%s has invalid isoc_mult=%0d", endpoint.convert2string(), endpoint.isoc_mult))
      endcase
    end
    if (endpoint.allow_aligned_transfer_without_zero_length) begin
      vip_endpoint.allow_aligned_transfer_without_zero_length = 1;
    end
    // SVT endpoint transfer_log2_transaction controls the native bulk size bound.
    // UNSET deliberately makes no assignment, preserving native macro defaults.
    if (endpoint.transfer_log2_transaction_valid) begin
      vip_endpoint.transfer_log2_transaction = endpoint.transfer_log2_transaction;
      `uvm_info("USB_CFG", $sformatf("%s explicit native transfer_log2_transaction=%0d MPS=%0d",
        endpoint.short_name(), vip_endpoint.transfer_log2_transaction, vip_endpoint.max_packet_size), UVM_LOW)
    end
    device_phy_cfg.local_device_cfg[0].endpoint_cfg[endpoint.anchor_index] = vip_endpoint;
  endfunction

  // Apply the vendor's scaled timer set first, then the bench-specific
  // attach/reset/handshake/inactivity values symmetrically on both sides.
  protected virtual function void configure_timers();
    void'(host_cfg.set_timer_values(svt_usb_configuration::USB_VIP_SCALEDOWN_TIMER_VALUES));
    void'(device_phy_cfg.set_timer_values(svt_usb_configuration::USB_VIP_SCALEDOWN_TIMER_VALUES));
    host_cfg.tsigatt = vip_ps(100us);
    device_phy_cfg.tsigatt = vip_ps(100us);
    host_cfg.tdrst = vip_ps(150us);
    device_phy_cfg.tdrst = vip_ps(150us);
    host_cfg.twtdch = vip_ps(10us);
    device_phy_cfg.twtdch = vip_ps(10us);
    host_cfg.twths = vip_ps(10us);
    device_phy_cfg.twths = vip_ps(10us);
    host_cfg.tinactivity = vip_ps(300us);
    device_phy_cfg.tinactivity = vip_ps(300us);
    if (bus_speed == USB_SPEED_FULL) begin
      // USB 2.0 7.1.7.6: normal 1 ms frame gaps must not enter suspend.
      host_cfg.tinactivity = vip_ps(3ms);
      device_phy_cfg.tinactivity = vip_ps(3ms);
      host_cfg.local_host_cfg.micro_frame_period = vip_ps(125us);
      configure_fs_reset(host_cfg);
      configure_fs_reset(device_phy_cfg);
    end
  endfunction

  // Keep the native scaled reset-check window; pair the candidate drive and
  // integer fields for both agents. Public speed checks remain independent.
  protected function void configure_fs_reset(svt_usb_configuration cfg);
    cfg.tdrst = vip_ps(USB_FS_RESET_DURATION);
    cfg.tdrst_longint = longint'(cfg.tdrst);
    cfg.tdrst_min_longint = longint'(cfg.tdrst_min);
    cfg.tdrst_max_longint = longint'(cfg.tdrst_max);
    if (!((cfg.tdrst >= cfg.tdrst_min && cfg.tdrst <= cfg.tdrst_max) === 1'b1)) begin
      `uvm_fatal("USB_CFG", "Candidate FS reset lies outside the retained native scaled reset-check window")
    end
    `uvm_info("USB_CFG", $sformatf("FS reset profile %s: drive=%0.0f ps retained window=%0.0f..%0.0f ps; native link admission",
      cfg.get_name(), cfg.tdrst, cfg.tdrst_min, cfg.tdrst_max), UVM_LOW)
  endfunction

  // USB 2.0 7.1.7.5 step 8b: the FS bench is built unchanged, then the SVT host
  // speed becomes HS so it answers the device chirp with a short K-J sequence.
  // local_host_cfg.high_speed_capable stays 0 (configure_topology): per the SVT
  // svt_usb_host_configuration reference the bus speed after reset is then FS or
  // LS, never HS, while the host still answers an HS reset chirp. That is the
  // fallback this models. connected_bus_speed stays FS.
  // The FS reset (1500 us) outlasts the DUT TWTFS, so the fallback ends in reset.
  protected virtual function void configure_hs_chirp(usb_env_cfg cfg);
    if (cfg.hs_chirp_kj_pairs < 0) begin
      return;
    end
    host_cfg.speed = svt_usb_types::HS;
    host_cfg.number_of_kj_pairs_suspend = cfg.hs_chirp_kj_pairs;
    device_phy_cfg.number_of_kj_pairs_suspend = cfg.hs_chirp_kj_pairs;
    `uvm_info("USB_CFG", $sformatf("HS chirp fallback: host answers the device chirp with %0d Chirp K-J pairs on every reset; FS bus; reset=%0.0f ps",
      cfg.hs_chirp_kj_pairs, host_cfg.tdrst), UVM_LOW)
  endfunction

  // Apply only the existing resume opt-ins after common timers and before LPM.
  // These accelerated functional profiles are not nominal USB timing signoff.
  protected virtual function void configure_resume_timers(usb_env_cfg cfg);
    svt_usb_configuration resume_cfgs[2];

    case (cfg.resume_timing_policy)
      usb_env_cfg::USB_RESUME_TIMING_DEFAULT: begin end
      usb_env_cfg::USB_RESUME_TIMING_FS_HOST: begin
        if (bus_speed == USB_SPEED_FULL) begin
          apply_downstream_resume_budget(host_cfg);
          apply_downstream_resume_budget(device_phy_cfg);
          host_cfg.enable_sof_during_recovery = 1'b1;
        end
      end
      usb_env_cfg::USB_RESUME_TIMING_L2_REMOTE_WAKE: begin
        resume_cfgs[0] = host_cfg;
        resume_cfgs[1] = device_phy_cfg;
        foreach (resume_cfgs[index]) begin
          // The external DUT is not scaled: retain native upstream 1..15 ms checks.
          resume_cfgs[index].tdrsmup_min = vip_ps(1ms);
          resume_cfgs[index].tdrsmup_max = vip_ps(15ms);
          resume_cfgs[index].tdrsmup = vip_ps(1ms);
          resume_cfgs[index].tdrsmup_min_longint = longint'(vip_ps(1ms));
          resume_cfgs[index].tdrsmup_max_longint = longint'(vip_ps(15ms));
          resume_cfgs[index].tdrsmup_longint = longint'(vip_ps(1ms));
          apply_downstream_resume_budget(resume_cfgs[index]);
        end
        // Software recovery excludes device accesses, not resumed bus framing.
        host_cfg.enable_sof_during_recovery = 1'b1;
      end
      default: `uvm_fatal("USB_CFG", $sformatf("Unsupported resume timing policy %0d", cfg.resume_timing_policy))
    endcase
  endfunction

  // Pair the candidate external-DUT drive/check budget and integer mirrors.
  // Callers retain native scaled recovery and independently qualify DUT admission.
  protected function void apply_downstream_resume_budget(svt_usb_configuration cfg);
    cfg.tdrsmdn = vip_ps(USB_ACCELERATED_HOST_RESUME_BUDGET);
    cfg.tdrsmdn_min = cfg.tdrsmdn;
    cfg.tdrsmdn_nom = cfg.tdrsmdn;
    cfg.tdrsmdn_longint = longint'(cfg.tdrsmdn);
    cfg.tdrsmdn_min_longint = cfg.tdrsmdn_longint;
    cfg.tdrsmdn_nom_longint = cfg.tdrsmdn_longint;
    cfg.block_resume = 1'b0;
    `uvm_info("USB_CFG", $sformatf("Downstream resume configuration: real drive/min/nom=%0.0f/%0.0f/%0.0f ps constraint mirrors=%0d/%0d/%0d ps",
      cfg.tdrsmdn, cfg.tdrsmdn_min, cfg.tdrsmdn_nom, cfg.tdrsmdn_longint, cfg.tdrsmdn_min_longint, cfg.tdrsmdn_nom_longint), UVM_LOW)
  endfunction

  // Apply the selected LPM policy to both peers after the common scaled preset.
  protected virtual function void configure_lpm_timers(usb_env_cfg cfg);
    case (cfg.lpm_timing_policy)
      usb_env_cfg::USB_LPM_TIMING_DEFAULT: begin end
      usb_env_cfg::USB_LPM_TIMING_LEGACY_HIRD1: begin
        restore_legacy_lpm_timers(host_cfg);
        restore_legacy_lpm_timers(device_phy_cfg);
      end
      default: `uvm_fatal("USB_CFG", $sformatf("Unsupported LPM timing policy %0d", cfg.lpm_timing_policy))
    endcase
  endfunction

  // Restore drive and checker limits together; no capability or authorization change.
  // USB 2.0 LPM ECN section 4.9, Table 4-6; SVT configuration tl1* members.
  protected virtual function void restore_legacy_lpm_timers(svt_usb_configuration cfg);
    // The BOS fixture advertises legacy LPM, and host resume sends HIRD=1.
    // SVT's configuration reference requires programming the ECN drive explicitly.
    cfg.select_lpm_errata_mode = 1'b0;
    cfg.tl1hubdrvresume1 = vip_ps(125us);
    cfg.tl1hubdrvresume1_min = vip_ps(124us);
    cfg.tl1hubdrvresume1_max = vip_ps(126us);
    cfg.tl1tokenretry = vip_ps(8us);
    cfg.tl1tokenretry_min = vip_ps(8us);
    cfg.tl1residency = vip_ps(50us);
    cfg.tl1residency_min = vip_ps(50us);
    cfg.tl1residency_max = vip_ps(55us);
    cfg.tl1devdrvresume = vip_ps(50us);
    cfg.tl1devdrvresume_min = vip_ps(50us);
    cfg.tl1hubreflect = vip_ps(30us);
    cfg.tl1hubreflect_min = vip_ps(30us);
    cfg.tl1hubreflect_max = vip_ps(48us);
    cfg.tl1hubdrvresume2 = vip_ps(60us);
    cfg.tl1hubdrvresume2_min = vip_ps(60us);
    cfg.tl1hubdrvresume2_max = vip_ps(990us);
    cfg.tl1exitdevrecovery = vip_ps(10us);
    cfg.tl1exitdevrecovery_min = vip_ps(10us);
    `uvm_info("USB_L1_CFG", $sformatf("Legacy LPM HIRD=1 policy: host drive/check bounds=%0.0f/%0.0f/%0.0f ps",
      cfg.tl1hubdrvresume1, cfg.tl1hubdrvresume1_min, cfg.tl1hubdrvresume1_max), UVM_LOW)
  endfunction

  // Keep large transaction, packet and data trace files opt-in on both peers.
  // Protocol checks and functional coverage are configured independently.
  protected virtual function void configure_tracing();
    bit enabled = $test$plusargs("usb_vip_trace");
    host_cfg.enable_prot_tracing = enabled;
    host_cfg.enable_link_tracing = enabled;
    host_cfg.enable_phys_tracing = enabled;
    host_cfg.enable_phys_reporting = enabled;
    host_cfg.enable_runtime_trace_recording = enabled;
    device_phy_cfg.enable_prot_tracing = enabled;
    device_phy_cfg.enable_link_tracing = enabled;
    device_phy_cfg.enable_phys_tracing = enabled;
    device_phy_cfg.enable_phys_reporting = enabled;
    device_phy_cfg.enable_runtime_trace_recording = enabled;
  endfunction

  // Enable the VIP's built-in protocol and link layer functional coverage on both sides.
  protected virtual function void configure_coverage();
    host_cfg.enable_prot_cov = 1;
    host_cfg.enable_link_cov = 1;
    device_phy_cfg.enable_prot_cov = 1;
    device_phy_cfg.enable_link_cov = 1;
  endfunction

  // Reject vendor-invalid configurations before agent construction.
  protected virtual function void validate_vip_cfgs();
    if (!host_cfg.is_valid() || !device_phy_cfg.is_valid()) begin
      `uvm_fatal("USB_CFG", "USB VIP configuration validation failed")
    end
  endfunction
endclass
