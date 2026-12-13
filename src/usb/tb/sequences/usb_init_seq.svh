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
// Replaces the subsystem USB INIT firmware with UVM frontdoor activity. This
// sequence implements the DUT-facing half of the enumeration scenario:
//
//   1. Initialize EP0 packet-memory entries and controller control/interrupt CSRs.
//   2. Start controller reset/EP0 service, wait for VBUS, then enable/connect.
//   3. Run usb_init_host_seq through native link readiness and discovery.
//   4. Service device/configuration discovery, status, address assignment,
//      configuration selection, and configuration readback.
//   5. Require both host-side transfer validation and the final DUT state of
//      the configured device address, advertised configuration, and every
//      expected SETUP packet.
//
// usb_base_seq provides selected-controller CSR RAL, packet-SRAM accesses, and
// the generic endpoint-list and per-endpoint interrupt mechanics. Other
// scenarios that need an enumerated device start this sequence as a child.
// Scenario waits and native accesses are bounded, and each unsupported or
// malformed request fails rather than receiving a fallback response.
class usb_init_seq extends usb_base_seq;
  `uvm_object_utils(usb_init_seq)

  // On EP0 OUT, the second entry word is the SETUP buffer descriptor.
  localparam int unsigned SETUP_ENTRY_SELECT = 1;
  localparam byte unsigned CONFIGURATION_VALUE = 1;
  // USB 2.0 chapter 9 standard descriptor types and lengths.
  localparam byte unsigned DEVICE_DESCRIPTOR_TYPE = 1;
  localparam byte unsigned CONFIGURATION_DESCRIPTOR_TYPE = 2;
  localparam byte unsigned INTERFACE_DESCRIPTOR_TYPE = 4;
  localparam byte unsigned ENDPOINT_DESCRIPTOR_TYPE = 5;
  // USB 2.0 LPM ECN section 3, Table 3-1 and the BOS descriptor format.
  localparam byte unsigned BOS_DESCRIPTOR_TYPE = 15;
  localparam byte unsigned DEVICE_CAPABILITY_DESCRIPTOR_TYPE = 16;
  localparam byte unsigned USB20_EXTENSION_CAPABILITY_TYPE = 2;
  localparam byte unsigned USB20_LPM_ATTRIBUTE = 8'h02;
  localparam int unsigned BOS_DESCRIPTOR_LENGTH = 5;
  localparam int unsigned USB20_EXTENSION_DESCRIPTOR_LENGTH = 7;
  localparam int unsigned DEVICE_DESCRIPTOR_LENGTH = 18;
  localparam int unsigned CONFIGURATION_DESCRIPTOR_LENGTH = 9;
  localparam int unsigned INTERFACE_DESCRIPTOR_LENGTH = 9;
  localparam int unsigned ENDPOINT_DESCRIPTOR_LENGTH = 7;
  localparam byte unsigned ISOCHRONOUS_ENDPOINT_TYPE = 1;
  localparam byte unsigned BULK_ENDPOINT_TYPE = 2;
  localparam byte unsigned INTERRUPT_ENDPOINT_TYPE = 3;
  // USB 2.0 sections 9.4.1, 9.4.5 and 9.6.3.
  localparam logic [15:0] DEVICE_REMOTE_WAKEUP_FEATURE = 16'd1;
  localparam byte unsigned REMOTE_WAKEUP_ATTRIBUTE = 8'h20;
  localparam byte unsigned REMOTE_WAKEUP_STATUS = 8'h02;
  // USB 2.0 Table 9-6 endpoint feature selector and endpoint-recipient request types.
  localparam logic [15:0] ENDPOINT_HALT_FEATURE = 16'd0;
  localparam byte unsigned ENDPOINT_FEATURE_REQUEST_TYPE = 8'h02;
  localparam byte unsigned ENDPOINT_STATUS_REQUEST_TYPE = 8'h82;
  // USB 2.0 9.4.4/9.4.10 interface-recipient standard requests.
  localparam byte unsigned GET_INTERFACE_REQUEST = 8'h0a;
  localparam byte unsigned SET_INTERFACE_REQUEST = 8'h0b;
  localparam byte unsigned GET_INTERFACE_REQUEST_TYPE = 8'h81;
  localparam byte unsigned SET_INTERFACE_REQUEST_TYPE = 8'h01;
  byte unsigned device_descriptor[$];
  byte unsigned configuration_descriptor[$];
  byte unsigned bos_descriptor[$];
  bit lpm_supported;
  bit remote_wakeup_supported;
  bit remote_wakeup_enabled;

  // EP0 packet-memory buffers, as byte offsets from DATABUFSTART (0). A
  // parent scenario may move them before start; they must stay clear of the
  // endpoint list and of any buffer the parent uses itself.
  logic [31:0] setup_buffer_offset = 32'h0000_0100;
  logic [31:0] ep0_out_buffer_offset = 32'h0000_0140;
  logic [31:0] ep0_in_buffer_offset = 32'h0000_0180;

  // The USB virtual sequencer supplies the RAL, memory, and SVT access paths.
  bit completed;

  // Both halves of the control endpoint, resolved from the environment
  // configuration at the start of body().
  usb_endpoint_cfg ep0_out_endpoint;
  usb_endpoint_cfg ep0_in_endpoint;

  // Track protocol state independently from the selected controller CSR fields.
  byte unsigned device_address_shadow;
  byte unsigned current_configuration;
  byte unsigned current_alternate_setting;
  int unsigned serviced_request_count;
  bit host_scenario_completed;
  // Persistent completion notification for software recovery, not host bringup.
  uvm_event dut_ep0_ready;
  bit bus_reset_serviced;
  // Optional persistent service lifetime; the owning sequence supplies its bound.
  uvm_event service_stop;
  time persistent_service_timeout = 1s;
  // An opt-in observation epoch excludes every reset/EP0 service caller.
  protected bit reset_observation_active;
  protected int unsigned reset_recovery_callers;
  protected int unsigned ep0_service_callers;
  protected int unsigned reset_observation_epoch;
  protected time reset_observation_timeout;
  protected process reset_observation_watchdog;

  // Constructs the sequence; body() coordinates DUT and host enumeration.
  function new(string name = "usb_init_seq");
    super.new(name);
  endfunction

  // Copy only static fixture inputs, not protocol shadows, descriptors or completion.
  // Hub callers' inherited fixture defaults are the baseline for their controllers.
  function void copy_fixture_configuration(usb_init_seq source);
    if (source == null) `uvm_fatal("USB_INIT_PROFILE", "Fixture configuration source is null")
    setup_buffer_offset = source.setup_buffer_offset;
    ep0_out_buffer_offset = source.ep0_out_buffer_offset;
    ep0_in_buffer_offset = source.ep0_in_buffer_offset;
    lpm_supported = source.lpm_supported;
    remote_wakeup_supported = source.remote_wakeup_supported;
  endfunction

  // Controller children require their own active bit; coordinators specialize this context check.
  virtual function void validate_init_context();
    if (!p_sequencer.cfg.active_devices[device_index]) begin
      `uvm_fatal("USB_INIT_PROFILE", $sformatf("DEV%0d is not selected for common INIT", device_index))
    end
  endfunction

  // Retain common startup and fixture validation for controllers and coordinators.
  virtual task pre_start();
    super.pre_start();
    p_sequencer.cfg.validate_init_fixture();
    validate_init_context();
  endtask

  // Address follows the selected topology without editing shared cfg.
  function bit [6:0] enumeration_address();
    return p_sequencer.cfg.init_device_address(device_index);
  endfunction

  // Wait before ANY caller can acknowledge status or modify EP0 recovery state.
  task wait_for_reset_observation();
    bit released;

    if (!reset_observation_active) return;
    released = 1'b0;
    `uvm_info("USB_INIT_EPOCH", $sformatf("Recovery caller paused for raw observation epoch %0d", reset_observation_epoch), UVM_LOW)
    fork begin
      fork
        begin
          wait (!reset_observation_active);
          released = 1'b1;
        end
        begin
          #(reset_observation_timeout);
        end
      join_any
      disable fork;
    end join
    if (!released) `uvm_fatal("USB_INIT_EPOCH", "Raw observation did not release the reset/EP0 recovery gate")
  endtask

  // Account nested/direct writer calls so arming cannot bisect pending work.
  task enter_reset_recovery();
    wait_for_reset_observation();
    reset_recovery_callers++;
  endtask

  // Arm only at a retired EP0 boundary; never race an already-running caller.
  task begin_reset_observation(time timeout);
    if (reset_observation_active || reset_recovery_callers != 0 || ep0_service_callers != 0 ||
        dut_ep0_ready == null || timeout == 0) begin
      `uvm_fatal("USB_INIT_EPOCH", "Observation requires quiescent reset/EP0 callers, a readiness event and a positive bound")
    end
    reset_observation_timeout = timeout;
    reset_observation_epoch++;
    reset_observation_active = 1'b1;
    bus_reset_serviced = 1'b0;
    dut_ep0_ready = new($sformatf("dut_ep0_ready_epoch_%0d", reset_observation_epoch));
    `uvm_info("USB_INIT_EPOCH", $sformatf("Armed raw epoch %0d before reset; ALL reset/EP0 recovery callers gated, timeout=%0t",
      reset_observation_epoch, timeout), UVM_LOW)
    fork
      begin
        reset_observation_watchdog = process::self();
        #(reset_observation_timeout);
        `uvm_fatal("USB_INIT_EPOCH", "Raw observation epoch expired before recovery was released")
      end
    join_none
    wait (reset_observation_watchdog != null);
  endtask

  // Release only after the owner has captured native completion and fresh CSR data.
  task end_reset_observation();
    if (!reset_observation_active) `uvm_fatal("USB_INIT_EPOCH", "No active raw observation epoch to release")
    reset_observation_watchdog.kill();
    reset_observation_watchdog = null;
    reset_observation_active = 1'b0;
    `uvm_info("USB_INIT_EPOCH", $sformatf("Raw epoch %0d captured; software recovery may now write", reset_observation_epoch), UVM_LOW)
  endtask

  // Default-no-op extension point, before address/configuration or hardware writes.
  virtual task before_bus_reset_recovery(logic [31:0] command);
  endtask

  // Number of SETUP requests the selected enumeration scenario services.
  virtual function int unsigned expected_setup_request_count();
    return usb_init_host_seq::ENUMERATION_REQUEST_COUNT +
           (p_sequencer.cfg.requires_alternate_setting() ? usb_init_host_seq::ALTERNATE_SELECTION_REQUEST_COUNT : 0);
  endfunction

  // USB 2.0 sections 9.6.1, 9.6.3, 9.6.5 and 9.6.6. This device fixture
  // exposes one bus-powered, vendor-specific interface containing its endpoints.
  virtual function void build_descriptors();
    int unsigned total_length;

    total_length = p_sequencer.cfg.init_configuration_bytes();
    // One EP0 IN entry returns each response; hardware splits it into 64-byte packets.
    if (ep0_in_endpoint.max_packet_size != 64 || total_length > USB_INIT_EP0_IN_BUFFER_BYTES) begin
      `uvm_fatal("USB_INIT_SEQ", "Descriptor fixture requires 64-byte EP0 and configuration data fitting the EP0 IN buffer")
    end
    device_descriptor = '{
      DEVICE_DESCRIPTOR_LENGTH, DEVICE_DESCRIPTOR_TYPE, lpm_supported ? 8'h01 : 8'h00, 8'h02, 0, 0, 0, 64,
      0, 0, 0, 0, 8'h00, 8'h01, 0, 0, 0, 1
    };
    configuration_descriptor = '{
      CONFIGURATION_DESCRIPTOR_LENGTH, CONFIGURATION_DESCRIPTOR_TYPE,
      8'(total_length), 8'(total_length >> 8), 1, CONFIGURATION_VALUE, 0,
      8'h80 | (remote_wakeup_supported ? REMOTE_WAKEUP_ATTRIBUTE : 8'h00), 50,
      INTERFACE_DESCRIPTOR_LENGTH, INTERFACE_DESCRIPTOR_TYPE,
      0, 0, p_sequencer.cfg.requires_alternate_setting() ? 8'h00 : 8'(p_sequencer.cfg.endpoint_cfgs.size()), 8'hff, 0, 0, 0
    };
    if (p_sequencer.cfg.requires_alternate_setting()) begin
      // Alternate zero consumes no bandwidth; SET_INTERFACE selects these
      // endpoints before the parent scenario arms any non-control transfer.
      configuration_descriptor = {configuration_descriptor, INTERFACE_DESCRIPTOR_LENGTH, INTERFACE_DESCRIPTOR_TYPE,
                                  8'h00, 8'h01, 8'(p_sequencer.cfg.endpoint_cfgs.size()), 8'hff, 8'h00, 8'h00, 8'h00};
      `uvm_info("USB_INIT_SEQ", $sformatf("Advertising zero-bandwidth alternate 0 and active alternate 1: endpoints=%0d bytes=%0d",
        p_sequencer.cfg.endpoint_cfgs.size(), total_length), UVM_LOW)
    end
    bos_descriptor = '{
      BOS_DESCRIPTOR_LENGTH, BOS_DESCRIPTOR_TYPE,
      8'(BOS_DESCRIPTOR_LENGTH + USB20_EXTENSION_DESCRIPTOR_LENGTH), 8'h00, 8'h01,
      USB20_EXTENSION_DESCRIPTOR_LENGTH, DEVICE_CAPABILITY_DESCRIPTOR_TYPE,
      USB20_EXTENSION_CAPABILITY_TYPE, USB20_LPM_ATTRIBUTE, 8'h00, 8'h00, 8'h00
    };
    foreach (p_sequencer.cfg.endpoint_cfgs[endpoint_index]) begin
      usb_endpoint_cfg endpoint;
      byte unsigned attributes;
      int unsigned packet_size;
      int unsigned additional_transactions;

      endpoint = p_sequencer.cfg.endpoint_cfgs[endpoint_index];
      if (endpoint == null) begin
        `uvm_fatal("USB_INIT_SEQ", "Null endpoint in descriptor fixture")
      end
      additional_transactions = endpoint.isoc_mult_valid ? endpoint.isoc_mult : 0;
      case (endpoint.transfer_type)
        USB_TRANSFER_TYPE_BULK: attributes = BULK_ENDPOINT_TYPE;
        USB_TRANSFER_TYPE_INTERRUPT: attributes = INTERRUPT_ENDPOINT_TYPE;
        USB_TRANSFER_TYPE_ISOCHRONOUS: attributes = ISOCHRONOUS_ENDPOINT_TYPE;
        default: `uvm_fatal("USB_INIT_SEQ", "Only non-control endpoints belong in the interface descriptor")
      endcase
      p_sequencer.cfg.validate_packet_size(endpoint);
      // isoc_mult represents wMaxPacketSize[12:11] in USB 2.0; max_burst_size
      // belongs to the USB 3.0 companion descriptor and is not encoded here.
      packet_size = endpoint.max_packet_size | (additional_transactions << 11);
      configuration_descriptor.push_back(ENDPOINT_DESCRIPTOR_LENGTH);
      configuration_descriptor.push_back(ENDPOINT_DESCRIPTOR_TYPE);
      configuration_descriptor.push_back(8'(endpoint.ep_number) |
                                         (endpoint.direction == USB_DIRECTION_IN ? 8'h80 : 8'h00));
      configuration_descriptor.push_back(attributes);
      configuration_descriptor.push_back(8'(packet_size));
      configuration_descriptor.push_back(8'(packet_size >> 8));
      configuration_descriptor.push_back(8'(endpoint.interval));
    end
  endfunction

  // USB 2.0 9.4.1/9.4.5/9.4.9: wIndex names the endpoint (bit 7 direction, bits 3:0
  // number). Only configured bulk endpoints carry the Halt feature here: interrupt
  // entries use bit 27 as RF (PG 4.2.3), so the TV=0 toggle reset would change their type.
  function usb_endpoint_cfg halt_feature_endpoint(logic [15:0] index);
    usb_endpoint_cfg endpoint;
    if (current_configuration == 0 || index[15:8] != 0 || index[6:4] != 0 || index[3:0] == 0) begin
      return null;
    end
    endpoint = p_sequencer.cfg.find_endpoint(index[3:0], index[7] ? USB_DIRECTION_IN : USB_DIRECTION_OUT);
    if (endpoint == null || endpoint.transfer_type != USB_TRANSFER_TYPE_BULK) begin
      return null;
    end
    return endpoint;
  endfunction

  // USB 2.0 9.4.5: a halted endpoint returns STALL, and ClearFeature(ENDPOINT_HALT)
  // always reinitializes the data toggle to DATA0. PG 4.2.3: STALL is sent only while
  // Active=0, and TR loads TV into the hardware toggle on the next endpoint access.
  // EPINUSE selects the entry hardware uses next, so only that entry gets TR; a TR
  // left on the other entry of a double-buffered endpoint would restart at DATA0 again.
  task apply_endpoint_halt(usb_endpoint_cfg endpoint, bit halt);
    logic [31:0] in_use;
    int unsigned selected;

    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, in_use);
    selected = (in_use & endpoint.csr_bit_mask()) != 0;
    for (int unsigned buffer_select = 0; buffer_select < 2; buffer_select++) begin
      usb_ep_entry_t entry;

      read_endpoint_entry(endpoint, entry, buffer_select);
      if (entry.active !== 1'b0) begin
        `uvm_fatal("USB_EP_POLICY_OWNERSHIP",
          $sformatf("Halt change requires software-owned %s buffer %0d; Active-state recovery is unsupported: %s",
            endpoint.short_name(), buffer_select, describe_entry(entry)))
      end
      entry.stall = halt;
      if (!halt) begin
        entry.toggle_reset = buffer_select == selected;
        if (buffer_select == selected) begin
          entry.toggle_value = 1'b0;
        end
      end
      write_endpoint_entry(endpoint, entry, buffer_select);
    end
    `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d %s Halt=%0b%s", device_index, endpoint.short_name(), halt,
      halt ? "" : "; data toggle reset to DATA0"), UVM_LOW)
  endtask

  // Preserve the protocol-owned address shadow whenever DEVCMDSTAT is written.
  task write_devcmdstat(logic [31:0] value);
    uvm_reg_field dev_addr_field;
    logic [31:0] dev_addr_mask;

    enter_reset_recovery();
    dev_addr_field = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR;
    dev_addr_mask = ral_field_mask(dev_addr_field);
    value = (value & ~dev_addr_mask) | ral_field_value(dev_addr_field, device_address_shadow);
    ral_write32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, value);
    reset_recovery_callers--;
  endtask

  // Arm EP0 OUT for the next SETUP packet and clear both control-transfer
  // descriptor words used for OUT status and IN data stages.
  task initialize_ep0_entries();
    enter_reset_recovery();
    write_endpoint_entry(ep0_out_endpoint, endpoint_entry(1'b1, 1'b0, 8, ep0_out_buffer_offset));
    write_endpoint_entry(ep0_out_endpoint, endpoint_entry(1'b0, 1'b0, 0, setup_buffer_offset), SETUP_ENTRY_SELECT);
    write_endpoint_entry(ep0_in_endpoint, endpoint_entry(1'b0, 1'b0, 0, ep0_in_buffer_offset));
    reset_recovery_callers--;
  endtask

  // Apply Guide 4.1/5 to advertised buffers; initialization keeps unused words Disabled.
  // Caller serializes rearms with this task. Read once to preserve descriptor fields
  // and change Disabled only while software owns the word; Active-state recovery
  // remains unsupported. applied is true only after all required writes complete.
  // USB 2.0 9.1.1.5/9.4.5: bus reset, SetConfiguration and SetInterface clear Halt,
  // and a configuration event restores DATA0. Guide 5 uses the halt-clear
  // procedure (TR=1, TV=0 on the EPINUSE-selected entry, as apply_endpoint_halt);
  // bus reset already cleared the hardware toggle, so TR is set only for a
  // bulk endpoint still at DATA1, and any other bulk TR is cleared. Periodic
  // entries use bit 27 as RF, so a periodic toggle reset is unsupported.
  task update_generic_endpoint_policy(byte unsigned configuration, byte unsigned alternate, output bit applied);
    bit endpoints_enabled;
    logic [31:0] toggles;
    logic [31:0] in_use;

    applied = 1'b0;
    enter_reset_recovery();
    endpoints_enabled = configuration != 0 &&
                        (!p_sequencer.cfg.requires_alternate_setting() || alternate != 0);
    `uvm_info("USB_INIT_SEQ", $sformatf("Applying generic endpoint policy: configuration=%0d alternate=%0d endpoints_enabled=%0b advertised_endpoints=%0d",
      configuration, alternate, endpoints_enabled, p_sequencer.cfg.endpoint_cfgs.size()), UVM_LOW)
    toggles = 32'h0;
    in_use = 32'h0;
    if (endpoints_enabled) begin
      ral_read32("EPTOGGLE", p_sequencer.reg_model.combo.dev0_csr.EPTOGGLE, toggles);
      ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, in_use);
    end
    foreach (p_sequencer.cfg.endpoint_cfgs[endpoint_index]) begin
      usb_endpoint_cfg endpoint;
      bit reset_toggle;
      int unsigned selected;

      endpoint = p_sequencer.cfg.endpoint_cfgs[endpoint_index];
      reset_toggle = (toggles & endpoint.csr_bit_mask()) != 0;
      selected = (in_use & endpoint.csr_bit_mask()) != 0;
      if (reset_toggle && endpoint.transfer_type == USB_TRANSFER_TYPE_INTERRUPT) begin
        `uvm_fatal("USB_EP_POLICY_TOGGLE",
          $sformatf("Configuration toggle reset of periodic %s is unsupported: EPTOGGLE=0x%08h", endpoint.short_name(), toggles))
        reset_recovery_callers--;
        return;
      end
      reset_toggle &= endpoint.transfer_type == USB_TRANSFER_TYPE_BULK;
      for (int unsigned buffer_select = 0; buffer_select < 2; buffer_select++) begin
        usb_ep_entry_t entry;
        usb_ep_entry_t updated;

        read_endpoint_entry(endpoint, entry, buffer_select);
        updated = entry;
        updated.disabled = !endpoints_enabled;
        updated.stall = 1'b0;
        if (endpoint.transfer_type == USB_TRANSFER_TYPE_BULK) begin
          // Only the selected entry may hold a pending reset; a stale TR on the
          // other entry would reset the toggle again after its first packet.
          updated.toggle_reset = reset_toggle && buffer_select == selected;
          if (updated.toggle_reset) begin
            updated.toggle_value = 1'b0;
          end
        end
        if (updated === entry) begin
          continue;
        end
        if (entry.active !== 1'b0) begin
          `uvm_fatal("USB_EP_POLICY_OWNERSHIP",
            $sformatf("Endpoint policy change requires software-owned %s buffer %0d; Active-state recovery is unsupported: %s",
              endpoint.short_name(), buffer_select, describe_entry(entry)))
          reset_recovery_callers--;
          return;
        end
        write_endpoint_entry(endpoint, updated, buffer_select);
      end
    end
    applied = 1'b1;
    `uvm_info("USB_INIT_SEQ", "Generic endpoint policy applied; unused buffers remain disabled and EP0 unchanged", UVM_LOW)
    reset_recovery_callers--;
  endtask

  // Prepare packet memory and interrupt service while the controller is disconnected.
  task initialize_controller();
    logic [31:0] interrupt_enable_value;
    logic [31:0] list_start;
    usb_ep_entry_t disabled_entry;

    enter_reset_recovery();
    interrupt_enable_value = ral_field_value(
                               p_sequencer.reg_model.combo.dev0_csr.INTEN.EP_INT_EN,
                               ep0_out_endpoint.csr_bit_mask() | ep0_in_endpoint.csr_bit_mask()
                             ) |
                             ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTEN.DEV_INT_EN);
    `uvm_info("USB_INIT_SEQ", $sformatf("Initializing DEV%0d endpoint list and control registers", device_index), UVM_LOW)
    device_address_shadow = 0;
    current_configuration = 0;
    current_alternate_setting = 0;
    remote_wakeup_enabled = 1'b0;
    initialize_ep0_entries();
    // Compound guide 4.1/5: all generic buffers start Disabled, not merely inactive.
    disabled_entry = '0;
    disabled_entry.disabled = 1'b1;
    write32(device_sram_target(), endpoint_list_base() + 32'h00c, 0);
    for (logic [31:0] offset = 32'h010; offset < p_sequencer.cfg.endpoint_list_bytes(); offset += 4) begin
      write32(device_sram_target(), endpoint_list_base() + offset, disabled_entry);
    end

    // Hardware keeps only EPLISTSTART[31:8] and DATABUFSTART[31:17]
    // (usbhsd.rdl EP_LIST_PRG, DA_BUF with DALB = 17).
    list_start = programmed_ep_list_start();
    if (list_start[7:0] !== 8'h0 || data_buffer_start[16:0] !== 17'h0) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("DEV%0d EPLISTSTART 0x%08h must be 256-byte and DATABUFSTART 0x%08h 128-KiB aligned",
        device_index, list_start, data_buffer_start))
    end
    ral_write32("EPLISTSTART", p_sequencer.reg_model.combo.dev0_csr.EPLISTSTART, list_start);
    ral_write32("DATABUFSTART", p_sequencer.reg_model.combo.dev0_csr.DATABUFSTART, data_buffer_start);
    ral_write32("INTEN", p_sequencer.reg_model.combo.dev0_csr.INTEN, interrupt_enable_value);
    ral_write32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT,
      device_index == 0 ? USB_DEV0_ROUTE_MASK : USB_DEV1_ROUTE_MASK);
    `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d packet memory and interrupts prepared; starting service before connection", device_index), UVM_LOW)
    reset_recovery_callers--;
  endtask

  // Connect only after preparation and service startup. SVT owns automatic PHY
  // attachment and its configured delay; do not mirror that delay in controller code.
  task connect_controller();
    logic [31:0] command;
    logic [31:0] enable_connect_value;
    logic [31:0] vbus_mask;
    bit vbus_detected;
    bit ulpi_attach;

    enter_reset_recovery();
    // In hub mode usb_hub_init_seq already selected ULPI and attached the
    // upstream port, which may now be in HS with TermSelect=0.
    ulpi_attach = (p_sequencer.cfg.phy_if == USB_PHY_ULPI) && !p_sequencer.cfg.hub_enabled;
    if (ulpi_attach) begin
      // Keep the receiver awake for the first VBUS RXCMD while still detached;
      // the enable/connect write below clears FORCE_NEEDCLK again.
      write_devcmdstat(ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.FORCE_NEEDCLK));
      select_phy_if();
    end
    enable_connect_value = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_EN) |
                           ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DCON);
    if (lpm_supported) enable_connect_value |= ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.LPM_SUP);
    vbus_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.VBUS_DEBOUNCED);

    vbus_detected = 1'b0;
    `uvm_info("USB_INIT_SEQ", "Waiting for VBUS_DEBOUNCED", UVM_LOW)
    fork begin
      fork
        begin
          do begin
            ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
            if (!((command & vbus_mask) === vbus_mask)) begin
              // Pace VBUS polling while native PHY attachment/debounce completes.
              #100ns;
            end
          end while (!((command & vbus_mask) === vbus_mask));
          vbus_detected = 1'b1;
        end
        begin
          #(p_sequencer.cfg.vbus_timeout);
        end
      join_any
      disable fork;
    end join
    if (!vbus_detected) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("VBUS was not detected within %0t", p_sequencer.cfg.vbus_timeout))
    end

    `uvm_info("USB_INIT_SEQ", "VBUS detected with service active; enabling DEV_EN/DCON for native link bring-up", UVM_LOW)
    if (ulpi_attach) begin
      // Do not drop the clock request before DCON crosses into the link. A
      // momentary gap requests ULPI low power during the attach writes.
      write_devcmdstat(enable_connect_value | ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.FORCE_NEEDCLK));
      wait_ulpi_fs_termination();
    end
    write_devcmdstat(enable_connect_value);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if (!((command & enable_connect_value) === enable_connect_value)) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("Device did not enable/connect; DEVCMDSTAT=0x%08h", command))
    end
    `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d connected; concurrent service handles reset while the host waits for native ENABLED", device_index), UVM_LOW)
    reset_recovery_callers--;
  endtask

  // Acknowledge a detected USB reset, restore address/configuration protocol
  // state, and rearm EP0 before the next SETUP packet.
  virtual task handle_bus_reset(logic [31:0] command);
    logic [31:0] dev_addr_mask;
    logic [31:0] reset_change_mask;
    bit policy_applied;

    enter_reset_recovery();
    dev_addr_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR);
    reset_change_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C);
    if (!(command & reset_change_mask)) begin
      reset_recovery_callers--;
      return;
    end
    before_bus_reset_recovery(command);
    bus_reset_serviced = 1'b0;
    `uvm_info("USB_INIT_SEQ", "Handling USB bus reset", UVM_LOW)
    device_address_shadow = 0;
    current_configuration = 0;
    current_alternate_setting = 0;
    remote_wakeup_enabled = 1'b0;
    write_devcmdstat(command | reset_change_mask);
    update_generic_endpoint_policy(current_configuration, current_alternate_setting, policy_applied);
    if (!policy_applied) begin
      reset_recovery_callers--;
      return;
    end
    initialize_ep0_entries();
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    command &= ~dev_addr_mask;
    write_devcmdstat(command);
    dut_ep0_ready.trigger();
    `uvm_info("USB_INIT_SEQ", "USB reset handled and EP0 rearmed; controller service continues", UVM_LOW)
    bus_reset_serviced = 1'b1;
    reset_recovery_callers--;
  endtask

  // Decode the two little-endian words written by hardware into the EP0 SETUP
  // buffer into the standard eight-byte request fields.
  task read_setup_packet(
    output byte unsigned request_type,
    output byte unsigned request,
    output logic [15:0] value,
    output logic [15:0] index,
    output logic [15:0] length
  );
    logic [31:0] word0;
    logic [31:0] word1;

    read32(device_sram_target(), buffer_address(setup_buffer_offset), word0);
    read32(device_sram_target(), buffer_address(setup_buffer_offset + 4), word1);
    request_type = word0[7:0];
    request = word0[15:8];
    value = word0[31:16];
    index = word1[15:0];
    length = word1[31:16];
  endtask

  // Called before each EP0 data/status buffer is handed to hardware: EP0 IN
  // data (zero_length = 0), EP0 IN zero-length status, or EP0 OUT. Default: no
  // delay. A derived service can hold the arm so the host meets a NAK first.
  virtual task before_ep0_arm(usb_direction_e direction, bit zero_length);
  endtask

  // Populate the EP0 IN buffer and transfer ownership to hardware for a
  // bounded data-stage response.
  task send_ep0_data(byte unsigned data_bytes[$], int unsigned byte_count);
    logic [31:0] word;

    before_ep0_arm(USB_DIRECTION_IN, 1'b0);
    enter_reset_recovery();
    // EP0 IN NBytes (PG 4.2.2) may exceed the 64-byte maximum packet: usb_dma keeps
    // the entry active and subtracts one maximum packet per transaction.
    if (byte_count == 0 || byte_count > data_bytes.size() || byte_count > USB_INIT_EP0_IN_BUFFER_BYTES) begin
      `uvm_fatal("USB_INIT_SEQ", "Invalid EP0 data response length")
    end
    check_buffer_clear_of_endpoint_list("EP0 IN response", ep0_in_buffer_offset, ((byte_count + 3) / 4) * 4);
    // Unused lanes of a partial final word are written as zero.
    for (int unsigned byte_index = 0; byte_index < byte_count; byte_index += 4) begin
      word = 0;
      for (int unsigned lane = 0; lane < 4 && byte_index + lane < byte_count; lane++) begin
        word[lane * 8 +: 8] = data_bytes[byte_index + lane];
      end
      write32(device_sram_target(), buffer_address(ep0_in_buffer_offset + byte_index), word);
    end
    write_endpoint_entry(ep0_in_endpoint, endpoint_entry(1'b1, 1'b0, byte_count, ep0_in_buffer_offset));
    reset_recovery_callers--;
  endtask

  // Arm a zero-length EP0 IN packet for a no-data request, without waiting for
  // USB completion; the host sequence validates that completion separately.
  task send_ep0_zlp();
    before_ep0_arm(USB_DIRECTION_IN, 1'b1);
    enter_reset_recovery();
    write_endpoint_entry(ep0_in_endpoint, endpoint_entry(1'b1, 1'b0, 0, ep0_in_buffer_offset));
    reset_recovery_callers--;
  endtask

  // Return EP0 OUT ownership to hardware for the next status or SETUP packet.
  task arm_ep0_out();
    before_ep0_arm(USB_DIRECTION_OUT, 1'b1);
    enter_reset_recovery();
    write_endpoint_entry(ep0_out_endpoint, endpoint_entry(1'b1, 1'b0, 0, ep0_out_buffer_offset));
    reset_recovery_callers--;
  endtask

  // Acknowledge the SETUP latch while preserving the shadowed device address.
  task clear_setup_bit();
    logic [31:0] command;
    logic [31:0] setup_mask;

    enter_reset_recovery();
    setup_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.SETUP);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    write_devcmdstat(command | setup_mask);
    reset_recovery_callers--;
  endtask

  // Validate and service one latched standard device request. Each supported
  // request prepares its data/status stage, rearms EP0 as needed, updates the
  // protocol shadow state, and contributes exactly one completion count.
  virtual task service_setup_request();
    byte unsigned request_type;
    byte unsigned request;
    logic [15:0] value;
    logic [15:0] index;
    logic [15:0] length;
    logic [31:0] command;
    logic [31:0] ep0in_mask;
    logic [31:0] intonnak_ci_mask;
    logic [31:0] intonnak_co_mask;
    bit policy_applied;
    byte unsigned response_bytes[$];
    int unsigned response_length;

    enter_reset_recovery();
    ep0in_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0IN);
    intonnak_ci_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_CI);
    intonnak_co_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_CO);
    read_setup_packet(request_type, request, value, index, length);
    ral_write32("INTSTAT.EP0IN", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, ep0in_mask);

    case (request)
      8'h06: begin
        if (request_type != 8'h80 || value[7:0] != 0 || index != 0 || length == 0) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected GET_DESCRIPTOR request")
        end
        case (value[15:8])
          DEVICE_DESCRIPTOR_TYPE: response_bytes = device_descriptor;
          CONFIGURATION_DESCRIPTOR_TYPE: response_bytes = configuration_descriptor;
          BOS_DESCRIPTOR_TYPE: begin
            if (!lpm_supported) begin
              `uvm_fatal("USB_INIT_SEQ", "BOS was requested from a fixture without LPM capability")
            end
            response_bytes = bos_descriptor;
          end
          default: `uvm_fatal("USB_INIT_SEQ", "Unsupported descriptor type")
        endcase
        response_length = length < response_bytes.size() ? length : response_bytes.size();
        send_ep0_data(response_bytes, response_length);
        arm_ep0_out();
        ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
        // Match the firmware's descriptor status-phase detection policy:
        // enable INTONNAK_CO and clear INTONNAK_CI.
        command |= intonnak_co_mask;
        command &= ~intonnak_ci_mask;
        write_devcmdstat(command);
      end
      8'h00: begin
        if (request_type == ENDPOINT_STATUS_REQUEST_TYPE) begin
          usb_endpoint_cfg halt_endpoint;
          usb_ep_entry_t entry;

          halt_endpoint = halt_feature_endpoint(index);
          if (value != 0 || length != 2 || halt_endpoint == null) begin
            `uvm_fatal("USB_INIT_SEQ", "Unexpected endpoint GET_STATUS request")
          end
          // USB 2.0 Figure 9-6: D0 reports the Halt feature.
          read_endpoint_entry(halt_endpoint, entry);
          response_bytes = '{8'(entry.stall), 8'h00};
        end else begin
          if (request_type != 8'h80 || value != 0 || index != 0 || length != 2) begin
            `uvm_fatal("USB_INIT_SEQ", "Unexpected GET_STATUS request")
          end
          response_bytes = '{remote_wakeup_enabled ? REMOTE_WAKEUP_STATUS : 8'h00, 8'h00};
        end
        send_ep0_data(response_bytes, 2);
        arm_ep0_out();
      end
      8'h05: begin
        // Match firmware ordering: arm status IN and rearm OUT, then program
        // the shadowed address. This branch does not wait for USB completion.
        if (request_type != 8'h00 || value > 127 || index != 0 || length != 0) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected SET_ADDRESS request")
        end
        send_ep0_zlp();
        arm_ep0_out();
        device_address_shadow = value[6:0];
        ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
        write_devcmdstat(command);
      end
      8'h08: begin
        // Return the current configuration shadow before or after selection.
        if (request_type != 8'h80 || value != 0 || index != 0 || length != 1) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected GET_CONFIGURATION request")
        end
        response_bytes = '{current_configuration};
        send_ep0_data(response_bytes, 1);
        arm_ep0_out();
      end
      8'h09: begin
        // Accept only configuration zero or the advertised configuration,
        // then acknowledge with a zero-length status packet.
        if (request_type != 8'h00 || length != 0 || index != 0 ||
            (value != 0 && value != CONFIGURATION_VALUE)) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected SET_CONFIGURATION request")
        end
        update_generic_endpoint_policy(value[7:0], 0, policy_applied);
        if (!policy_applied) begin
          reset_recovery_callers--;
          return;
        end
        current_configuration = value[7:0];
        current_alternate_setting = 0;
        // This fixture clears permission on configuration selection; wake scenarios authorize afterward.
        remote_wakeup_enabled = 1'b0;
        send_ep0_zlp();
        arm_ep0_out();
      end
      GET_INTERFACE_REQUEST: begin
        if (request_type != GET_INTERFACE_REQUEST_TYPE || value != 0 || index != 0 || length != 1 || current_configuration == 0) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected GET_INTERFACE request")
        end
        response_bytes = '{current_alternate_setting};
        send_ep0_data(response_bytes, 1);
        arm_ep0_out();
      end
      SET_INTERFACE_REQUEST: begin
        if (request_type != SET_INTERFACE_REQUEST_TYPE || index != 0 || length != 0 || current_configuration == 0 ||
            value > (p_sequencer.cfg.requires_alternate_setting() ? 1 : 0)) begin
          `uvm_fatal("USB_INIT_SEQ", "Unexpected SET_INTERFACE request")
        end
        update_generic_endpoint_policy(current_configuration, value[7:0], policy_applied);
        if (!policy_applied) begin
          reset_recovery_callers--;
          return;
        end
        current_alternate_setting = value[7:0];
        send_ep0_zlp();
        arm_ep0_out();
        `uvm_info("USB_INIT_SEQ", $sformatf("Selected interface 0 alternate %0d; endpoints may be armed after status", value), UVM_LOW)
      end
      8'h01, 8'h03: begin
        if (request_type == ENDPOINT_FEATURE_REQUEST_TYPE) begin
          usb_endpoint_cfg halt_endpoint;

          halt_endpoint = halt_feature_endpoint(index);
          if (value != ENDPOINT_HALT_FEATURE || length != 0 || halt_endpoint == null) begin
            `uvm_fatal("USB_INIT_SEQ", "Unexpected endpoint feature request")
          end
          apply_endpoint_halt(halt_endpoint, request == 8'h03);
        end else begin
          // Configured-only feature requests are this fixture's supported flow, not a general USB state rule.
          if (!remote_wakeup_supported || current_configuration == 0 ||
              request_type != 8'h00 || value != DEVICE_REMOTE_WAKEUP_FEATURE ||
              index != 0 || length != 0) begin
            `uvm_fatal("USB_INIT_SEQ", "Unexpected device feature request")
          end
          remote_wakeup_enabled = request == 8'h03;
        end
        send_ep0_zlp();
        arm_ep0_out();
      end
      default: begin
        // Stall both directions before rejecting an unsupported request.
        write_endpoint_entry(ep0_in_endpoint, endpoint_entry(1'b0, 1'b1, 0, ep0_in_buffer_offset));
        write_endpoint_entry(ep0_out_endpoint, endpoint_entry(1'b0, 1'b1, 0, ep0_out_buffer_offset));
        `uvm_fatal("USB_INIT_SEQ", $sformatf("Unsupported control request 0x%02h", request))
      end
    endcase

    clear_setup_bit();
    serviced_request_count++;
    reset_recovery_callers--;
    `uvm_info(
      "USB_INIT_SEQ",
      $sformatf(
        "Serviced SETUP %0d: type=0x%02h request=0x%02h value=0x%04h index=0x%04h length=%0d",
        serviced_request_count,
        request_type,
        request,
        value,
        index,
        length
      ),
      UVM_LOW
    )
  endtask

  // After a persistent service stops, no control traffic remains. The last
  // control transfer's data or status stage set EP0IN/EP0OUT on retirement,
  // after the service last cleared them; require EP0 IN retired and no SETUP
  // pending, then clear both and verify they read back 0.
  task drain_ep0_interrupts();
    usb_ep_entry_t entry;
    logic [31:0] command;
    logic [31:0] ep0_mask;
    logic [31:0] status;

    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if (command & ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.SETUP)) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("DEV%0d stopped with an unserviced SETUP: DEVCMDSTAT=0x%08h", device_index, command))
    end
    read_endpoint_entry(ep0_in_endpoint, entry);
    if (entry.active !== 1'b0) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("DEV%0d stopped with EP0 IN still active: %s", device_index, describe_entry(entry)))
    end
    ep0_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0IN) |
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0OUT);
    ral_write32("INTSTAT.EP0", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, ep0_mask);
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    if ((status & ep0_mask) !== 32'h0) begin
      `uvm_fatal("USB_INIT_SEQ", $sformatf("DEV%0d EP0 interrupt status did not clear: INTSTAT=0x%08h", device_index, status))
    end
  endtask

  // Poll reset and interrupt state until every expected SETUP packet is serviced.
  // Device events are acknowledged independently from EP0 OUT events so a
  // reset cannot be hidden by simultaneous control traffic.
  task service_ep0(int unsigned request_count = expected_setup_request_count());
    logic [31:0] command;
    logic [31:0] dev_int_mask;
    logic [31:0] ep0out_mask;
    logic [31:0] interrupt_status;
    logic [31:0] setup_mask;
    realtime deadline;
    realtime next_progress;

    // Cover caller-owned INTSTAT W1C too, even when handle_bus_reset is a no-op.
    wait_for_reset_observation();
    ep0_service_callers++;
    deadline = $realtime + (service_stop == null ?
      4 * p_sequencer.cfg.link_timeout + 2 * request_count * p_sequencer.cfg.control_transfer_timeout : persistent_service_timeout);
    next_progress = $realtime + p_sequencer.cfg.link_timeout;
    dev_int_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.DEV_INT);
    ep0out_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0OUT);
    setup_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.SETUP);
    `uvm_info("USB_INIT_SEQ", "Starting concurrent bus-reset and EP0 SETUP service", UVM_LOW)
    while (service_stop == null ? serviced_request_count < request_count : !service_stop.is_on()) begin
      if ($realtime >= deadline) `uvm_fatal("USB_INIT_SEQ", $sformatf("DEV%0d EP0 service timed out at %0d/%0d requests",
        device_index, serviced_request_count, request_count))
      if ($realtime >= next_progress) begin
        if (service_stop == null) begin
          `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d EP0 service waiting: serviced=%0d/%0d",
            device_index, serviced_request_count, request_count), UVM_LOW)
        end else begin
          `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d persistent EP0 service waiting: serviced=%0d deadline=%0t",
            device_index, serviced_request_count, deadline), UVM_LOW)
        end
        next_progress += p_sequencer.cfg.link_timeout;
      end
      ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
      handle_bus_reset(command);
      ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, interrupt_status);

      if (interrupt_status & dev_int_mask) begin
        ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
        handle_bus_reset(command);
        ral_write32("INTSTAT.DEV_INT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, dev_int_mask);
        `uvm_info("USB_INIT_SEQ", "Cleared DEV_INT after device-event handling", UVM_LOW)
      end

      if (interrupt_status & ep0out_mask) begin
        ral_write32("INTSTAT.EP0OUT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, ep0out_mask);
        ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
        if (command & setup_mask) begin
          service_setup_request();
        end
      end else begin
        // Pace EP0 polling while waiting for the next controller interrupt.
        #50ns;
      end
    end
    if (service_stop != null) begin
      drain_ep0_interrupts();
    end
    `uvm_info(
      "USB_INIT_SEQ",
      $sformatf("EP0 service retired: DEV%0d serviced=%0d persistent=%b", device_index, serviced_request_count, service_stop != null),
      UVM_LOW
    )
    ep0_service_callers--;
  endtask

  // Resolve and validate reusable controller-service storage before any connection.
  task prepare_controller_service();
    ep0_out_endpoint = get_endpoint(0, USB_DIRECTION_OUT);
    ep0_in_endpoint = get_endpoint(0, USB_DIRECTION_IN);
    build_descriptors();
    `uvm_info("USB_INIT_SEQ", $sformatf("Control endpoint resolved: %s / %s", ep0_out_endpoint.convert2string(), ep0_in_endpoint.convert2string()), UVM_LOW)
    check_buffer_clear_of_endpoint_list("EP0 SETUP", setup_buffer_offset, 8);
    check_buffer_clear_of_endpoint_list("EP0 OUT", ep0_out_buffer_offset, ep0_out_endpoint.max_packet_size);
    check_buffer_clear_of_endpoint_list("EP0 IN", ep0_in_buffer_offset, ep0_in_endpoint.max_packet_size);
    initialize_controller();
  endtask

  // Run the speed-neutral host flow; concurrent reset/EP0 service remains active.
  virtual task run_host_scenario();
    usb_init_host_seq host_sequence;

    host_scenario_completed = 1'b0;
    run_enumeration(host_sequence);
    host_scenario_completed = 1'b1;
  endtask

  // Reset this controller's hub port when the hub is enabled, then enumerate it.
  // Subclasses that override run_host_scenario() reuse this to keep both topologies.
  task run_enumeration(output usb_init_host_seq host_sequence);
    if (p_sequencer.cfg.hub_enabled) begin
      usb_hub_init_host_seq port_sequence;
      port_sequence = usb_hub_init_host_seq::type_id::create("port_sequence");
      port_sequence.topology = p_sequencer.cfg;
      port_sequence.control_endpoint = ep0_out_endpoint;
      port_sequence.operation = usb_hub_init_host_seq::RESET_PORT;
      port_sequence.port_index = device_index;
      port_sequence.start(p_sequencer.host_sequencer);
      if (!port_sequence.completed) `uvm_fatal("USB_INIT_SEQ", "Downstream port reset did not complete")
    end
    host_sequence = usb_init_host_seq::type_id::create("host_sequence");
    host_sequence.control_endpoint = ep0_out_endpoint;
    host_sequence.device_address = enumeration_address();
    host_sequence.device_anchor_index = p_sequencer.cfg.init_device_anchor(device_index);
    host_sequence.start_sof = !p_sequencer.cfg.hub_enabled;
    host_sequence.link_timeout = p_sequencer.cfg.link_timeout;
    host_sequence.control_transfer_timeout = p_sequencer.cfg.control_transfer_timeout;
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_INIT_SEQ", "Host sequence returned incomplete")
    end
  endtask

  // Initialize the controller, then run the host's transfers and DUT EP0
  // service concurrently. Publish completion only when both sides and the
  // hardware address and protocol shadows agree on the final enumerated state.
  virtual task body();
    logic [31:0] command;
    logic [31:0] dev_addr_mask;
    logic [31:0] expected_dev_addr;
    process service_process;

    completed = 1'b0;
    host_scenario_completed = 1'b0;
    serviced_request_count = 0;
    service_process = null;
    dut_ep0_ready = new("dut_ep0_ready");
    bus_reset_serviced = 1'b0;
    if (p_sequencer.host_sequencer == null) begin
      `uvm_fatal("USB_INIT_SEQ", "INIT requires the SVT host virtual sequencer")
    end

    `uvm_info("USB_INIT_SEQ", $sformatf("Starting standalone USB INIT scenario: hub=%b DEV%0d address=%0d",
      p_sequencer.cfg.hub_enabled, device_index, enumeration_address()), UVM_LOW)
    prepare_controller_service();

    // The host blocks on real bus completions while service_ep0 supplies each
    // response through the DUT's CSRs and packet memory.
    fork
      begin
        // A process-start handshake, not a reset/readiness barrier for the host.
        wait (service_process != null);
        connect_controller();
        run_host_scenario();
      end
      begin
        service_process = process::self();
        service_ep0();
      end
    join

    // USB 2.0 9.4.6: later requests use the assigned address. Read after those
    // SETUPs, not while the controller still exposes its staged address.
    dev_addr_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR);
    expected_dev_addr = ral_field_value(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_ADDR, enumeration_address());
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if ((command & dev_addr_mask) !== expected_dev_addr) begin
      `uvm_fatal("USB_INIT_SEQ",
                 $sformatf("Hardware DEV_ADDR readback mismatch: DEVCMDSTAT=0x%08h expected address=%0d",
                           command, enumeration_address()))
    end
    `uvm_info("USB_INIT_SEQ",
              $sformatf("Hardware DEV_ADDR readback verified: DEV%0d address=%0d DEVCMDSTAT=0x%08h", device_index, enumeration_address(), command),
              UVM_LOW)

    check_device_speed("Enumeration");
    // A persistent service (service_stop) also answers scenario requests after enumeration.
    completed = host_scenario_completed &&
                (service_stop == null ? serviced_request_count == expected_setup_request_count() :
                                        serviced_request_count >= expected_setup_request_count()) &&
                current_configuration == CONFIGURATION_VALUE &&
                current_alternate_setting == (p_sequencer.cfg.requires_alternate_setting() ? 1 : 0) &&
                device_address_shadow == enumeration_address();
    if (!completed) begin
      `uvm_fatal(
        "USB_INIT_SEQ",
        $sformatf(
          "INIT final state invalid: host=%0b serviced=%0d expected=%0d address=%0d (expected %0d) configuration=%0d",
          host_scenario_completed,
          serviced_request_count,
          expected_setup_request_count(),
          device_address_shadow,
          enumeration_address(),
          current_configuration
        )
      )
    end
    `uvm_info("USB_INIT_SEQ", $sformatf("USB control scenario completed with %0d real transfers", expected_setup_request_count()), UVM_LOW)
    `uvm_info("USB_INIT_SEQ", $sformatf("DEV%0d initialization complete: address=%0d configuration=%0d serviced=%0d",
      device_index, enumeration_address(), current_configuration, serviced_request_count), UVM_LOW)
  endtask
endclass
