// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Program an independent hub image before enumeration, then reuse controller INIT.
// Host protocol expectations remain USB-spec-based and runtime-discovered.
class usb_hub_init_seq extends usb_init_seq;
  `uvm_object_utils(usb_hub_init_seq)

  // Match the remote PHY's poweron_auto_attach_delay before upstream connect.
  localparam time PHY_ATTACH_SETTLE = 20us;
  bit [1:0] initialized_devices;
  // Optional already-configured real controller objects; never coordinator children.
  // Null slots preserve the legacy inherited-fixture-field API.
  usb_init_seq controller_initializers[2];
  usb_hub_image image;
  usb_hub_image_info image_info;
  usb_hub_image_result image_result;

  // Readiness has one owner: the reset-observing service, not a stale sequence-local bit.
  function bit hub_image_ready();
    if (p_sequencer == null || p_sequencer.hub_image_access == null) return 0;
    return p_sequencer.hub_image_access.is_current(image_result);
  endfunction

  // Construct the optional topology coordinator through the normal INIT API.
  function new(string name = "usb_hub_init_seq");
    super.new(name);
  endfunction

  // Root context selects hub resources, not an obligation to initialize DEV0.
  virtual function void validate_init_context();
    if (!p_sequencer.cfg.hub_enabled) `uvm_fatal("USB_HUB_INIT", "Hub coordinator requires opt-in configuration")
    if (device_index != 0) `uvm_fatal("USB_INIT_PROFILE", "Hub coordinator requires root controller context")
  endfunction

  // Run one shared hub operation and require actual checked USB completion.
  task run_hub_operation(usb_hub_init_host_seq::operation_e operation,
                         bit [1:0] connected = 0, bit [1:0] enabled = 0);
    usb_hub_init_host_seq host_sequence;
    host_sequence = usb_hub_init_host_seq::type_id::create("hub_operation");
    host_sequence.topology = p_sequencer.cfg;
    host_sequence.fixture = image_info;
    host_sequence.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host_sequence.operation = operation;
    host_sequence.connected_mask = connected;
    host_sequence.enabled_mask = enabled;
    if (!hub_image_ready()) begin
      `uvm_fatal("USB_HUB_IMAGE_AUTH", "Current image required before host/port operation")
      return;
    end
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) `uvm_fatal("USB_HUB_INIT", "Hub operation returned incomplete")
  endtask

  // Select frontdoor work; the sequence submits checked completion to the lifecycle service.
  protected task frontdoor_image(usb_hub_image_frontdoor_seq::operation_e operation, output bit verified);
    usb_hub_image_frontdoor_seq frontdoor;
    verified = 0;
    frontdoor = usb_hub_image_frontdoor_seq::type_id::create("hub_image_frontdoor", null, get_full_name());
    frontdoor.operation = operation;
    frontdoor.lifetime = image_result;
    frontdoor.configure(image.words, image.programmable);
    frontdoor.start(p_sequencer, this);
    verified = frontdoor.completed;
  endtask

  // Build once and select transport/verification; there is never a MEMORY-to-frontdoor write fallback.
  task program_hub_image();
    int unsigned csr_offsets[$];
    logic [31:0] base;
    bit verified;
    base = mem_word_offset(USB_HUB, p_sequencer.reg_model.combo.hub.DESCRIPTOR_LOW.m_mem, 0);
    csr_offsets.push_back(reg_offset(USB_HUB, p_sequencer.reg_model.combo.hub.CONTROL) - base);
    csr_offsets.push_back(reg_offset(USB_HUB, p_sequencer.reg_model.combo.hub.LPM) - base);
    csr_offsets.push_back(reg_offset(USB_HUB, p_sequencer.reg_model.combo.hub.ULPIDEBUG) - base);
    if (image == null) image = usb_hub_image::type_id::create("hub_image", null, get_full_name());
    if ((!(p_sequencer.cfg.hub_image_init === USB_HUB_IMAGE_MEMORY) && !(p_sequencer.cfg.hub_image_init === USB_HUB_IMAGE_FRONTDOOR)) ||
        (!(p_sequencer.cfg.hub_image_verify === USB_HUB_IMAGE_LOCAL_MEMORY) &&
         !(p_sequencer.cfg.hub_image_verify === USB_HUB_IMAGE_FRONTDOOR_READBACK)) ||
        ((p_sequencer.cfg.hub_image_init === USB_HUB_IMAGE_FRONTDOOR) &&
         (p_sequencer.cfg.hub_image_verify === USB_HUB_IMAGE_LOCAL_MEMORY))) begin
      `uvm_fatal("USB_HUB_IMAGE_MODE", "Invalid/corrupt image policy at common entry")
      return;
    end
    if (!image.build(p_sequencer.cfg.speed, USB_HUB_FIFO_SIZE, csr_offsets) || !image.valid) return;
    image_info = image.fixture_info();
    `uvm_info("USB_HUB_IMAGE_SELECT", $sformatf("Common image entry: transport=%s verification=%s speed=%s capacity=%0d",
      p_sequencer.cfg.hub_image_init.name(), p_sequencer.cfg.hub_image_verify.name(), p_sequencer.cfg.speed.name(), image.words.size()), UVM_LOW)
    if (p_sequencer.cfg.hub_image_init === USB_HUB_IMAGE_MEMORY) begin
      p_sequencer.hub_image_access.load(image.words, image.programmable, image_result);
      if (!hub_image_ready()) return;
      if (p_sequencer.cfg.hub_image_verify === USB_HUB_IMAGE_FRONTDOOR_READBACK) begin
        if (!p_sequencer.hub_image_access.begin_frontdoor_readback(image_result)) return;
        frontdoor_image(usb_hub_image_frontdoor_seq::READBACK_ONLY, verified);
        if (!verified) return;
      end
    end else begin
      image_result = p_sequencer.hub_image_access.begin_frontdoor();
      if (image_result == null) return;
      frontdoor_image(usb_hub_image_frontdoor_seq::PROGRAM_READBACK, verified);
      if (!verified) return;
    end
    if (hub_image_ready()) begin
      `uvm_info("USB_HUB_IMAGE", $sformatf("Image ready: transport=%s verification=%s identity=%0d epoch=%0d written=%0d matched=%0d frontdoor_matched=%0d",
        image_result.transport.name(), image_result.verification.name(), image_result.identity, image_result.reset_epoch,
        image_result.written, image_result.matched, image_result.frontdoor_matched), UVM_LOW)
    end
  endtask

  // Architectural disable/readback precedes image access and closes any old image session.
  task disable_hub_image_session(output bit disabled);
    logic [31:0] control, sticky, child_state, child_mask;
    disabled = 0;
    ral_read32("HUB_CONTROL", p_sequencer.reg_model.combo.hub.CONTROL, control);
    // The independent BOS advertises legacy LPM; explicitly program that capability.
    sticky = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.LPM_SUP);
    ral_write32("HUB_DISCONNECT", p_sequencer.reg_model.combo.hub.CONTROL, sticky);
    ral_read32("HUB_IMAGE_DISABLED", p_sequencer.reg_model.combo.hub.CONTROL, control);
    if (!((control & (ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE) |
                      ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.DCON))) === 32'b0)) begin
      `uvm_fatal("USB_HUB_IMAGE", "Hub must be disabled and disconnected before image setup")
      return;
    end
    p_sequencer.hub_image_access.end_session();
    ral_write32("DEV0_DISCONNECT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, 0);
    ral_write32("DEV1_DISCONNECT", p_sequencer.reg_model.dev1_csr.DEVCMDSTAT, 0);
    child_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DEV_EN) |
                 ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DCON);
    ral_read32("DEV0_IMAGE_DISCONNECTED", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, child_state);
    if (!((child_state & child_mask) === 32'b0)) begin
      `uvm_fatal("USB_HUB_IMAGE", "DEV0 must be disabled and disconnected before hub image setup")
      return;
    end
    child_mask = ral_field_mask(p_sequencer.reg_model.dev1_csr.DEVCMDSTAT.DEV_EN) |
                 ral_field_mask(p_sequencer.reg_model.dev1_csr.DEVCMDSTAT.DCON);
    ral_read32("DEV1_IMAGE_DISCONNECTED", p_sequencer.reg_model.dev1_csr.DEVCMDSTAT, child_state);
    if (!((child_state & child_mask) === 32'b0)) begin
      `uvm_fatal("USB_HUB_IMAGE", "DEV1 must be disabled and disconnected before hub image setup")
      return;
    end
    disabled = 1;
  endtask

  // Prepare the canonical image while the hub and both controllers are disconnected.
  task prepare_hub_image();
    bit disabled;
    image_result = null;
    image_info = null;
    disable_hub_image_session(disabled);
    if (!disabled) return;
    program_hub_image();
  endtask

  // Authorize through checked write response and readback; an intervening actual reset is fail-stop in the service.
  task enable_hub_image(output bit enabled);
    logic [31:0] sticky, control, mask;
    bit permitted;
    enabled = 0;
    p_sequencer.hub_image_access.authorize_control(image_result, permitted);
    if (!permitted) begin
      `uvm_info("USB_HUB_IMAGE_AUTH", {"ENABLE rejected before submission: ", p_sequencer.hub_image_access.detail}, UVM_LOW)
      return;
    end
    sticky = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.LPM_SUP) |
             ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE);
    ral_write32("HUB_ENABLE", p_sequencer.reg_model.combo.hub.CONTROL, sticky);
    ral_read32("HUB_ENABLE_ACCEPTED", p_sequencer.reg_model.combo.hub.CONTROL, control);
    mask = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE) |
           ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.DCON);
    if (!((control & mask) === ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE))) begin
      `uvm_fatal("USB_HUB_IMAGE_AUTH", "ENABLE acceptance/readback failed")
      return;
    end
    enabled = p_sequencer.hub_image_access.finish_control(image_result);
  endtask

  // Retain VBUS, separate PHY settle and real DCON ordering after a current image is authorized.
  task connect_hub();
    logic [31:0] control, sticky, connected, vbus;
    realtime deadline, next_progress;
    bit enabled, permitted;
    prepare_hub_image();
    if (!hub_image_ready()) begin
      `uvm_fatal("USB_HUB_IMAGE_SETUP", $sformatf("Image setup failed: transport=%s written=%0d matched=%0d; %s; enable/connect prohibited",
        p_sequencer.cfg.hub_image_init.name(), image_result == null ? 0 : image_result.written,
        image_result == null ? 0 : image_result.matched, p_sequencer.hub_image_access.detail))
      return;
    end
    enable_hub_image(enabled);
    if (!enabled) begin
      `uvm_fatal("USB_HUB_IMAGE_AUTH", "Current image authorization required for ENABLE")
      return;
    end
    sticky = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.LPM_SUP) |
             ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.ENABLE);
    if (p_sequencer.cfg.phy_if == USB_PHY_ULPI) begin
      // Keep the receiver awake for the first VBUS RXCMD while still detached;
      // the connect writes below clear FORCE_NEEDCLK again.
      ral_write32("HUB_FORCE_NEEDCLK", p_sequencer.reg_model.combo.hub.CONTROL, sticky | ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.FORCE_NEEDCLK));
      select_phy_if();
    end
    vbus = ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.VBUS_DEBOUNCED);
    deadline = $realtime + p_sequencer.cfg.vbus_timeout;
    next_progress = $realtime;
    `uvm_info("USB_HUB_INIT", "Hub enabled with both devices disconnected; waiting for upstream VBUS", UVM_LOW)
    do begin
      ral_read32("HUB_VBUS", p_sequencer.reg_model.combo.hub.CONTROL, control);
      if ((control & vbus) === vbus) break;
      if ($realtime >= next_progress) begin
        `uvm_info("USB_HUB_INIT", $sformatf("Waiting for hub VBUS: control=%08h", control), UVM_LOW)
        next_progress = $realtime + p_sequencer.cfg.vbus_timeout / 4;
      end
      #(EP_POLL_INTERVAL);
    end while ($realtime < deadline);
    if (!((control & vbus) === vbus) || $realtime >= deadline) `uvm_fatal("USB_HUB_INIT", "Hub VBUS timeout")
    #(PHY_ATTACH_SETTLE);
    p_sequencer.hub_image_access.authorize_control(image_result, permitted);
    if (!permitted) begin
      `uvm_fatal("USB_HUB_IMAGE_AUTH", "Current image authorization required for DCON")
      return;
    end
    connected = sticky | ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.DCON);
    if (p_sequencer.cfg.phy_if == USB_PHY_ULPI) begin
      ral_write32("HUB_CONNECT_NEEDCLK", p_sequencer.reg_model.combo.hub.CONTROL, connected | ral_field_mask(p_sequencer.reg_model.combo.hub.CONTROL.FORCE_NEEDCLK));
      wait_ulpi_fs_termination();
    end
    ral_write32("HUB_CONNECT", p_sequencer.reg_model.combo.hub.CONTROL, connected);
    ral_read32("HUB_CONNECTED", p_sequencer.reg_model.combo.hub.CONTROL, control);
    if (!((control & connected) === connected)) begin
      `uvm_fatal("USB_HUB_INIT", "Hub failed to enable/connect")
      return;
    end
    if (!p_sequencer.hub_image_access.finish_control(image_result)) begin
      `uvm_fatal("USB_HUB_IMAGE_AUTH", "Stale DCON completion rejected")
      return;
    end
    `uvm_info("USB_HUB_INIT", "Upstream hub connected; starting native host discovery", UVM_LOW)
  endtask

  // Prove initial and final port topology around each reused INIT child.
  virtual task body();
    usb_init_seq child;
    usb_hub_init_seq invalid_child;
    uvm_reg inactive_register;
    logic [31:0] command;
    logic [31:0] inactive_mask;
    completed = 0;
    initialized_devices = 0;
    p_sequencer.cfg.validate_init_fixture();
    `uvm_info("USB_HUB_INIT", $sformatf("Starting hub INIT: speed=%s active_devices=%02b hub_address=%0d",
      p_sequencer.cfg.speed.name(), p_sequencer.cfg.active_devices, p_sequencer.cfg.device_address), UVM_LOW)
    connect_hub();
    if (!hub_image_ready()) return;
    run_hub_operation(usb_hub_init_host_seq::ENUMERATE_HUB);
    run_hub_operation(usb_hub_init_host_seq::AUDIT_PORTS);
    for (int unsigned index = 0; index < 2; index++) begin
      if (!p_sequencer.cfg.active_devices[index]) begin
        `uvm_info("USB_HUB_INIT", $sformatf("DEV%0d inactive: no controller INIT, port reset or enumeration will be issued", index), UVM_LOW)
        continue;
      end
      child = controller_initializers[index];
      if (child == null) begin
        child = usb_init_seq::type_id::create($sformatf("dev%0d_init", index), null, get_full_name());
        child.device_index = index;
        child.copy_fixture_configuration(this);
      end
      if ($cast(invalid_child, child)) `uvm_fatal("USB_INIT_PROFILE", "A hub coordinator cannot be a controller initializer")
      if (child.device_index != index) `uvm_fatal("USB_INIT_PROFILE", "Configured initializer has the wrong controller context")
      `uvm_info("USB_HUB_INIT", $sformatf("Starting DEV%0d INIT: port=%0d anchor=%0d address=%0d",
        index, index + 1, p_sequencer.cfg.init_device_anchor(index), p_sequencer.cfg.init_device_address(index)), UVM_LOW)
      child.start(p_sequencer, this);
      if (!child.completed) `uvm_fatal("USB_HUB_INIT", $sformatf("DEV%0d INIT returned incomplete", index))
      initialized_devices[index] = 1;
      run_hub_operation(usb_hub_init_host_seq::AUDIT_PORTS, initialized_devices, initialized_devices);
      `uvm_info("USB_HUB_INIT", $sformatf("DEV%0d INIT and port audit complete; initialized_devices=%02b",
        index, initialized_devices), UVM_LOW)
    end
    // Supplemental CSR evidence; actual USB port audits above own topology checks.
    for (int unsigned index = 0; index < 2; index++) begin
      if (p_sequencer.cfg.active_devices[index]) continue;
      if (index == 0) inactive_register = p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT;
      else inactive_register = p_sequencer.reg_model.dev1_csr.DEVCMDSTAT;
      inactive_mask = ral_field_mask(inactive_register.get_field_by_name("DEV_EN")) |
                      ral_field_mask(inactive_register.get_field_by_name("DCON")) |
                      ral_field_mask(inactive_register.get_field_by_name("DEV_ADDR"));
      ral_read32($sformatf("INACTIVE_DEV%0d", index), inactive_register, command);
      if (!((command & inactive_mask) === 32'b0)) begin
        `uvm_fatal("USB_HUB_INIT", $sformatf("Inactive DEV%0d became enabled, connected or addressed", index))
      end
      `uvm_info("USB_HUB_INIT", $sformatf("DEV%0d inactivity verified by USB port status and controller CSR", index), UVM_LOW)
    end
    completed = initialized_devices === p_sequencer.cfg.active_devices && initialized_devices != 0 && $time > 0;
    if (!completed) `uvm_fatal("USB_HUB_INIT", "Hub INIT completion accounting failed")
    `uvm_info("USB_HUB_INIT", $sformatf("Hub INIT scenario complete: active_devices=%02b initialized_devices=%02b time=%0t",
      p_sequencer.cfg.active_devices, initialized_devices, $time), UVM_LOW)
  endtask
endclass
