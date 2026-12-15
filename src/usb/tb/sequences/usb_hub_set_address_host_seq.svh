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

// USB 2.0 9.4.6 SetAddress state transitions on the hub, after INIT:
//   Address -> Address (same address), Address -> Address (new address),
//   Address -> Default (address 0), Default -> Default (address 0),
//   Default -> Address, and a SetAddress aborted before its Status stage.
// USB 2.0 9.4.6: the address does not change until the Status stage completes.
// USB 2.0 9.2.6.3: the old address is dead once the new address is in use.
// The hub keeps both addresses until the next SETUP commits one
// (USB2_uArch_Description.md "DEVx SET_ADDRESS", chipsalliance/usb2#159), so
// each old-address probe follows a SETUP to the new address.
// USB 2.0 9.4.6: Configured-state SetAddress is not specified; the hub is
// returned to the Address state first and reconfigured at the end.
class usb_hub_set_address_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_hub_set_address_host_seq)

  typedef enum {
    ADDRESS_TO_SAME,
    ADDRESS_TO_ADDRESS,
    ADDRESS_TO_DEFAULT,
    DEFAULT_TO_DEFAULT,
    DEFAULT_TO_ADDRESS,
    ABORTED_BEFORE_STATUS
  } transition_e;

  virtual svt_usb_if mac_if;
  byte unsigned hub_identity[$];
  int unsigned transition_count[transition_e];
  int unsigned old_address_probes;
  transition_e sampled_transition;
  bit [6:0] sampled_address;

  covergroup set_address_cg;
    option.per_instance = 1;
    transition_cp: coverpoint sampled_transition;
    new_address_cp: coverpoint sampled_address {
      bins zero = {0};
      bins all_ones = {7'h7F};
      bins alt_01 = {7'h55};
      bins alt_10 = {7'h2A};
      bins other = default;
    }
  endgroup

  function new(string name = "usb_hub_set_address_host_seq");
    super.new(name);
    set_address_cg = new();
  endfunction

  virtual function string report_id();
    return "USB_HUB_SET_ADDR";
  endfunction

  protected function void record(transition_e transition, bit [6:0] address);
    sampled_transition = transition;
    sampled_address = address;
    set_address_cg.sample();
    if (!transition_count.exists(transition)) transition_count[transition] = 0;
    transition_count[transition]++;
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("Covered %s new_address=%02h", transition.name(), address), UVM_LOW)
  endfunction

  // A test address must not be owned by any other VIP device slot.
  protected function void check_unowned(bit [6:0] address);
    for (int unsigned slot = 1; slot < usb_cfg.remote_device_cfg.size(); slot++) begin
      if (usb_cfg.remote_device_cfg[slot].device_address == address) begin
        `uvm_fatal("USB_HUB_SET_ADDR", $sformatf("Test address %02h is owned by VIP slot %0d", address, slot))
      end
    end
  endfunction

  // SVT device-framework SET_ADDRESS; the Status stage completes at the old address.
  task vip_set_address(bit [6:0] old_address, bit [6:0] new_address, string label);
    svt_usb_device_framework_set_address_transfer_sequence set_address;
    check_unowned(new_address);
    set_address = svt_usb_device_framework_set_address_transfer_sequence::type_id::create(label);
    if (!set_address.randomize() with {
          device_address == local::old_address;
          setup_data_w_value == 16'(local::new_address);
        }) begin
      `uvm_fatal("USB_HUB_SET_ADDR", {"Cannot randomize VIP SET_ADDRESS: ", label})
    end
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("%s: VIP SET_ADDRESS %02h -> %02h", label, old_address, new_address), UVM_LOW)
    set_address.start(p_sequencer.xfer_sequencer, this);
    if (set_address.req == null || set_address.req.status != svt_sequence_item::ACCEPT) begin
      `uvm_fatal("USB_HUB_SET_ADDR", {"VIP SET_ADDRESS Status stage did not complete: ", label})
    end
    #(address_recovery_time);
    set_slot_address(0, new_address);
  endtask

  // SVT device-framework SET_CONFIGURATION, then GetConfiguration readback.
  task vip_set_configuration(bit [6:0] address, byte unsigned configuration, string label);
    svt_usb_device_framework_set_configuration_transfer_sequence set_configuration;
    byte unsigned expected[$];
    set_configuration = svt_usb_device_framework_set_configuration_transfer_sequence::type_id::create(label);
    if (!set_configuration.randomize() with {
          device_address == local::address;
          setup_data_w_value == 16'(local::configuration);
        }) begin
      `uvm_fatal("USB_HUB_SET_ADDR", {"Cannot randomize VIP SET_CONFIGURATION: ", label})
    end
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("%s: VIP SET_CONFIGURATION address=%02h value=%0d", label, address, configuration), UVM_LOW)
    set_configuration.start(p_sequencer.xfer_sequencer, this);
    expected = '{configuration};
    hub_control(8'h80, 8, 0, 0, 1, address, {label, "_READBACK"}, expected);
  endtask

  // SVT device-framework GET_DESCRIPTOR(Device) at the address; the hub identity must not change.
  // This SETUP also commits the address in the hub (see the class header).
  task check_identity(bit [6:0] address, string label);
    svt_usb_device_framework_get_descriptor_transfer_sequence get_descriptor;
    get_descriptor = svt_usb_device_framework_get_descriptor_transfer_sequence::type_id::create(label);
    if (!get_descriptor.randomize() with {
          device_address == local::address;
          setup_data_w_value == 16'h0100;
          setup_data_w_index == 0;
          setup_data_w_length == 18;
        }) begin
      `uvm_fatal("USB_HUB_SET_ADDR", {"Cannot randomize VIP GET_DESCRIPTOR: ", label})
    end
    get_descriptor.start(p_sequencer.xfer_sequencer, this);
    if (get_descriptor.req == null || get_descriptor.req.status != svt_sequence_item::ACCEPT) begin
      `uvm_fatal("USB_HUB_SET_ADDR", $sformatf("%s: hub did not complete GET_DESCRIPTOR at address %02h", label, address))
    end
    if (get_descriptor.data.size() != hub_identity.size()) begin
      `uvm_fatal("USB_HUB_SET_ADDR", $sformatf("%s: descriptor length %0d, expected %0d", label, get_descriptor.data.size(), hub_identity.size()))
    end
    foreach (hub_identity[i]) begin
      if (get_descriptor.data[i] !== hub_identity[i]) begin
        `uvm_fatal("USB_HUB_SET_ADDR", $sformatf("%s: descriptor byte %0d=%02h, expected %02h", label, i, get_descriptor.data[i], hub_identity[i]))
      end
    end
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("%s: hub answered GET_DESCRIPTOR at address %02h with its identity", label, address), UVM_LOW)
  endtask

  // USB 2.0 9.2.6.3: the device must not answer tokens to a vacated address.
  task probe_old_address(bit [6:0] address);
    usb_old_address_probe probe;
    probe = usb_old_address_probe::type_id::create("old_address_probe");
    probe.run(p_sequencer, mac_if, address, topology.speed == USB_SPEED_FULL ? svt_usb_types::FS : svt_usb_types::HS, this,
              shared_status);
    old_address_probes++;
  endtask

  // SetAddress(new_address) whose Status stage never completes: every Status IN
  // token carries a CRC5 error, so the hub must ignore it (USB 2.0 8.3.5.1, 8.7.1).
  // USB 2.0 9.4.6: the address must not change. The next SETUP to the current
  // address aborts the request (USB 2.0 8.5.3).
  task abort_set_address(bit [6:0] address, bit [6:0] new_address);
    svt_usb_device_framework_set_address_transfer_sequence set_address;
    usb_set_address_status_crc5_callback crc5;
    check_unowned(new_address);
    crc5 = usb_set_address_status_crc5_callback::type_id::create("set_address_status_crc5");
    crc5.device_address = address;
    crc5.new_address = new_address;
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(host_agent.prot, crc5);
    set_address = svt_usb_device_framework_set_address_transfer_sequence::type_id::create("ABORTED_SET_ADDRESS");
    if (!set_address.randomize() with {
          device_address == local::address;
          setup_data_w_value == 16'(local::new_address);
        }) begin
      `uvm_fatal("USB_HUB_SET_ADDR", "Cannot randomize the aborted VIP SET_ADDRESS")
    end
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("ABORTED_SET_ADDRESS: VIP SET_ADDRESS %02h -> %02h with corrupted Status tokens",
      address, new_address), UVM_LOW)
    set_address.start(p_sequencer.xfer_sequencer, this);
    uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(host_agent.prot, crc5);
    if (crc5.corrupted_tokens == 0) `uvm_fatal("USB_HUB_SET_ADDR", "No Status IN token was corrupted")
    if (set_address.req == null || set_address.req.status == svt_sequence_item::ACCEPT) begin
      `uvm_fatal("USB_HUB_SET_ADDR", "SET_ADDRESS with corrupted Status tokens completed successfully")
    end
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("SET_ADDRESS(%02h) at %02h ended without a Status stage: status=%s results=0x%0h corrupted_tokens=%0d",
      new_address, address, set_address.req.status.name(), set_address.req.results_status, crc5.corrupted_tokens), UVM_LOW)
  endtask

  virtual task body();
    byte unsigned expected[$];
    byte unsigned empty[$];
    byte unsigned configuration;
    bit [6:0] home;
    transition_e expected_transition;
    completed = 0;
    validated_transfer_count = 0;
    old_address_probes = 0;
    device_anchor_index = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null || mac_if == null) begin
      `uvm_fatal("USB_HUB_SET_ADDR", "Hub SetAddress scenario requires topology, control endpoint and DUT UTMI interface")
    end
    if (topology.phy_if == USB_PHY_ULPI) `uvm_fatal("USB_HUB_SET_ADDR", "UTMI observation is required; ULPI is not supported")
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    home = topology.device_address;

    // Configured hub after INIT: capture identity and configuration value.
    hub_control(8'h80, 6, 16'h0100, 0, 18, home, "HUB_IDENTITY", empty, 1);
    hub_identity = discovered_payload;
    void'(validate_standard_descriptor(hub_identity, svt_usb_types::DESC_TYPE_DEVICE));
    if (hub_identity[4] !== 9) `uvm_fatal("USB_HUB_SET_ADDR", "Address-home device is not the hub")
    hub_control(8'h80, 8, 0, 0, 1, home, "HUB_CONFIGURATION", empty, 1);
    configuration = discovered_payload[0];
    if (configuration == 0) `uvm_fatal("USB_HUB_SET_ADDR", "Hub is not configured after INIT")
    vip_set_configuration(home, 0, "HUB_DECONFIGURE");

    // Address state, same address: remains in the Address state at that address.
    vip_set_address(home, home, "ADDRESS_TO_SAME");
    check_identity(home, "ADDRESS_TO_SAME_IDENTITY");
    record(ADDRESS_TO_SAME, home);

    // Address state, new non-zero address: Address state at the new address.
    vip_set_address(home, 7'h7F, "ADDRESS_TO_ADDRESS_7F");
    check_identity(7'h7F, "ADDRESS_7F_IDENTITY");
    probe_old_address(home);
    record(ADDRESS_TO_ADDRESS, 7'h7F);

    // SetAddress without a completed Status stage, then a SETUP to the current
    // address: the address must not change.
    abort_set_address(7'h7F, 7'h2A);
    check_identity(7'h7F, "ABORTED_KEEPS_7F_IDENTITY");
    probe_old_address(7'h2A);
    expected = '{8'h00};
    hub_control(8'h80, 8, 0, 0, 1, 7'h7F, "ABORTED_ADDRESS_STATE", expected);
    record(ABORTED_BEFORE_STATUS, 7'h2A);

    // Address state, address zero: the hub enters the Default state.
    vip_set_address(7'h7F, 0, "ADDRESS_TO_DEFAULT");
    check_identity(0, "DEFAULT_IDENTITY");
    probe_old_address(7'h7F);
    hub_control(8'h80, 8, 0, 0, 1, 0, "DEFAULT_UNCONFIGURED", expected);
    record(ADDRESS_TO_DEFAULT, 0);

    // Default state, address zero: remains in the Default state; not an error.
    vip_set_address(0, 0, "DEFAULT_TO_DEFAULT");
    check_identity(0, "DEFAULT_STAYS_IDENTITY");
    record(DEFAULT_TO_DEFAULT, 0);

    // Default state, non-zero address: the hub enters the Address state.
    vip_set_address(0, 7'h55, "DEFAULT_TO_ADDRESS_55");
    check_identity(7'h55, "ADDRESS_55_IDENTITY");
    probe_old_address(0);
    record(DEFAULT_TO_ADDRESS, 7'h55);

    // Complement every address bit.
    vip_set_address(7'h55, 7'h2A, "ADDRESS_TO_ADDRESS_2A");
    check_identity(7'h2A, "ADDRESS_2A_IDENTITY");
    probe_old_address(7'h55);
    record(ADDRESS_TO_ADDRESS, 7'h2A);

    // Restore the INIT address and configuration.
    vip_set_address(7'h2A, home, "RESTORE_HOME");
    check_identity(home, "HOME_IDENTITY");
    probe_old_address(7'h2A);
    record(ADDRESS_TO_ADDRESS, home);
    vip_set_configuration(home, configuration, "HUB_RECONFIGURE");

    foreach (transition_count[t]) begin
      `uvm_info("USB_HUB_SET_ADDR", $sformatf("Transition %s covered %0d time(s)", t.name(), transition_count[t]), UVM_LOW)
    end
    expected_transition = expected_transition.first();
    do begin
      if (!transition_count.exists(expected_transition)) begin
        `uvm_error("USB_HUB_SET_ADDR", $sformatf("Transition %s was not covered", expected_transition.name()))
      end
      expected_transition = expected_transition.next();
    end while (expected_transition != expected_transition.first());
    `uvm_info("USB_HUB_SET_ADDR", $sformatf("SetAddress scenario complete: coverage=%0.1f%% old-address probes=%0d",
      set_address_cg.get_inst_coverage(), old_address_probes), UVM_LOW)
    completed = 1;
  endtask
endclass
