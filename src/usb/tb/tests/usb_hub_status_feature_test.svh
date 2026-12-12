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
// Hub image with the Programmer's Guide SetHubFeature match entry (3.2.4,
// SETUP-match 19; class code 0x41) for C_HUB_LOCAL_POWER / C_HUB_OVER_CURRENT.
// The fixture image is full, so this entry replaces the BOS descriptor match,
// which the hub status/feature test does not request.
class usb_hub_image_set_hub_feature extends usb_hub_image;
  `uvm_object_utils(usb_hub_image_set_hub_feature)

  localparam int unsigned BOS_ENTRY = 5;

  function new(string name = "usb_hub_image_set_hub_feature");
    super.new(name);
  endfunction

  virtual function bit build(usb_speed_e speed, int unsigned capacity_words, int unsigned csr_offsets[$]);
    int unsigned entries;

    if (!super.build(speed, capacity_words, csr_offsets)) begin
      return 0;
    end
    entries = entry_count;
    entry_count = BOS_ENTRY;
    if (!add_match('h20, 3, 0, 'hfffe, 0, 'hffff, 'h40, 0, 'h41)) begin
      return 0;
    end
    entry_count = entries;
    `uvm_info("USB_HUB_IMAGE", "SetHubFeature(C_HUB_*) match entry placed in the BOS entry slot", UVM_LOW)
    return valid;
  endfunction
endclass

// Hub image with a SetFeature(TEST_MODE) match (USB 2.0 9.4.9; Programmer's
// Guide request code 0x03 SetDeviceFeature): bmRequestType 00h, wValue 2, the
// lower byte of wIndex zero and any test selector in the upper byte. It replaces
// the BOS descriptor match, which the hub test mode scenario does not request.
class usb_hub_image_test_mode extends usb_hub_image;
  `uvm_object_utils(usb_hub_image_test_mode)

  localparam int unsigned BOS_ENTRY = 5;

  function new(string name = "usb_hub_image_test_mode");
    super.new(name);
  endfunction

  virtual function bit build(usb_speed_e speed, int unsigned capacity_words, int unsigned csr_offsets[$]);
    int unsigned entries;

    if (!super.build(speed, capacity_words, csr_offsets)) begin
      return 0;
    end
    entries = entry_count;
    entry_count = BOS_ENTRY;
    if (!add_match(0, 3, 2, 'hffff, 0, 'h00ff, 0, 0, 3)) begin
      return 0;
    end
    entry_count = entries;
    `uvm_info("USB_HUB_IMAGE", "SetFeature(TEST_MODE) match entry placed in the BOS entry slot", UVM_LOW)
    return valid;
  endfunction
endclass

// Hub EP0 request checks after hub INIT. +usb_hub_request_scenario selects:
//   (default)     11.24.2.1/.6/.12 hub-recipient requests (usb_hub_status_feature_host_seq).
//                 +usb_hub_set_hub_feature=1 loads the image above, so SetHubFeature(C_HUB_*)
//                 is a no-op instead of a Request Error.
//   port_errors   11.24.2.2/.7/.13 port Request Errors (usb_hub_port_request_error_host_seq).
//   device_status 9.4.1/.5/.9 GetStatus and DEVICE_REMOTE_WAKEUP (usb_hub_device_status_host_seq).
//   config_state  9.4 Configured vs Address state (usb_hub_config_state_host_seq).
//   port_enable   11.5.1 / 11.24.2.7.1.2 port enable, disable, reset; DEV0 only
//                 (usb_hub_port_enable_host_seq).
//   test_mode     9.4.9 SetFeature(TEST_MODE); HS only; loads usb_hub_image_test_mode
//                 (usb_hub_test_mode_host_seq).
//   status_change 11.12 Status Change endpoint (usb_hub_status_change_host_seq).
// Known design deviations are logged as "DEVIATION" and do not fail the test.
// These plusargs make them fatal:
//   +usb_hub_status_check_wlength=1  GetHubStatus wLength 2 (usb2#162, documented behavior)
//   +usb_hub_strict_port_errors=1    port 0 requests (usb2#177)
//   +usb_hub_strict_config_state=1   Address-state requests (usb2#185)
//   +usb_hub_strict_port_enable=1    SetPortFeature(PORT_ENABLE) (usb2#186)
//   +usb_hub_strict_test_mode=1      test mode entry (usb2#180)
//   +usb_hub_strict_status_change=1  zero bitmap instead of NAK (usb2#187)
class usb_hub_status_feature_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_status_feature_test)

  bit set_hub_feature;

  function new(string name = "usb_hub_status_feature_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 20ms;
  endfunction

  virtual function void build_phase(uvm_phase phase);
    int value;
    string scenario;

    if ($value$plusargs("usb_hub_set_hub_feature=%d", value)) begin
      set_hub_feature = value != 0;
    end
    if (set_hub_feature) begin
      usb_hub_image::type_id::set_type_override(usb_hub_image_set_hub_feature::get_type());
    end else if ($value$plusargs("usb_hub_request_scenario=%s", scenario) && scenario == "test_mode") begin
      usb_hub_image::type_id::set_type_override(usb_hub_image_test_mode::get_type());
    end
    super.build_phase(phase);
  endfunction

  task run_phase(uvm_phase phase);
    usb_hub_init_seq init_sequence;
    usb_hub_status_feature_host_seq host_sequence;
    string scenario;
    int value;

    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_HUB_STATUS_TEST", "The hub status/feature test requires an active SVT host agent")
    end
    // Run hub INIT directly so its image metadata can be passed on; a later
    // re-enumeration (device_status scenario) checks the hub identity against it.
    scenario_requirements.check(env.cfg);
    init_sequence = usb_hub_init_seq::type_id::create("init_sequence", this);
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) begin
      `uvm_fatal("USB_HUB_STATUS_TEST", "Hub INIT did not complete")
    end
    if ($value$plusargs("usb_hub_request_scenario=%s", scenario) && scenario == "port_errors") begin
      usb_hub_port_request_error_host_seq port_sequence;

      port_sequence = usb_hub_port_request_error_host_seq::type_id::create("host_sequence");
      if ($value$plusargs("usb_hub_strict_port_errors=%d", value)) begin
        port_sequence.strict = value != 0;
      end
      host_sequence = port_sequence;
    end else if (scenario == "device_status") begin
      host_sequence = usb_hub_device_status_host_seq::type_id::create("host_sequence");
    end else if (scenario == "config_state") begin
      usb_hub_config_state_host_seq config_sequence;

      config_sequence = usb_hub_config_state_host_seq::type_id::create("host_sequence");
      if ($value$plusargs("usb_hub_strict_config_state=%d", value)) begin
        config_sequence.strict = value != 0;
      end
      host_sequence = config_sequence;
    end else if (scenario == "port_enable") begin
      usb_hub_port_enable_host_seq port_enable_sequence;

      port_enable_sequence = usb_hub_port_enable_host_seq::type_id::create("host_sequence");
      if ($value$plusargs("usb_hub_strict_port_enable=%d", value)) begin
        port_enable_sequence.strict = value != 0;
      end
      host_sequence = port_enable_sequence;
    end else if (scenario == "test_mode") begin
      usb_hub_test_mode_host_seq test_mode_sequence;

      test_mode_sequence = usb_hub_test_mode_host_seq::type_id::create("host_sequence");
      if ($value$plusargs("usb_hub_strict_test_mode=%d", value)) begin
        test_mode_sequence.strict = value != 0;
      end
      host_sequence = test_mode_sequence;
    end else if (scenario == "status_change") begin
      usb_hub_status_change_host_seq status_change_sequence;

      status_change_sequence = usb_hub_status_change_host_seq::type_id::create("host_sequence");
      if ($value$plusargs("usb_hub_strict_status_change=%d", value)) begin
        status_change_sequence.strict = value != 0;
      end
      host_sequence = status_change_sequence;
    end else begin
      host_sequence = usb_hub_status_feature_host_seq::type_id::create("host_sequence");
    end
    host_sequence.topology = env.cfg;
    host_sequence.control_endpoint = env.cfg.ep0_out_cfg;
    host_sequence.fixture = init_sequence.image_info;
    host_sequence.expect_set_hub_feature = set_hub_feature;
    if ($value$plusargs("usb_hub_status_check_wlength=%d", value)) begin
      host_sequence.check_wlength = value != 0;
    end
    host_sequence.start(env.virtual_sequencer.host_sequencer);
    scenario_completed = host_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
