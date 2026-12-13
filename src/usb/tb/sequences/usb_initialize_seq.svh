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

// Public mode-aware entry for tests and virtual sequences. Compose this sequence
// with start(virtual_sequencer, parent_sequence); do not override usb_init_seq
// globally, since the hub coordinator deliberately creates plain controller children.
class usb_initialize_seq extends usb_base_seq;
  `uvm_object_utils(usb_initialize_seq)

  usb_scenario_requirements requirements;
  bit completed;
  // Optional caller-owned DEV0 controller. The caller configures it and keeps the
  // handle for later EP0 service; it runs directly in hub_bypass or as the hub
  // coordinator's DEV0 child. The configure_initialization hook is not applied to it.
  usb_init_seq dev0_controller;

  // Construct an entry whose optional policy defaults to unconstrained intent.
  function new(string name = "usb_initialize_seq");
    super.new(name);
  endfunction

  // Initialize a caller-configured DEV0 controller in the selected topology.
  static task start_dev0(usb_init_seq controller, uvm_sequencer_base sequencer, uvm_sequence_base parent);
    usb_initialize_seq initialization;
    if (controller == null || controller.device_index != 0) begin
      uvm_pkg::uvm_report_fatal("USB_INIT_PROFILE", "start_dev0 requires a DEV0 controller", UVM_NONE, `__FILE__, `__LINE__);
    end
    initialization = usb_initialize_seq::type_id::create("initialization", null, parent == null ? "" : parent.get_full_name());
    initialization.dev0_controller = controller;
    initialization.start(sequencer, parent);
  endtask

  // Configure each actual executing controller before start, with device_index set.
  // Never receives the coordinator; hub inherited defaults precede this hook.
  virtual function void configure_initialization(usb_init_seq initialization);
  endfunction

  // Validate the selected profile, dispatch once, and require child completion.
  virtual task body();
    usb_init_seq initialization;
    usb_init_seq controller;
    usb_hub_init_seq hub_initialization;
    usb_hub_init_seq invalid_controller;
    completed = 0;
    if (requirements == null) requirements = usb_scenario_requirements::type_id::create("requirements", null, get_full_name());
    requirements.check(p_sequencer.cfg);
    p_sequencer.cfg.validate_init_fixture();
    if (p_sequencer.cfg.hub_enabled) begin
      hub_initialization = usb_hub_init_seq::type_id::create("initialization", null, get_full_name());
      initialization = hub_initialization;
      for (int unsigned index = 0; index < 2; index++) begin
        if (!p_sequencer.cfg.active_devices[index]) continue;
        if (index == 0 && dev0_controller != null) begin
          controller = dev0_controller;
        end else begin
          controller = usb_init_seq::type_id::create($sformatf("dev%0d_init", index), null, {get_full_name(), ".initialization"});
          controller.device_index = index;
          controller.copy_fixture_configuration(hub_initialization);
          configure_initialization(controller);
        end
        if ($cast(invalid_controller, controller)) `uvm_fatal("USB_INIT_PROFILE", "Controller factory returned a hub coordinator")
        if (controller.device_index != index) `uvm_fatal("USB_INIT_PROFILE", "Customization changed controller context")
        hub_initialization.controller_initializers[index] = controller;
      end
    end else begin
      if (dev0_controller != null) begin
        initialization = dev0_controller;
      end else begin
        initialization = usb_init_seq::type_id::create("initialization", null, get_full_name());
        configure_initialization(initialization);
      end
      if ($cast(invalid_controller, initialization)) `uvm_fatal("USB_INIT_PROFILE", "Hub_bypass initializer cannot be a hub coordinator")
      if (initialization.device_index != 0) `uvm_fatal("USB_INIT_PROFILE", "Hub_bypass initialization requires DEV0 context")
    end
    `uvm_info("USB_INITIALIZE", $sformatf("Starting mode-aware initialization: implementation=%s hub=%b active_devices=%02b",
      initialization.get_type_name(), p_sequencer.cfg.hub_enabled, p_sequencer.cfg.active_devices), UVM_LOW)
    initialization.start(p_sequencer, this);
    completed = initialization.completed;
    if (!completed) `uvm_fatal("USB_INITIALIZE", "Selected initialization returned incomplete")
    `uvm_info("USB_INITIALIZE", $sformatf("Mode-aware initialization complete: implementation=%s active_devices=%02b",
      initialization.get_type_name(), p_sequencer.cfg.active_devices), UVM_LOW)
  endtask
endclass
