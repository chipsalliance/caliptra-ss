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

// Compose the shared hub fixture, persistent controller services and native address stimulus.
class usb_address_randomization_seq extends usb_hub_init_seq;
  `uvm_object_utils(usb_address_randomization_seq)

  // Construct the virtual scenario through the factory.
  function new(string name = "usb_address_randomization_seq");
    super.new(name);
  endfunction

  // Keep stimulus and controller driving separate from the passive address checker.
  virtual task body();
    usb_address_service_seq services[2];
    usb_address_randomization_host_seq host;
    usb_address_env_cfg address_cfg;
    uvm_event stop;
    completed = 0;
    if (!$cast(address_cfg, p_sequencer.cfg)) `uvm_fatal("USB_ADDRESS_SEQ", "Address epoch configuration is required")
    p_sequencer.cfg.validate_init_fixture();
    `uvm_info("USB_ADDRESS_SEQ", "Preparing shared immutable hub fixture before starting both persistent controller services", UVM_LOW)
    connect_hub();
    if (!hub_image_ready()) `uvm_fatal("USB_ADDRESS_SEQ", "Current qualified hub fixture is not ready")
    stop = new("address_services_stop");
    for (int unsigned i = 0; i < 2; i++) begin
      services[i] = usb_address_service_seq::type_id::create($sformatf("address_service%0d", i), null, get_full_name());
      services[i].device_index = i;
      services[i].service_stop = stop;
      services[i].persistent_service_timeout = address_cfg.scenario_timeout;
      services[i].connected = new($sformatf("service%0d_connected", i));
      services[i].copy_fixture_configuration(this);
      services[i].setup_buffer_offset = address_cfg.setup_offset;
      services[i].ep0_out_buffer_offset = address_cfg.ep0_out_offset;
      services[i].ep0_in_buffer_offset = address_cfg.ep0_in_offset;
    end
    host = usb_address_randomization_host_seq::type_id::create("address_host", null, get_full_name());
    host.topology = p_sequencer.cfg;
    host.fixture = image_info;
    host.control_endpoint = p_sequencer.cfg.ep0_out_cfg;
    host.mac_if = p_sequencer.usb_20_mac_if;
    fork
      services[0].start(p_sequencer, this);
      services[1].start(p_sequencer, this);
      begin
        `uvm_info("USB_ADDRESS_SEQ", "Waiting for both controller services to connect; downstream forwarding remains disabled until native port reset", UVM_LOW)
        services[0].connected.wait_on();
        services[1].connected.wait_on();
        host.start(p_sequencer.host_sequencer);
        stop.trigger();
      end
    join
    completed = host.completed && services[0].completed && services[1].completed;
    if (!completed) `uvm_fatal("USB_ADDRESS_SEQ", "Address stimulus/controller service completion was incomplete")
    `uvm_info("USB_ADDRESS_SEQ", "All address epochs and terminal reset stimulus completed; controller services retired", UVM_LOW)
  endtask
endclass
