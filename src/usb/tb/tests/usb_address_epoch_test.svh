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

// Select four traffic-backed implemented-bit epochs; passive infrastructure supplies address checking and credit.
class usb_address_epoch_test extends usb_base_test;
  `uvm_component_utils(usb_address_epoch_test)

  // Construct the scenario wrapper with the normal environment/factory lifecycle.
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  // The recovered DMA observer and bulk scenario cover only the single DEV0 hub_bypass fixture.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_hub_bypass();
    requirements.require_active_devices(2'b01, 2'b01);
  endfunction

  // Resolve the sealed seeded base plan and a conservative finite scenario ledger before environment construction.
  function void configure_env_cfg(usb_env_cfg cfg);
    time accesses;
    time cases;
    usb_endpoint_cfg in_endpoint;

    cfg.address_epochs = usb_address_epoch_cfg::type_id::create("address_epochs", this);
    cfg.address_epochs.packet_bytes = cfg.bulk_max_packet_size();
    if (!cfg.address_epochs.randomize()) `uvm_fatal("USB_ADDRESS_CFG", "Address base-plan randomization failed; no reroll")
    cfg.address_epochs.seal();
    in_endpoint = cfg.get_endpoint(1, USB_DIRECTION_IN);
    in_endpoint.allow_aligned_transfer_without_zero_length = 1'b1;
    accesses = 3 * ((3 * cfg.bulk_max_packet_size() + 2 * usb_packet_buffer_seq::GUARD_BYTES + 3) / 4) + 32;
    cases = 10 + cfg.address_epochs.random_iterations;
    test_timeout = 4 * (USB_FS_ENUMERATION_BUDGET + cases * (3 * USB_FS_BULK_PAIR_TIMEOUT + accesses * cfg.transfer_timeout) +
      cfg.address_epochs.command_timeout + cfg.address_epochs.reconfigure_timeout);
  endfunction

  // The computed ledger already includes FS enumeration and per-case service/memory bounds.
  virtual function time full_speed_timeout();
    return test_timeout;
  endfunction

  // Stimulus chooses the scenario only; completion still depends on passive checker acknowledgments and normal test final checks.
  task run_phase(uvm_phase phase);
    usb_address_epoch_seq sequence_handle;
    phase.raise_objection(this);
    `uvm_info("USB_ADDRESS_TEST", $sformatf("Starting %s four-epoch address scenario; timeout=%0t", env_cfg.speed.name(), test_timeout), UVM_LOW)
    env.wait_for_reset();
    sequence_handle = usb_address_epoch_seq::type_id::create("address_sequence");
    sequence_handle.start(env.virtual_sequencer);
    scenario_completed = sequence_handle.completed;
    if (!(scenario_completed === 1'b1)) `uvm_fatal("USB_ADDRESS_TEST", "Address scenario did not finish its final-zero checks")
    `uvm_info("USB_ADDRESS_TEST", "Four observed/checked epochs and final-zero cleanup completed; entering final UVM checks", UVM_LOW)
    phase.drop_objection(this);
  endtask
endclass
