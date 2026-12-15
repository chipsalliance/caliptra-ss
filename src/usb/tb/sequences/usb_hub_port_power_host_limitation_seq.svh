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

// chipsalliance/usb2#181: disable and reset a child without requesting a power cycle.
class usb_hub_port_power_host_limitation_seq extends usb_hub_port_enable_host_seq;
  `uvm_object_utils(usb_hub_port_power_host_limitation_seq)

  typedef enum {BOTH_CONFIGURED, PORT_DISABLED, PEER_ACTIVE, RESET_COMPLETE, CHILD_READMITTED} step_e;
  covergroup recovery_cg with function sample(bit hs, step_e step);
    cp_speed: coverpoint hs;
    cp_step: coverpoint step;
    recovery: cross cp_speed, cp_step;
  endgroup

  function new(string name = "usb_hub_port_power_host_limitation_seq");
    super.new(name);
    recovery_cg = new();
  endfunction

  task check_child(int unsigned dev, string label);
    byte unsigned configured[$] = '{8'h01};
    device_anchor_index = topology.init_device_anchor(dev);
    hub_control(8'h80, 8, 0, 0, 1, topology.init_device_address(dev), label, configured);
    device_anchor_index = 0;
  endtask

  virtual task body();
    usb_init_host_seq enumerate;
    bit hs;

    completed = 0;
    validated_transfer_count = 0;
    device_anchor_index = 0;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    hs = topology.speed == USB_SPEED_HIGH;
    check_port(1, "BEFORE_DISABLE", 1, 1, 0, 0);
    check_port(2, "PEER_BEFORE_DISABLE", 1, 1, 0, 0);
    check_child(0, "DEV0_BEFORE_DISABLE");
    check_child(1, "DEV1_BEFORE_DISABLE");
    recovery_cg.sample(hs, BOTH_CONFIGURED);

    clear_port_feature(1, PORT_ENABLE, "DISABLE_PORT1");
    check_port(1, "DISABLED", 1, 0, 0, 0);
    recovery_cg.sample(hs, PORT_DISABLED);
    check_child(1, "DEV1_WHILE_PORT1_DISABLED");
    check_port(2, "PEER_WHILE_DISABLED", 1, 1, 0, 0);
    check_port(1, "STILL_DISABLED", 1, 0, 0, 0);
    recovery_cg.sample(hs, PEER_ACTIVE);

    reset_connected_port("RESET_PORT1");
    check_port(1, "RESET_DONE", 1, 1, 0, 1);
    clear_port_feature(1, C_PORT_RESET, "CLEAR_RESET_CHANGE");
    check_port(1, "RESET_CHANGE_CLEARED", 1, 1, 0, 0);
    #(usb_cfg.trstrcy * 1ps);
    set_slot_address(topology.init_device_anchor(0), 0);
    recovery_cg.sample(hs, RESET_COMPLETE);

    // The port has already been reset. Run only the child enumeration.
    enumerate = usb_init_host_seq::type_id::create("readmit_dev0");
    enumerate.control_endpoint = control_endpoint;
    enumerate.device_address = topology.init_device_address(0);
    enumerate.device_anchor_index = topology.init_device_anchor(0);
    enumerate.start_sof = 0;
    enumerate.link_timeout = topology.link_timeout;
    enumerate.control_transfer_timeout = control_transfer_timeout;
    enumerate.start(p_sequencer, this);
    if (!enumerate.completed) `uvm_fatal("USB_PORT_RECOVERY", "DEV0 enumeration incomplete")
    resolve_host_context(1);
    check_child(0, "DEV0_AFTER_RESET");
    check_child(1, "DEV1_AFTER_RESET");
    check_port(2, "PEER_AFTER_RESET", 1, 1, 0, 0);
    recovery_cg.sample(hs, CHILD_READMITTED);
    completed = 1;
    `uvm_info("USB_PORT_RECOVERY", "Port 1 disabled and reset; DEV0 re-enumerated and DEV1 stayed configured", UVM_LOW)
  endtask
endclass
