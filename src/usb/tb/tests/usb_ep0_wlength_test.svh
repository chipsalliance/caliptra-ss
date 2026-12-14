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

// EP0 SETUP wLength sweep on the hub EP0 (default) or DEV0 EP0 (+usb_ep0_wlength_dev0 or +usb_hub=0).
class usb_ep0_wlength_test extends usb_base_test;
  `uvm_component_utils(usb_ep0_wlength_test)

  localparam int unsigned EP0_LOG2_TRANSACTIONS = 10;
  // 62 control transfers in the hub run (hub, DEV0 and DEV1 setup plus 15
  // sweep requests), each bounded by the per-transfer timeout.
  localparam int unsigned CONTROL_TRANSFER_BOUND = 64;
  // HS link, reset and address recovery for three devices (usb_init_test budget).
  localparam time HS_INIT_OVERHEAD = 2ms;

  function new(string name = "usb_ep0_wlength_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = HS_INIT_OVERHEAD + CONTROL_TRANSFER_BOUND * USB_DEFAULT_CONTROL_TRANSFER_TIMEOUT;
  endfunction

  // FS: link, reset and address recovery for three devices plus the transfer bound.
  virtual function time full_speed_timeout();
    return 3 * USB_FS_ENUMERATION_BUDGET + CONTROL_TRANSFER_BOUND * USB_FS_CONTROL_TRANSFER_TIMEOUT;
  endfunction

  // SVT bounds a control transfer to 16 x maxpacket (1024 bytes) unless
  // transfer_log2_transaction is set: 64 << 10 = 65536 allows wLength FFFFh.
  // An exact-multiple wLength ends without a ZLP (USB 2.0 5.5.3), which the
  // hub EP0 configuration must also allow.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.ep0_out_cfg.transfer_log2_transaction = EP0_LOG2_TRANSACTIONS;
    cfg.ep0_out_cfg.transfer_log2_transaction_valid = 1'b1;
    cfg.ep0_out_cfg.allow_aligned_transfer_without_zero_length = 1'b1;
    cfg.ep0_in_cfg.transfer_log2_transaction = EP0_LOG2_TRANSACTIONS;
    cfg.ep0_in_cfg.transfer_log2_transaction_valid = 1'b1;
    cfg.ep0_in_cfg.allow_aligned_transfer_without_zero_length = 1'b1;
  endfunction

  task run_phase(uvm_phase phase);
    usb_ep0_wlength_seq sequence_handle;

    phase.raise_objection(this);
    env.wait_for_reset();
    sequence_handle = usb_ep0_wlength_seq::type_id::create("ep0_wlength_sequence");
    sequence_handle.start(env.virtual_sequencer);
    scenario_completed = sequence_handle.completed;
    if (!scenario_completed) begin
      `uvm_fatal("USB_EP0_WLENGTH_TEST", "EP0 wLength sequence incomplete")
    end
    phase.drop_objection(this);
  endtask
endclass
