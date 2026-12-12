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

// Persistent EP0 service that can hold one EP0 data/status arm. While the arm
// is held the buffer stays inactive, so the host's EP0 tokens get NAK
// (USB 2.0 8.5.3.1) and the DEVCMDSTAT.INTONNAK_CI/CO interrupt paths can be
// checked. The owner calls hold(), waits for holding, then calls release_hold().
class usb_dev_int_status_service_seq extends usb_init_seq;
  `uvm_object_utils(usb_dev_int_status_service_seq)

  uvm_event holding;
  protected uvm_event released;
  protected bit hold_armed;
  protected usb_direction_e hold_direction;

  function new(string name = "usb_dev_int_status_service_seq");
    super.new(name);
    holding = new("ep0_arm_holding");
    released = new("ep0_arm_released");
  endfunction

  // Hold the next EP0 arm in direction (IN: data or zero-length status; OUT: status).
  function void hold(usb_direction_e direction);
    if (hold_armed) begin
      `uvm_fatal("USB_INT_SERVICE", "An EP0 arm hold is already pending")
    end
    holding.reset();
    released.reset();
    hold_direction = direction;
    hold_armed = 1'b1;
  endfunction

  function void release_hold();
    released.trigger();
  endfunction

  virtual task before_ep0_arm(usb_direction_e direction, bit zero_length);
    if (!hold_armed || direction != hold_direction) begin
      return;
    end
    hold_armed = 1'b0;
    // usb_dma.m.vhdl NAKs every EP0 token while DEVCMDSTAT.SETUP is set, and the
    // base service clears it only after both arms. Clear it before holding, so
    // the NAKs come from the inactive EP0 buffer, as for firmware that is slow
    // to arm. The base service's later clear writes an already-clear bit.
    clear_setup_bit();
    `uvm_info("USB_INT_SERVICE", $sformatf("DEV%0d holding the EP0 %s arm (zero_length=%0b)", device_index,
      direction == USB_DIRECTION_IN ? "IN" : "OUT", zero_length), UVM_LOW)
    holding.trigger();
    released.wait_on();
    `uvm_info("USB_INT_SERVICE", $sformatf("DEV%0d released the EP0 %s arm", device_index,
      direction == USB_DIRECTION_IN ? "IN" : "OUT"), UVM_LOW)
  endtask
endclass
