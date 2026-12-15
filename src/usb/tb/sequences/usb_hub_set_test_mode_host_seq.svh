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
// With the hub enabled, the hub owns the upstream port and its test mode (usb2
// uArch: PHY test mode comes from the Hub when HUB_EN = 1). The host selects a
// test mode with a standard SetFeature(TEST_MODE) to the hub, wIndex[15:8] =
// selector, wIndex[7:0] = 0 (USB 2.0 9.4.9, Table 9-7). The device enters the
// test mode after the status stage (9.4.9), so this sequence returns when the
// SVT device-framework SetFeature sequence completes; the caller then arms the
// SVT test-mode receiver and observes the mode, as in the SVT example
// svt_usb_20_hs_30_na_test_mode_phy_system_virtual_sequence.

class usb_hub_set_test_mode_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_hub_set_test_mode_host_seq)

  bit [6:0] device_address;
  bit [7:0] selector;
  time transfer_timeout = 100us;

  function new(string name = "usb_hub_set_test_mode_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_HUB_SET_TEST_MODE";
  endfunction

  virtual task body();
    svt_usb_device_framework_set_feature_transfer_sequence set_feature;
    bit done;
    bit stalled;
    uvm_object rx_object;
    svt_usb_packet rx_packet;

    completed = 1'b0;
    if (!(selector inside {[8'h01:8'h05]})) begin
      `uvm_fatal(report_id(), $sformatf("Test selector %02h is not a Table 9-7 test mode", selector))
    end
    resolve_host_context();
    set_feature = svt_usb_device_framework_set_feature_transfer_sequence::type_id::create("set_feature_test_mode");
    if (!set_feature.randomize() with {
          device_address == local::device_address;
          setup_data_bmrequesttype_recipient == svt_usb_types::setup_data_bmrequesttype_recipient_enum'(0);
          setup_data_w_value == 16'd2;
          setup_data_w_index == {local::selector, 8'h00};
        }) begin
      `uvm_fatal(report_id(), "Unable to randomize the SVT SetFeature(TEST_MODE) sequence")
    end
    `uvm_info(report_id(), $sformatf("SetFeature(TEST_MODE) to hub address %0d: wValue=0002 wIndex=%02h00", device_address, selector), UVM_LOW)
    done = 1'b0;
    stalled = 1'b0;
    fork
      begin
        set_feature.start(p_sequencer.xfer_sequencer);
        done = 1'b1;
      end
      begin
        // A STALL handshake means the hub rejected the request.
        forever begin
          host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(rx_object);
          if ($cast(rx_packet, rx_object) && rx_packet.get_pid_name_val() === svt_usb_packet::STALL) begin
            stalled = 1'b1;
          end
        end
      end
      begin
        #(transfer_timeout);
      end
    join_any
    disable fork;
    if (!done) begin
      `uvm_fatal(report_id(), $sformatf("SetFeature(TEST_MODE) did not complete within %0t; the status stage must finish before the test mode (9.4.9)", transfer_timeout))
    end
    if (stalled) begin
      `uvm_fatal(report_id(), "Hub STALLed SetFeature(TEST_MODE); check that the hub image has a SetFeature(TEST_MODE) match entry")
    end
    completed = 1'b1;
    `uvm_info(report_id(), "SetFeature(TEST_MODE) control transfer completed", UVM_LOW)
  endtask
endclass
