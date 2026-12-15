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

// USB 2.0 8.3.3, 8.4.3.1 and Programmer's Guide 4.1.
class usb_frame_number_seq extends usb_base_seq;
  `uvm_object_utils(usb_frame_number_seq)

  svt_usb_agent host_agent;
  svt_usb_configuration host_cfg;
  bit completed;

  covergroup frame_cg with function sample(bit [10:0] frame, int slot);
    cp_frame: coverpoint frame { bins around_wrap[] = {11'h7fe, 11'h7ff, 0, 1}; }
    cp_slot: coverpoint slot {
      bins fs = {8};
      bins hs[] = {[0:7]};
    }
    frame_by_slot: cross cp_frame, cp_slot;
  endgroup

  function new(string name = "usb_frame_number_seq");
    super.new(name);
    frame_cg = new();
  endfunction

  task next_sof(output logic [10:0] frame);
    uvm_object item;
    svt_usb_packet packet;
    do begin
      host_agent.link.NOTIFY_TX_PACKET_ENDED.wait_trigger_data(item);
      if (!$cast(packet, item) || packet == null)
        `uvm_fatal("USB_FRAME", "SVT TX completion missing packet")
    end while (packet.get_pid_name_val() !== svt_usb_packet::SOF);
    if (packet.crc_error_detected(1)) `uvm_fatal("USB_FRAME", "Invalid SOF CRC")
    frame = packet.get_frame_number_val();
  endtask

  task start_frames();
    svt_usb_protocol_service set_frame;
    svt_usb_protocol_service_20_sof_off_sequence sof_off;
    svt_usb_protocol_service_20_sof_on_sequence sof_on;
    uvm_sequence_item response;
    usb_old_address_probe idle;

    // SOF_OFF issued as the host starts an SOF can leave SOF generation stopped
    // (see usb_old_address_probe::wait_for_host_idle).
    idle = usb_old_address_probe::type_id::create("sof_idle");
    idle.wait_for_host_idle(p_sequencer.host_sequencer.get_shared_status(this));
    sof_off = svt_usb_protocol_service_20_sof_off_sequence::type_id::create("sof_off");
    sof_off.start(p_sequencer.host_sequencer.prot_service_sequencer);
    set_frame = svt_usb_protocol_service::type_id::create("set_frame");
    start_item(set_frame, -1, p_sequencer.host_sequencer.prot_service_sequencer);
    set_frame.cfg = host_cfg;
    set_frame.service_type = svt_usb_protocol_service::SOF;
    set_frame.protocol_20_command_type = svt_usb_protocol_service::USB_20_SOF_SET_FRAME_NUMBER;
    set_frame.frame_number = 11'h7fd;
    finish_item(set_frame);
    get_response(response);
    sof_on = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("sof_on");
    sof_on.start(p_sequencer.host_sequencer.prot_service_sequencer);
  endtask

  virtual task body();
    logic [10:0] frame;
    logic [10:0] expected_frame;
    logic [31:0] dev0, dev1;
    int slots;

    completed = 0;
    slots = (p_sequencer.cfg.speed == USB_SPEED_HIGH) ? 8 : 1;
    // Start one frame early to align on a full frame.
    fork
      begin
        start_frames();
        do begin
          next_sof(frame);
          `uvm_info("USB_FRAME", $sformatf("Aligning on SOF 7fe, saw %03h", frame), UVM_MEDIUM)
        end while (frame !== 11'h7fe);
      end
      begin
        #3ms;
        `uvm_fatal("USB_FRAME", $sformatf("Did not see SOF 7fe, last frame %03h", frame))
      end
    join_any
    disable fork;

    expected_frame = 11'h7fe;
    repeat (4) begin
      for (int i = 0; i < slots; i++) begin
        if (expected_frame != 11'h7fe || i != 0) next_sof(frame);
        if (frame !== expected_frame)
          `uvm_fatal("USB_FRAME", $sformatf("SOF slot %0d: expected %03h, saw %03h", i, expected_frame, frame))
        // Allow the received SOF to reach the register clock domain.
        #1us;
        ral_read32("DEV0_INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, dev0);
        ral_read32("DEV1_INFO", p_sequencer.reg_model.dev1_csr.INFO, dev1);
        if (dev0[10:0] !== frame || dev1[10:0] !== frame)
          `uvm_fatal("USB_FRAME", $sformatf("SOF %03h slot %0d: DEV0=%03h DEV1=%03h", frame, i, dev0[10:0], dev1[10:0]))
        frame_cg.sample(frame, slots == 1 ? 8 : i);
      end
      expected_frame++;
    end
    `uvm_info("USB_FRAME", $sformatf("Both devices matched %0d SOFs across 7ff -> 000", 4 * slots), UVM_LOW)
    completed = 1;
  endtask
endclass
