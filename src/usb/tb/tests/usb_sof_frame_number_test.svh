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
// USB 2.0 8.3.3: the SOF frame number is an 11-bit field the host increments
// every frame and rolls over after 7FFh. After INIT, this test loads the SVT host
// frame counter with the native USB_20_SOF_SET_FRAME_NUMBER service so every
// frame-number bit toggles both ways (555h, 2AAh, then 7FDh and the rollover to
// 0), and after each step checks DEV0 and DEV1 INFO.FRAME_NR against the host
// frame number (USB_20_SOF_GET_FRAME_NUMBER).

// Run one native SOF protocol service and return the driver's response, which
// carries frame_number for USB_20_SOF_GET_FRAME_NUMBER.
class usb_sof_frame_number_service_seq extends uvm_sequence #(svt_usb_protocol_service);
  `uvm_object_utils(usb_sof_frame_number_service_seq)

  svt_usb_protocol_service service;
  svt_usb_protocol_service response;

  function new(string name = "usb_sof_frame_number_service_seq");
    super.new(name);
  endfunction

  virtual task body();
    uvm_sequence_item item;

    start_item(service);
    finish_item(service);
    get_response(item);
    if (!$cast(response, item)) begin
      `uvm_fatal("USB_SOF_FRAME", "SOF protocol service response has the wrong type")
    end
  endtask
endclass

// Set (set=1) or read (set=0) the SVT host SOF frame counter.
class usb_sof_frame_number_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_sof_frame_number_host_seq)

  bit set;
  bit [10:0] frame_number;

  function new(string name = "usb_sof_frame_number_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_SOF_FRAME";
  endfunction

  virtual task body();
    svt_usb_protocol_service service;
    usb_sof_frame_number_service_seq service_sequence;

    completed = 1'b0;
    resolve_host_context(1'b1);
    service = svt_usb_protocol_service::type_id::create("sof_frame_service");
    service.cfg = usb_cfg;
    service.service_type = svt_usb_protocol_service::SOF;
    service.protocol_20_command_type = set ? svt_usb_protocol_service::USB_20_SOF_SET_FRAME_NUMBER :
                                             svt_usb_protocol_service::USB_20_SOF_GET_FRAME_NUMBER;
    if (set) begin
      service.frame_number = frame_number;
    end
    // SET_FRAME_NUMBER stops native SOF generation until SOF_ON. Services issued
    // while the host is transmitting an SOF leave SOF generation stopped, so
    // issue them only while the host link is idle.
    wait (shared_status.link_usb_20_state === svt_usb_types::ENABLED);
    service_sequence = usb_sof_frame_number_service_seq::type_id::create("service_sequence");
    service_sequence.service = service;
    service_sequence.start(p_sequencer.prot_service_sequencer);
    if (set) begin
      svt_usb_protocol_service_20_sof_on_sequence sof_on;
      sof_on = svt_usb_protocol_service_20_sof_on_sequence::type_id::create("sof_on");
      sof_on.start(p_sequencer.prot_service_sequencer);
    end else begin
      frame_number = service_sequence.response.frame_number;
    end
    `uvm_info(report_id(), $sformatf("%s host SOF frame number %03h", set ? "Loaded" : "Read", frame_number), UVM_LOW)
    completed = 1'b1;
  endtask
endclass

class usb_sof_frame_number_seq extends usb_base_seq;
  `uvm_object_utils(usb_sof_frame_number_seq)

  // One FS frame or eight HS microframes.
  localparam time FRAME_PERIOD = 1ms;
  // 555h and 2AAh toggle each bit both ways; 7FDh then rolls over to 000h.
  localparam bit [10:0] FRAME_TARGETS[3] = '{11'h555, 11'h2AA, 11'h7FD};
  // Long enough for the 7FDh step to pass the rollover.
  localparam int unsigned STEP_FRAMES = 4;

  bit completed;

  function new(string name = "usb_sof_frame_number_seq");
    super.new(name);
  endfunction

  task host_frame(bit set, inout bit [10:0] frame_number);
    usb_sof_frame_number_host_seq host_sequence;

    host_sequence = usb_sof_frame_number_host_seq::type_id::create("host_sequence");
    host_sequence.set = set;
    host_sequence.frame_number = frame_number;
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_SOF_FRAME", "SOF frame-number service did not complete")
    end
    frame_number = host_sequence.frame_number;
  endtask

  // FRAME_NR holds the last valid SOF; it may trail the host counter by the SOF in flight.
  task check_frame_nr(string label, uvm_reg info, uvm_reg_field field, bit [10:0] target);
    logic [31:0] value;
    bit [10:0] host_frame_number;
    bit [10:0] frame_nr;

    host_frame(1'b0, host_frame_number);
    ral_read32(label, info, value);
    frame_nr = 11'((value & ral_field_mask(field)) >> field.get_lsb_pos());
    if (!((11'(host_frame_number - frame_nr)) inside {[0:1]})) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("%s FRAME_NR=%03h, host frame number=%03h", label, frame_nr, host_frame_number))
    end
    // STEP_FRAMES after the load; for 7FDh this proves the 7FFh -> 000h rollover.
    if (!((11'(frame_nr - target)) inside {[STEP_FRAMES - 1:STEP_FRAMES + 1]})) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("%s FRAME_NR=%03h is not %0d-%0d frames after the loaded %03h",
        label, frame_nr, STEP_FRAMES - 1, STEP_FRAMES + 1, target))
    end
    `uvm_info("USB_SOF_FRAME", $sformatf("%s FRAME_NR=%03h host=%03h after loading %03h", label, frame_nr, host_frame_number, target), UVM_LOW)
  endtask

  virtual task body();
    bit [10:0] target;

    completed = 1'b0;
    foreach (FRAME_TARGETS[i]) begin
      target = FRAME_TARGETS[i];
      host_frame(1'b1, target);
      #(STEP_FRAMES * FRAME_PERIOD);
      check_frame_nr("DEV0 INFO", p_sequencer.reg_model.combo.dev0_csr.INFO,
        p_sequencer.reg_model.combo.dev0_csr.INFO.FRAME_NR, FRAME_TARGETS[i]);
      check_frame_nr("DEV1 INFO", p_sequencer.reg_model.dev1_csr.INFO,
        p_sequencer.reg_model.dev1_csr.INFO.FRAME_NR, FRAME_TARGETS[i]);
    end
    completed = 1'b1;
  endtask
endclass

class usb_sof_frame_number_test extends usb_init_test;
  `uvm_component_utils(usb_sof_frame_number_test)

  function new(string name = "usb_sof_frame_number_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 25ms;
  endfunction

  // DEV0 must be active; DEV1 may be. Both INFO.FRAME_NR copies come from the
  // same PIE frame number, so both are checked in every topology.
  virtual function void configure_scenario_requirements(usb_scenario_requirements requirements);
    super.configure_scenario_requirements(requirements);
    requirements.require_active_devices(2'b01, 2'b11);
  endfunction

  task run_phase(uvm_phase phase);
    usb_sof_frame_number_seq frame_sequence;

    phase.raise_objection(this);
    super.run_phase(phase);
    frame_sequence = usb_sof_frame_number_seq::type_id::create("frame_sequence", this);
    frame_sequence.start(env.virtual_sequencer);
    scenario_completed = scenario_completed && frame_sequence.completed;
    phase.drop_objection(this);
  endtask
endclass
