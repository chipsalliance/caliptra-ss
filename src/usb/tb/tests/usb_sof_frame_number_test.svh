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
// frame-number bit toggles both ways (555h, 2AAh, then 7FDh through 7FFh and the
// rollover to 000h), and checks DEV0 and DEV1 INFO.FRAME_NR against the host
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

// Set (set=1) or read (set=0) the SVT host SOF frame counter. With after_sof=1,
// first wait for the next SOF to leave the host and for the DUT to capture it,
// so the caller's register reads land mid-frame.
class usb_sof_frame_number_host_seq extends usb_host_base_seq;
  `uvm_object_utils(usb_sof_frame_number_host_seq)

  // Covers the PIE SOF capture and the frame-number CDC; far below the 125 us HS microframe.
  localparam time SOF_SETTLE = 5us;

  bit set;
  bit after_sof;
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
    if (after_sof) begin
      wait (shared_status.link_usb_20_state === svt_usb_types::TRANSMIT);
      wait (shared_status.link_usb_20_state === svt_usb_types::ENABLED);
      #(SOF_SETTLE);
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
  // Waiting this long and then for the next SOF advances exactly one frame at FS and HS.
  localparam time NEXT_FRAME_DELAY = FRAME_PERIOD - 125us;
  // 555h and 2AAh toggle each bit both ways.
  localparam bit [10:0] FRAME_TARGETS[2] = '{11'h555, 11'h2AA};
  localparam int unsigned STEP_FRAMES = 4;
  // Loaded just below the rollover; every frame through 7FFh and 000h is then checked.
  localparam bit [10:0] ROLLOVER_TARGET = 11'h7FD;
  localparam int unsigned MAX_ROLLOVER_FRAMES = 8;
  // A frame boundary can split one bracketed read; retry at the next SOF.
  localparam int unsigned MAX_ATTEMPTS = 3;
  // 16 consecutive frames check bits [3:0] at both levels.
  localparam int unsigned MAX_EXTRA_FRAMES = 16;

  bit completed;
  // FRAME_NR bits checked at 1 and at 0.
  bit [10:0] seen_high;
  bit [10:0] seen_low;

  function new(string name = "usb_sof_frame_number_seq");
    super.new(name);
  endfunction

  task host_frame(bit set, inout bit [10:0] frame_number, input bit after_sof = 1'b0);
    usb_sof_frame_number_host_seq host_sequence;

    host_sequence = usb_sof_frame_number_host_seq::type_id::create("host_sequence");
    host_sequence.set = set;
    host_sequence.after_sof = after_sof;
    host_sequence.frame_number = frame_number;
    host_sequence.start(p_sequencer.host_sequencer);
    if (!host_sequence.completed) begin
      `uvm_fatal("USB_SOF_FRAME", "SOF frame-number service did not complete")
    end
    frame_number = host_sequence.frame_number;
  endtask

  task read_frame_nr(string label, uvm_reg info, uvm_reg_field field, output bit [10:0] frame_nr);
    logic [31:0] value;

    ral_read32(label, info, value);
    frame_nr = 11'((value & ral_field_mask(field)) >> field.get_lsb_pos());
  endtask

  // Read both FRAME_NR copies mid-frame, bracketed by host frame-number reads, and
  // require an exact match so a stuck bit cannot hide behind a one-frame lag.
  task sample_frame_nr(output bit [10:0] frame_nr);
    bit [10:0] host_before;
    bit [10:0] host_after;
    bit [10:0] dev0_frame_nr;
    bit [10:0] dev1_frame_nr;

    for (int attempt = 0; attempt < MAX_ATTEMPTS; attempt++) begin
      host_frame(1'b0, host_before, 1'b1);
      read_frame_nr("DEV0 INFO", p_sequencer.reg_model.combo.dev0_csr.INFO, p_sequencer.reg_model.combo.dev0_csr.INFO.FRAME_NR, dev0_frame_nr);
      read_frame_nr("DEV1 INFO", p_sequencer.reg_model.dev1_csr.INFO, p_sequencer.reg_model.dev1_csr.INFO.FRAME_NR, dev1_frame_nr);
      host_frame(1'b0, host_after);
      if (host_before == host_after) begin
        break;
      end
      `uvm_info("USB_SOF_FRAME", $sformatf("Host frame number moved %03h -> %03h during the register reads; retrying", host_before, host_after), UVM_LOW)
    end
    if (host_before != host_after) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("Host frame number kept moving during the register reads (%03h -> %03h)", host_before, host_after))
    end
    if (dev0_frame_nr != host_before || dev1_frame_nr != host_before) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("FRAME_NR DEV0=%03h DEV1=%03h, host frame number=%03h", dev0_frame_nr, dev1_frame_nr, host_before))
    end
    seen_high |= host_before;
    seen_low |= ~host_before;
    frame_nr = host_before;
    `uvm_info("USB_SOF_FRAME", $sformatf("DEV0 and DEV1 FRAME_NR=%03h match the host", frame_nr), UVM_LOW)
  endtask

  task check_frame_nr(bit [10:0] target);
    bit [10:0] frame_nr;

    sample_frame_nr(frame_nr);
    // Frames since the load (each SOF wait adds up to one).
    if (!((11'(frame_nr - target)) inside {[STEP_FRAMES - 1:STEP_FRAMES + MAX_ATTEMPTS - 1]})) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("FRAME_NR=%03h is not %0d-%0d frames after the loaded %03h",
        frame_nr, STEP_FRAMES - 1, STEP_FRAMES + MAX_ATTEMPTS - 1, target))
    end
  endtask

  virtual task body();
    bit [10:0] target;
    bit [10:0] frame_nr;
    bit saw_7ff;
    bit saw_000;

    completed = 1'b0;
    seen_high = '0;
    seen_low = '0;
    foreach (FRAME_TARGETS[i]) begin
      target = FRAME_TARGETS[i];
      host_frame(1'b1, target);
      #(STEP_FRAMES * FRAME_PERIOD);
      check_frame_nr(FRAME_TARGETS[i]);
    end
    // USB 2.0 8.3.3: the frame number rolls over after 7FFh. Check 7FFh and 000h themselves.
    target = ROLLOVER_TARGET;
    host_frame(1'b1, target);
    saw_7ff = 1'b0;
    saw_000 = 1'b0;
    for (int i = 0; i < MAX_ROLLOVER_FRAMES && !saw_000; i++) begin
      if (i > 0) begin
        #(NEXT_FRAME_DELAY);
      end
      sample_frame_nr(frame_nr);
      saw_7ff |= (frame_nr == 11'h7FF);
      saw_000 |= (frame_nr == 11'h000);
    end
    if (!saw_7ff || !saw_000) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("Rollover not checked after loading %03h: 7FFh seen=%0b, 000h seen=%0b", ROLLOVER_TARGET, saw_7ff, saw_000))
    end
    // The offset after each load varies, so check later frames until every bit was seen at both levels.
    for (int i = 0; i < MAX_EXTRA_FRAMES && (seen_high & seen_low) != 11'h7FF; i++) begin
      #(NEXT_FRAME_DELAY);
      sample_frame_nr(frame_nr);
    end
    if ((seen_high & seen_low) != 11'h7FF) begin
      `uvm_fatal("USB_SOF_FRAME", $sformatf("FRAME_NR bits not checked at both levels: seen high %03h, seen low %03h", seen_high, seen_low))
    end
    completed = 1'b1;
  endtask
endclass

class usb_sof_frame_number_test extends usb_init_test;
  `uvm_component_utils(usb_sof_frame_number_test)

  function new(string name = "usb_sof_frame_number_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 45ms;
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
