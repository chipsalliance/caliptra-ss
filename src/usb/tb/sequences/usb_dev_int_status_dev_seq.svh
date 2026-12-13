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

// Firmware side of USB_DEV_INT_STATUS_RW for one controller (device_index).
// NAK phases, in random order, while the EP0 services run:
//   AI / AO: host bulk transfer to the unarmed EP1 IN / EP1 OUT.
//   CI / CO: GET_STATUS(EP1 IN) with the EP0 IN data arm / EP0 OUT status arm
//            held by the service.
//   Each phase checks the endpoint's INTSTAT bit (usbhsd.rdl DEVCMDSTAT.INTONNAK_*):
//   NAKs with the enable clear leave it clear, a NAK after the enable is set
//   sets it, and after write-1-to-clear with the enable clear again it stays
//   clear. Then the buffer is armed and the transfer completes.
// Register phase, after the EP0 services stop: INTSETSTAT reads back INTSTAT,
// write-1-to-set sets EP and DEV_INT bits without clearing others, and INTSTAT
// write-1-to-clear clears them. FRAME_INT is checked the same way inside the
// quiet half period that follows a hardware frame event.
class usb_dev_int_status_dev_seq extends usb_packet_buffer_seq;
  `uvm_object_utils(usb_dev_int_status_dev_seq)

  localparam logic [31:0] BUFFER_BASE = 32'h0000_0400;
  localparam int unsigned NAKS_PER_CHECK = 2;
  // usb_vip_cfg_builder NAK_RETRY_LIMIT is 128; each NAK phase must end well before it.
  localparam int unsigned NAK_BUDGET = 64;
  localparam byte unsigned GET_STATUS = 8'h00;
  localparam byte unsigned ENDPOINT_RECIPIENT_IN = 8'h82;
  localparam logic [15:0] EP1_IN_ADDRESS = 16'h0081;

  usb_ep_sweep_host_seq host;
  usb_dev_int_status_service_seq service;
  usb_toggle_recorder recorder;
  int unsigned slot;
  bit [6:0] address;
  time phase_timeout = 1ms;
  // Optional 3-party barrier with the owner and the other controller:
  // (1) NAK phases end, (2) the owner has stopped the EP0 services.
  uvm_barrier phase_barrier;
  bit completed;

  function new(string name = "usb_dev_int_status_dev_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_INT_STATUS_DEV";
  endfunction

  // DEVCMDSTAT read-modify-write of INTONNAK bits only. The write-1-to-clear
  // fields (SETUP, DCON_C, DSUS_C, DRES_C) are written as 0 to keep pending events.
  task set_intonnak(logic [31:0] mask, bit enable, string label);
    logic [31:0] command;
    logic [31:0] w1c_mask;

    w1c_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.SETUP) |
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DCON_C) |
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DSUS_C) |
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.DRES_C);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    command &= ~w1c_mask;
    command = enable ? (command | mask) : (command & ~mask);
    ral_write32("DEVCMDSTAT.INTONNAK", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    ral_read32("DEVCMDSTAT", p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT, command);
    if ((command & mask) !== (enable ? mask : 32'h0)) begin
      `uvm_fatal(report_id(), $sformatf("%s: INTONNAK mask 0x%08h did not read back %0b: DEVCMDSTAT=0x%08h",
        label, mask, enable, command))
    end
  endtask

  // NAK handshakes from this device's endpoint since a recorder mark. OUT
  // flow control also counts PING tokens (USB 2.0 8.5.1).
  function int unsigned nak_count(int unsigned since, int unsigned ep_number, usb_direction_e direction);
    int unsigned count;

    count = 0;
    for (int unsigned index = since; index < recorder.records.size(); index++) begin
      usb_toggle_record record;

      record = recorder.records[index];
      if (record.device_address != address || record.endpoint_number != ep_number ||
          !record.has_handshake || record.handshake_pid != svt_usb_packet::NAK) begin
        continue;
      end
      if (direction == USB_DIRECTION_IN ? record.token_pid == svt_usb_packet::IN :
                                          record.token_pid inside {svt_usb_packet::OUT, svt_usb_packet::PING}) begin
        count++;
      end
    end
    return count;
  endfunction

  task wait_naks(int unsigned since, int unsigned ep_number, usb_direction_e direction, int unsigned count, string label);
    realtime deadline;

    deadline = $realtime + phase_timeout;
    while (nak_count(since, ep_number, direction) < count) begin
      if ($realtime >= deadline) begin
        `uvm_fatal(report_id(), $sformatf("%s: saw %0d of %0d NAKs within %0t", label,
          nak_count(since, ep_number, direction), count, phase_timeout))
      end
      #100ns;
    end
  endtask

  task expect_intstat(logic [31:0] bit_mask, bit expected, string label);
    logic [31:0] status;

    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    if ((status & bit_mask) !== (expected ? bit_mask : 32'h0)) begin
      `uvm_fatal(report_id(), $sformatf("%s: INTSTAT bits 0x%08h expected %0b, INTSTAT=0x%08h", label, bit_mask, expected, status))
    end
  endtask

  // The three INTONNAK checks on one endpoint whose host traffic is being NAKed.
  task check_nak_interrupt(int unsigned ep_number, usb_direction_e direction, logic [31:0] bit_mask,
                           logic [31:0] enable_mask, int unsigned start_mark, string label);
    logic [31:0] status;
    int unsigned mark;

    // A fresh mark: the NAKs must follow the caller's clear of the bit.
    mark = recorder.mark();
    wait_naks(mark, ep_number, direction, NAKS_PER_CHECK, {label, " with the enable clear"});
    expect_intstat(bit_mask, 1'b0, {label, " NAK with the enable clear"});
    mark = recorder.mark();
    set_intonnak(enable_mask, 1'b1, label);
    poll_csr_bits({label, " NAK interrupt"}, p_sequencer.reg_model.combo.dev0_csr.INTSTAT, bit_mask, 1'b1, phase_timeout, status);
    wait_naks(mark, ep_number, direction, 1, {label, " with the enable set"});
    set_intonnak(enable_mask, 1'b0, label);
    ral_write32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, bit_mask);
    expect_intstat(bit_mask, 1'b0, {label, " write-1-to-clear"});
    mark = recorder.mark();
    wait_naks(mark, ep_number, direction, NAKS_PER_CHECK, {label, " after the enable was cleared"});
    expect_intstat(bit_mask, 1'b0, {label, " NAK after the enable was cleared"});
    if (nak_count(start_mark, ep_number, direction) > NAK_BUDGET) begin
      `uvm_fatal(report_id(), $sformatf("%s: %0d NAKs exceed the %0d budget", label, nak_count(start_mark, ep_number, direction), NAK_BUDGET))
    end
    `uvm_info(report_id(), $sformatf("%s: NAK interrupt checks passed after %0d NAKs", label,
      nak_count(start_mark, ep_number, direction)), UVM_LOW)
  endtask

  // INTONNAK_AI / INTONNAK_AO on a generic bulk endpoint.
  task run_generic_phase(usb_endpoint_cfg endpoint, logic [31:0] enable_mask, string label);
    usb_ep_entry_t entry;
    usb_ep_entry_t armed;
    usb_ep_entry_t writeback;
    byte unsigned out_data[$];
    byte unsigned in_data[$];
    logic [31:0] buffer;
    logic [7:0] base;
    int unsigned bytes;
    int unsigned start_mark;
    bit in_direction;
    bit done;

    in_direction = endpoint.direction == USB_DIRECTION_IN;
    bytes = endpoint.max_packet_size;
    buffer = BUFFER_BASE + endpoint.physical_index() * packet_allocation_bytes(bytes);
    base = 8'(8'h3c + device_index * 8'h40 + endpoint.physical_index());
    set_intonnak(enable_mask, 1'b0, label);
    clear_endpoint_interrupt(endpoint);
    expect_intstat(endpoint.csr_bit_mask(), 1'b0, {label, " start"});
    read_endpoint_entry(endpoint, entry);
    if (entry.active !== 1'b0) begin
      `uvm_fatal(report_id(), $sformatf("%s: endpoint must start unarmed: %s", label, describe_entry(entry)))
    end
    prepare_packet_region(buffer, bytes, bytes, base, in_direction, USB_PACKET_PAYLOAD_ONLY);
    for (int unsigned i = 0; i < bytes && !in_direction; i++) begin
      out_data.push_back(packet_pattern_byte(base, i));
    end
    start_mark = recorder.mark();
    done = 1'b0;
    fork
      begin
        host.bulk(slot, address, endpoint, bytes, out_data, 1'b0, label, in_data);
        done = 1'b1;
      end
    join_none
    check_nak_interrupt(endpoint.ep_number, endpoint.direction, endpoint.csr_bit_mask(), enable_mask, start_mark, label);
    // The bit came from the NAK path: the buffer was never armed.
    read_endpoint_entry(endpoint, entry);
    if (entry.active !== 1'b0) begin
      `uvm_fatal(report_id(), $sformatf("%s: endpoint became active before it was armed: %s", label, describe_entry(entry)))
    end
    arm_endpoint(endpoint, bytes, buffer, armed);
    writeback = armed;
    writeback.toggle_reset = 1'b0;
    check_packet_retired_until(endpoint, writeback, bytes, $realtime + phase_timeout, label);
    wait (done);
    wait_for_endpoint_interrupt(endpoint, phase_timeout);
    expect_intstat(endpoint.csr_bit_mask(), 1'b0, {label, " retire write-1-to-clear"});
    if (in_direction) begin
      foreach (in_data[i]) begin
        if (in_data[i] !== packet_pattern_byte(base, i)) begin
          `uvm_fatal(report_id(), $sformatf("%s IN byte %0d: host received 0x%02h, expected 0x%02h",
            label, i, in_data[i], packet_pattern_byte(base, i)))
        end
      end
    end else begin
      check_packet_region(buffer, bytes, bytes, base, 1'b0, label, USB_PACKET_PAYLOAD_ONLY);
    end
    `uvm_info(report_id(), $sformatf("%s phase complete", label), UVM_LOW)
  endtask

  // INTONNAK_CI / INTONNAK_CO on EP0: GET_STATUS(EP1 IN) with one EP0 arm held.
  // CI holds the IN data stage; CO holds the OUT status stage (USB 2.0 8.5.3).
  task run_ep0_phase(usb_direction_e direction, logic [31:0] enable_mask, string label);
    byte unsigned status[$];
    logic [31:0] bit_mask;
    int unsigned start_mark;
    bit done;
    bit held;

    bit_mask = direction == USB_DIRECTION_IN ?
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0IN) :
               ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0OUT);
    set_intonnak(enable_mask, 1'b0, label);
    service.hold(direction);
    start_mark = recorder.mark();
    done = 1'b0;
    fork
      begin
        host.control(slot, address, ENDPOINT_RECIPIENT_IN, GET_STATUS, 0, EP1_IN_ADDRESS, 2, label, status);
        done = 1'b1;
      end
    join_none
    held = 1'b0;
    fork
      begin
        fork
          begin
            service.holding.wait_on();
            held = 1'b1;
          end
          begin
            #(phase_timeout);
          end
        join_any
        disable fork;
      end
    join
    if (!held) begin
      `uvm_fatal(report_id(), $sformatf("%s: the EP0 service did not reach the held arm within %0t", label, phase_timeout))
    end
    // The service is blocked before the arm. SETUP and earlier stages may have
    // set this bit; start the checks from a cleared bit.
    ral_write32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, bit_mask);
    expect_intstat(bit_mask, 1'b0, {label, " start"});
    check_nak_interrupt(0, direction, bit_mask, enable_mask, start_mark, label);
    service.release_hold();
    wait (done);
    if (status.size() != 2 || status[0] !== 8'h00 || status[1] !== 8'h00) begin
      `uvm_fatal(report_id(), $sformatf("%s: GET_STATUS(EP1 IN) returned %p, expected not halted", label, status))
    end
    `uvm_info(report_id(), $sformatf("%s phase complete", label), UVM_LOW)
  endtask

  // Check FRAME_INT clear, write-1-to-set and write-1-to-clear through INTSTAT
  // and INTSETSTAT. Hardware also sets FRAME_INT on each (micro)frame event
  // (usb_reg_if.m.vhdl:813-815). usb_pie.m.vhdl:4243-4265 raises that event at
  // an SOF or at the frame timer expiry and reloads the timer to one period;
  // an SOF raises the next event only once the timer is below half a period.
  // So after a hardware set no other set can occur for half a period: align to
  // one, then finish all checks within a quarter period.
  task check_frame_int(logic [31:0] frame_mask);
    time frame_period;
    realtime aligned;
    logic [31:0] status;
    logic [31:0] set_status;

    frame_period = p_sequencer.cfg.speed == USB_SPEED_FULL ? USB_FS_FRAME_PERIOD : 125us;
    ral_write32("INTSTAT.FRAME_INT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, frame_mask);
    poll_csr_bits("Hardware FRAME_INT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, frame_mask, 1'b1, 4 * frame_period, status);
    aligned = $realtime;
    for (int unsigned step = 0; step < 3; step++) begin
      bit expected;

      case (step)
        0: begin
          ral_write32("INTSTAT.FRAME_INT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, frame_mask);
          expected = 1'b0;
        end
        1: begin
          ral_write32("INTSETSTAT.FRAME_INT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, frame_mask);
          expected = 1'b1;
        end
        default: begin
          ral_write32("INTSTAT.FRAME_INT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, frame_mask);
          expected = 1'b0;
        end
      endcase
      ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
      ral_read32("INTSETSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, set_status);
      if ((status & frame_mask) !== (expected ? frame_mask : 32'h0) || (set_status & frame_mask) !== (expected ? frame_mask : 32'h0)) begin
        `uvm_fatal(report_id(), $sformatf("FRAME_INT step %0d expected %0b: INTSTAT=0x%08h INTSETSTAT=0x%08h", step, expected, status, set_status))
      end
    end
    if ($realtime - aligned >= frame_period / 4) begin
      `uvm_fatal(report_id(), $sformatf("FRAME_INT checks took %0t, too long to exclude a hardware frame event (limit %0t)",
        $realtime - aligned, frame_period / 4))
    end
  endtask

  // INTSETSTAT read and write-1-to-set (usbhsd.rdl INTSETSTAT), then INTSTAT
  // write-1-to-clear. Runs with no EP0 service and no host traffic.
  task run_register_phase();
    logic [31:0] ep_mask;
    logic [31:0] frame_mask;
    logic [31:0] dev_mask;
    logic [31:0] stable_mask;
    logic [31:0] patterns[2];
    logic [31:0] expected;
    logic [31:0] status;
    logic [31:0] set_status;

    frame_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT.FRAME_INT);
    dev_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT.DEV_INT);
    ep_mask = (32'h1 << (USB_DEV0_NBPHYSEP + 2)) - 1;
    // Hardware sets FRAME_INT on each (micro)frame event, so it is checked
    // separately by check_frame_int().
    stable_mask = ep_mask | dev_mask;
    patterns[0] = ep_mask & 32'h1555_5555;
    patterns[1] = ep_mask & 32'h2aaa_aaaa;

    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    ral_read32("INTSETSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, set_status);
    if ((status & stable_mask) !== 32'h0 || (set_status & stable_mask) !== 32'h0) begin
      `uvm_fatal(report_id(), $sformatf("Register phase must start idle: INTSTAT=0x%08h INTSETSTAT=0x%08h", status, set_status))
    end

    expected = 32'h0;
    for (int unsigned step = 0; step < 3; step++) begin
      logic [31:0] write_value;

      case (step)
        0: write_value = patterns[0] | dev_mask;
        1: write_value = 32'h0;
        default: write_value = patterns[1];
      endcase
      ral_write32("INTSETSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, write_value);
      expected |= write_value & stable_mask;
      ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
      ral_read32("INTSETSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, set_status);
      if ((status & stable_mask) !== expected || (set_status & stable_mask) !== expected) begin
        `uvm_fatal(report_id(), $sformatf("INTSETSTAT write 0x%08h: expected 0x%08h, INTSTAT=0x%08h INTSETSTAT=0x%08h",
          write_value, expected, status, set_status))
      end
    end
    if (expected !== stable_mask) begin
      `uvm_fatal(report_id(), $sformatf("Register phase set 0x%08h, expected every EP and DEV_INT bit 0x%08h", expected, stable_mask))
    end

    ral_write32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, stable_mask);
    ral_read32("INTSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, status);
    ral_read32("INTSETSTAT", p_sequencer.reg_model.combo.dev0_csr.INTSETSTAT, set_status);
    if ((status & stable_mask) !== 32'h0 || (set_status & stable_mask) !== 32'h0) begin
      `uvm_fatal(report_id(), $sformatf("INTSTAT write-1-to-clear left bits: INTSTAT=0x%08h INTSETSTAT=0x%08h", status, set_status))
    end
    check_frame_int(frame_mask);
    `uvm_info(report_id(), $sformatf("DEV%0d INTSETSTAT read, write-1-to-set and INTSTAT write-1-to-clear checks passed", device_index), UVM_LOW)
  endtask

  virtual task body();
    usb_endpoint_cfg ep1_in;
    usb_endpoint_cfg ep1_out;
    int unsigned order[$];

    completed = 1'b0;
    if (host == null || service == null || recorder == null) begin
      `uvm_fatal(report_id(), "The interrupt status sequence requires a host, its EP0 service and a recorder")
    end
    ep1_in = get_endpoint(1, USB_DIRECTION_IN);
    ep1_out = get_endpoint(1, USB_DIRECTION_OUT);
    order = '{0, 1, 2, 3};
    order.shuffle();
    foreach (order[i]) begin
      string label;

      case (order[i])
        0: begin
          label = $sformatf("DEV%0d_AI", device_index);
          run_generic_phase(ep1_in, ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_AI), label);
        end
        1: begin
          label = $sformatf("DEV%0d_AO", device_index);
          run_generic_phase(ep1_out, ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_AO), label);
        end
        2: begin
          label = $sformatf("DEV%0d_CI", device_index);
          run_ep0_phase(USB_DIRECTION_IN, ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_CI), label);
        end
        default: begin
          label = $sformatf("DEV%0d_CO", device_index);
          run_ep0_phase(USB_DIRECTION_OUT, ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.DEVCMDSTAT.INTONNAK_CO), label);
        end
      endcase
    end
    if (phase_barrier != null) begin
      phase_barrier.wait_for();
      phase_barrier.wait_for();
    end
    run_register_phase();
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("DEV%0d interrupt status checks complete", device_index), UVM_LOW)
  endtask
endclass
