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

// USB 2.0 8.3.4 and 5.8.3: vary the last payload byte across a packet RAM row.
class usb_out_data_field_seq extends usb_bulk_transfer_base_seq;
  `uvm_object_utils(usb_out_data_field_seq)

  localparam int ROW_BYTES = USB_PACKET_RAM_DATA_WIDTH / 8;
  localparam logic [31:0] OUT_BUFFER = 32'h1000;

  covergroup data_field_cg with function sample(bit hs, bit near_mps, int last_lane, bit starts_ff);
    cp_speed: coverpoint hs;
    cp_range: coverpoint near_mps;
    cp_lane: coverpoint last_lane { bins lanes[] = {[0:ROW_BYTES-1]}; }
    cp_base: coverpoint starts_ff;
    out_field: cross cp_speed, cp_range, cp_lane, cp_base;
  endgroup

  function new(string name = "usb_out_data_field_seq");
    super.new(name);
    data_field_cg = new();
  endfunction

  virtual task run_scenario();
    bulk_op_t request;
    bulk_check_state_t state;
    int mps = out_endpoint.max_packet_size;
    bit hs = p_sequencer.cfg.speed == USB_SPEED_HIGH;
    time timeout = hs ? usb_transfer_length_seq::HS_TRANSFER_TIMEOUT : USB_FS_BULK_PAIR_TIMEOUT;

    for (int region = 0; region < 2; region++) begin
      for (int lane = 0; lane < ROW_BYTES; lane++) begin
        int bytes = (region ? mps - ROW_BYTES : 0) + lane + 1;
        for (int pattern = 0; pattern < 2; pattern++) begin
          request = make_op(out_endpoint, bytes, $sformatf("OUT_%0d_pattern%0d", bytes, pattern), timeout);
          request.host_timeout = timeout;
          request.payload_base = pattern ? 8'hff : 8'h00;
          request.buffers.push_back(make_buffer(OUT_BUFFER, mps, mps, bytes, USB_PACKET_GUARDED));
          execute_op(request, state);
          data_field_cg.sample(hs, bytes > ROW_BYTES, (bytes - 1) % ROW_BYTES, request.payload_base == 8'hff);
        end
      end
    end
  endtask

  virtual function void check_totals();
    if (checked_cases != 4 * ROW_BYTES || data_buffer_checks != checked_cases)
      `uvm_fatal("USB_OUT_FIELD", $sformatf("Expected %0d OUT transfers, checked %0d transfers and %0d buffers", 4 * ROW_BYTES, checked_cases, data_buffer_checks))
  endfunction
endclass
