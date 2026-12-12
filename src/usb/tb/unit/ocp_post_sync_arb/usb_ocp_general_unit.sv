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
module usb_ocp_general_unit(output bit done);
  timeunit 1ps;
  timeprecision 1ps;
  import uvm_pkg::*;
  import caliptra_ss_usb_ocp_recovery_tb_pkg::*;
  `include "uvm_macros.svh"

  // CALIPTRA_CTRL/STATUS are integration-defined, not OCP protocol fields.
  localparam logic [31:0] GENERAL_REQUEST = 32'h4;
  localparam int BATCH_ABORTED_BIT = 3;
  typedef enum {NO_USB_ERROR, USB_ERROR_WITH_COMPLETION,
                USB_ERROR_AFTER_COMPLETION} completion_error_t;
  bit clk = 0;
  always #1250 clk = !clk;
  bit rst_n, reservation, setup_vld, xfer_done, xfer_abort, length_error;
  logic [63:0] setup_pkt;
  logic [11:0] setup_generation;
  logic [usb_ocp_recovery_pkg::OCP_RECOVERY_APERTURE_ADDR_W-1:0] haddr;
  logic [1:0] htrans, hresp;
  bit hwrite, hsel;
  logic [31:0] hwdata, hrdata, in_data;
  logic [3:0] in_be;
  logic hready, fw_request, in_vld, in_last;
  int unsigned requests, checks;

  usb_ocp_recovery_top dut(
    .clk(clk), .rst_ni(rst_n),
    .rec_setup_pkt_vld(setup_vld), .rec_setup_pkt(setup_pkt),
    .rec_setup_generation(setup_generation), .rec_setup_owner_ocp(1'b1),
    .rec_post_sync_arb_state(3'd0),
    .rec_ctrl_out_data(32'd0), .rec_ctrl_out_vld(1'b0),
    .rec_ctrl_out_last(1'b0), .rec_ctrl_out_rdy(),
    .rec_ctrl_in_data(in_data), .rec_ctrl_in_be(in_be),
    .rec_ctrl_in_vld(in_vld), .rec_ctrl_in_last(in_last),
    .rec_ctrl_in_rdy(1'b1), .rec_ctrl_in_resp_bytes(), .rec_ctrl_in_resp_known(),
    .rec_ctrl_set_stall(), .rec_ctrl_xfer_done(xfer_done),
    .rec_ctrl_xfer_abort(xfer_abort), .rec_ctrl_fifo_batch_abort(1'b0),
    .rec_ctrl_fifo_batch_reset(1'b0), .rec_ctrl_length_error(length_error),
    .rec_ctrl_crc_error(1'b0), .rec_ocp_path_disable(), .rec_ocp_claim_abort(),
    .rec_fw_protocol_error_req(fw_request), .rec_fifo_free_dwords(),
    .rec_fifo_reservation_active(reservation),
    .rec_ahb_haddr(haddr), .rec_ahb_htrans(htrans), .rec_ahb_hsize(3'b010),
    .rec_ahb_hwrite(hwrite), .rec_ahb_hwdata(hwdata),
    .rec_ahb_hsel(hsel), .rec_ahb_hreadyin(hready),
    .rec_ahb_hrdata(hrdata), .rec_ahb_hreadyout(hready), .rec_ahb_hresp(hresp),
    .payload_available(), .recovery_image_activated()
  );

  always @(posedge clk)
    if (rst_n && fw_request) requests++;

  task automatic tick();
    @(negedge clk);
  endtask

  task automatic check(bit condition, string label);
    if (!condition) `uvm_fatal("OCP_GENERAL_UNIT", label)
    checks++;
  endtask

  task automatic reset_case();
    rst_n = 0;
    reservation = 0;
    setup_vld = 0;
    xfer_done = 0;
    xfer_abort = 0;
    length_error = 0;
    setup_pkt = 0;
    setup_generation = 0;
    haddr = 0;
    htrans = 0;
    hwrite = 0;
    hwdata = 0;
    hsel = 0;
    repeat (3) tick();
    rst_n = 1;
    repeat (3) tick();
    requests = 0;
  endtask

  task automatic malformed_setup();
    // OCP v1.1 9.2: RECOVERY_CTRL requires its three-byte OUT payload.
    setup_pkt = {16'd0,16'd0,8'd0,OCP_CMD_RECOVERY_CTRL,8'd0,8'h21};
    setup_generation++;
    setup_vld = 1;
  endtask

  task automatic ahb_access(bit write_access, logic [11:0] address,
      logic [31:0] data, output logic [31:0] result, input int collision = 0);
    haddr = address;
    hwrite = write_access;
    hsel = 1;
    htrans = 2'b10;
    if (collision == 3) malformed_setup();
    tick();
    hsel = 0;
    htrans = 0;
    hwdata = data;
    setup_vld = 0;
    case (collision)
      1: length_error = 1;
      2: malformed_setup();
      4: xfer_done = 1;
      default: ;
    endcase
    // Sample the completing data phase before the active storage edge.
    for (int i = 0; i < 16; i++) begin
      #1ps;
      if (hready === 1'b1) begin
        check(hresp === 2'b00, "AHB access failed");
        result = hrdata;
        tick();
        setup_vld = 0;
        xfer_done = 0;
        length_error = 0;
        return;
      end
      tick();
      setup_vld = 0;
      xfer_done = 0;
      length_error = 0;
    end
    `uvm_fatal("OCP_GENERAL_UNIT", "AHB completion timed out")
  endtask

  task automatic check_error(logic [7:0] expected_error);
    logic [31:0] value;
    repeat (3) tick();
    ahb_access(0,OCP_ADDR_DEVICE_STATUS,0,value);
    // OCP v1.1 9.2 DEVICE_STATUS byte1 is PROT_ERROR.
    check(value[15:8] === expected_error, $sformatf(
      "EXT PROT_ERROR expected %02h, observed %02h",expected_error,value[15:8]));
  endtask

  task automatic usb_status(logic [7:0] expected_error, bit concurrent_general = 0,
      completion_error_t completion_error = NO_USB_ERROR);
    logic [31:0] unused;
    int unsigned words, received_bytes;
    // OCP v1.1 8.5.1: IN wLength is the USB transfer envelope, not response size.
    setup_pkt = {16'(OCP_USB_MIN_TRANSFER_SIZE),16'd0,
      8'd0,OCP_CMD_DEVICE_STATUS,8'd0,8'ha1};
    setup_generation++;
    setup_vld = 1;
    tick();
    setup_vld = 0;
    words = 0;
    received_bytes = 0;
    for (int i = 0; i < OCP_USB_MIN_TRANSFER_SIZE; i++) begin
      if (in_vld === 1'b1) begin
        if (words == 0)
          check(in_data[15:8] === expected_error, "USB PROT_ERROR differs before clear");
        words++;
        foreach (in_be[lane])
          if (in_be[lane] === 1'b1) received_bytes++;
        if (in_last === 1'b1) begin
          tick();
          check(words >= 2 && received_bytes >= OCP_SPEC_MIN_LEN_DEVICE_STATUS &&
            received_bytes <= OCP_USB_MIN_TRANSFER_SIZE,
            "USB DEVICE_STATUS response is outside its legal envelope");
          if (concurrent_general)
            ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,unused,4);
          else begin
            xfer_done = 1;
            length_error = completion_error == USB_ERROR_WITH_COMPLETION;
            tick();
            xfer_done = 0;
            length_error = 0;
            if (completion_error == USB_ERROR_AFTER_COMPLETION) begin
              length_error = 1;
              tick();
              length_error = 0;
            end
          end
          return;
        end
      end
      tick();
    end
    `uvm_fatal("OCP_GENERAL_UNIT", "USB DEVICE_STATUS did not complete")
  endtask

  initial begin
    logic [31:0] value;
    done = 0;
    checks = 0;
    reset_case();
    ahb_access(0,OCP_ADDR_CALIPTRA_STATUS,0,value);
    check(value[BATCH_ABORTED_BIT] === 1'b0, "Unexpected initial abort history");
    ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,value);
    check_error(OCP_PROTOCOL_ERROR_GENERAL);
    check_error(OCP_PROTOCOL_ERROR_GENERAL);
    check(requests == 1, "No-history GENERAL was not exported exactly once");
    ahb_access(0,OCP_ADDR_CALIPTRA_CTRL,0,value);
    check((value & GENERAL_REQUEST) === 32'd0, "Request did not self-clear");
    usb_status(OCP_PROTOCOL_ERROR_GENERAL,1);
    check_error(OCP_PROTOCOL_ERROR_NONE);

    reset_case();
    reservation = 1;
    ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,value);
    check_error(OCP_PROTOCOL_ERROR_NONE);
    ahb_access(0,OCP_ADDR_CALIPTRA_CTRL,0,value);
    check((value & GENERAL_REQUEST) === 32'd0, "Blocked request did not self-clear");
    reservation = 0;
    check_error(OCP_PROTOCOL_ERROR_NONE);
    check(requests == 0, "Blocked GENERAL escaped or replayed after reservation");
    ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,value);
    check_error(OCP_PROTOCOL_ERROR_GENERAL);
    check(requests == 1, "Fresh post-reservation request was not accepted");

    // Publication-time first-error policy, including the decoder register edge.
    for (int collision = 1; collision <= 3; collision++) begin
      reset_case();
      ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,value,collision);
      check_error(collision == 2 ? OCP_PROTOCOL_ERROR_GENERAL : OCP_PROTOCOL_ERROR_LENGTH);
      check(requests == 1, "Collision did not include an accepted firmware request");
      xfer_abort = 1;
      tick();
      xfer_abort = 0;
      ahb_access(1,OCP_ADDR_CALIPTRA_CTRL,GENERAL_REQUEST,value);
      check_error(collision == 2 ? OCP_PROTOCOL_ERROR_GENERAL : OCP_PROTOCOL_ERROR_LENGTH);
      usb_status(collision == 2 ? OCP_PROTOCOL_ERROR_GENERAL : OCP_PROTOCOL_ERROR_LENGTH);
      check_error(OCP_PROTOCOL_ERROR_NONE);
    end

    // SEM_004 is a public command-block priority contract. These controls
    // distinguish a USB producer from the firmware GENERAL producer.
    reset_case();
    length_error = 1;
    tick();
    length_error = 0;
    check_error(OCP_PROTOCOL_ERROR_LENGTH);
    check_error(OCP_PROTOCOL_ERROR_LENGTH);
    usb_status(OCP_PROTOCOL_ERROR_LENGTH);
    check_error(OCP_PROTOCOL_ERROR_NONE);

    reset_case();
    usb_status(OCP_PROTOCOL_ERROR_NONE,0,USB_ERROR_WITH_COMPLETION);
    check_error(OCP_PROTOCOL_ERROR_NONE);

    reset_case();
    usb_status(OCP_PROTOCOL_ERROR_NONE,0,USB_ERROR_AFTER_COMPLETION);
    check_error(OCP_PROTOCOL_ERROR_LENGTH);
    usb_status(OCP_PROTOCOL_ERROR_LENGTH);
    check_error(OCP_PROTOCOL_ERROR_NONE);
    `uvm_info("OCP_GENERAL_UNIT",
      "OCP_SEM_004_PASS: USB length-error retention, coincident RA clear and later error retention checked through public ports.",
      UVM_NONE)
    `uvm_info("OCP_GENERAL_UNIT", $sformatf(
      "USB_OCP_GENERAL_PASS: checks=%0d no-history/reservation/no-replay/retention/read-clear/publication-priority complete",
      checks),UVM_NONE)
    done = 1;
  end
endmodule
