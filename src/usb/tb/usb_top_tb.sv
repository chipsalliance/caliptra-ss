// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// you may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
`include "uvm_macros.svh"
`include "svt_usb_defines.svi"
`include "svt_usb_if.uvm.svi"
`include "verilog/src/vcs/svt_usb_phy_ulpi_constants.vp"
`include "verilog/src/vcs/svt_usb_phy_ulpi.vp"

// Standalone UVM harness for the compound USB subsystem. It supplies four
// independent AXI managers, two packet SRAMs, and SVT UTMI and ULPI PHY paths.
// usb_base_test selects one PHY at time zero through usb_phy_sel_if; the
// unselected PHY clock is tied low for the whole test. The DUT remains in
// device mode; unused host and test controls are tied to their inactive values.
module usb_top_tb;
  timeunit 1ns;
  timeprecision 1ps;

  import uvm_pkg::*;
  import aaxi_pkg::*;
  import usb_tb_pkg::*;

  // --------------------------------------------------------------------------
  // Configuration and internal signals
  // --------------------------------------------------------------------------
  // PHY clk is fixed 60MHz, this is also the minimum for AXI clk
  localparam realtime USB_PHY_CLOCK_HALF_PERIOD = 8.333ns;
  // Baseline AXI clk, variations are randomized in generate_bus_clock
  localparam realtime USB_AXI_FAST_CLOCK_PERIOD = 2.5ns;

  // Clock, reset, and global testbench control.
  logic bus_clk = 0;
  logic phy_clk = 0;
  logic bus_reset_n;
  usb_bus_reset_if bus_reset_ctrl(bus_clk);
  assign bus_reset_n = bus_reset_ctrl.reset_n;
  logic phy_clock_locked = 0;
  usb_hub_image_control_if hub_image_control(bus_clk, bus_reset_n);
  usb_ocp_fsm_observation_if ocp_fsm_observation (
    .clk(bus_clk), .rst_n(bus_reset_n),
    .arb_state(dut.rec_post_sync_arb_state_w),
    .decoder_state(dut.u_ocp_recovery.u_a2_ctrl_decode.state_q),
    .setup_vld(dut.rec_setup_pkt_vld_w), .setup_pkt(dut.rec_setup_pkt_w),
    .setup_generation(dut.rec_setup_generation_w),
    .setup_owner_ocp(dut.rec_setup_owner_ocp_w),
    .ctrl_out_vld(dut.rec_ctrl_out_vld_w), .ctrl_out_rdy(dut.rec_ctrl_out_rdy_w),
    .ctrl_in_vld(dut.rec_ctrl_in_vld_w), .ctrl_in_rdy(dut.rec_ctrl_in_rdy_w),
    .ctrl_abort(dut.rec_ctrl_xfer_abort_w), .ctrl_done(dut.rec_ctrl_xfer_done_w),
    .claim_abort(dut.rec_ocp_claim_abort_w),
    .fifo_batch_reset(dut.rec_ctrl_fifo_batch_reset_w),
    .fw_error_req(dut.rec_fw_protocol_error_req_w),
    .fifo_reservation_active(dut.rec_fifo_reservation_active_w)
  );

  // IEEE 1800-2023 14.10: this event follows the reset's active/NBA effects in Observed.
  // It synchronizes bootstrap without waiting for a bus-clock edge or advancing time.
  clocking reset_asserted_cb @(negedge bus_reset_n);
  endclocking

  // Runtime PHY selection. Each mode models an SoC with only that PHY, so the
  // unselected PHY clock stays low; the selected one is never gated here.
  usb_phy_sel_if phy_sel();
  wire usb_utmi_selected = phy_sel.locked === 1'b1 && phy_sel.ulpi === 1'b0;
  wire usb_ulpi_selected = phy_sel.locked === 1'b1 && phy_sel.ulpi === 1'b1;
  wire dut_utmi_clk = usb_utmi_selected ? usb_20_mac_if.utmi_dut_mac_if.CLK : 1'b0;
  wire dut_ulpi_clk = usb_ulpi_selected ? usb_20_ulpi_if.ulpi_dut_mac_if.clock : 1'b0;

  // ULPI connections between the DUT and the SVT ULPI transceiver.
  bit ulpi_ddr = $test$plusargs("USB_ULPI_DDR");
  // USB_self_powered pin (GetStatus(DEVICE) D0, USB 2.0 9.4.5); +usb_bus_powered drives it low.
  bit usb_self_powered = !$test$plusargs("usb_bus_powered");
  wire [7:0] ulpi_link_rxdata;
  wire [7:0] ulpi_link_data;
  wire ulpi_link_oe;

  // UTMI connections between the DUT and the SVT USB VIP.
  logic [7:0] dut_utmi_txdata;
  logic dut_utmi_txvalid;
  logic dut_utmi_reset;
  logic dut_utmi_suspendm;
  logic dut_utmi_xcvrselect;
  logic dut_utmi_termselect;
  logic [1:0] dut_utmi_opmode;
  logic [1:0] usb_dut_vip_xcvrselect;
  localparam logic [7:0] USB_ACK_PID_BYTE = 8'hd2;
  logic [7:0] dut_utmi_rxdata;
  bit final_in_ack_armed = 0;

  // USB 2.0 8.5.3.3: corrupt only the DUT's copy of the final IN ACK.
  // The host VIP still sees its successful ACK and proceeds to OUT STATUS.
  assign dut_utmi_rxdata = usb_20_mac_if.utmi_dut_mac_if.DataOut[7:0] ^
    ((final_in_ack_armed && usb_20_mac_if.utmi_dut_mac_if.RXActive &&
      usb_20_mac_if.utmi_dut_mac_if.RXValid) ? 8'h10 : 8'h00);

  initial begin
    uvm_event arm;
    arm = uvm_event_pool::get_global(usb_ocp_ep0_retry_control::FINAL_ACK_ARM);
    arm.wait_trigger();
    final_in_ack_armed = 1;
  end

  always @(posedge usb_20_mac_if.utmi_dut_mac_if.CLK) begin
    if (final_in_ack_armed && usb_20_mac_if.utmi_dut_mac_if.RXActive &&
        usb_20_mac_if.utmi_dut_mac_if.RXValid) begin
      if (usb_20_mac_if.utmi_dut_mac_if.DataOut[7:0] !== USB_ACK_PID_BYTE ||
          dut_utmi_rxdata !== (USB_ACK_PID_BYTE ^ 8'h10))
        `uvm_fatal("OCP_FINAL_IN_ACK", "Selected DUT receive byte is not the corrupted host ACK")
      uvm_event_pool::get_global(usb_ocp_ep0_retry_control::FINAL_ACK_HIT).trigger();
      final_in_ack_armed <= 0;
      `uvm_info("OCP_FINAL_IN_ACK",
        "DUT samples ACK PID c2 instead of host/VIP d2; PID complement invalid", UVM_NONE)
    end
  end

  // ULPI form of the same injection. ULPI 1.1 3.8.2.4: during USB receive nxt
  // equals RxValid, and the cycle where dir rises is a turnaround, so a receive
  // byte needs dir high on the previous cycle. RX CMDs and register reads have
  // nxt low. Only the DUT's copy of the byte is corrupted.
  logic [7:0] dut_ulpi_rxdata;
  bit ulpi_dir_q;
  wire ulpi_final_ack_rx = usb_ulpi_selected && final_in_ack_armed && ulpi_dir_q &&
    usb_20_ulpi_if.ulpi_dut_mac_if.dir === 1'b1 && usb_20_ulpi_if.ulpi_dut_mac_if.nxt === 1'b1;
  assign dut_ulpi_rxdata = ulpi_link_rxdata ^ (ulpi_final_ack_rx ? 8'h10 : 8'h00);

  always @(posedge usb_20_ulpi_if.ulpi_dut_mac_if.clock) begin
    ulpi_dir_q <= usb_20_ulpi_if.ulpi_dut_mac_if.dir === 1'b1;
    if (ulpi_final_ack_rx) begin
      if (ulpi_link_rxdata !== USB_ACK_PID_BYTE || dut_ulpi_rxdata !== (USB_ACK_PID_BYTE ^ 8'h10))
        `uvm_fatal("OCP_FINAL_IN_ACK", "Selected DUT ULPI receive byte is not the corrupted host ACK")
      uvm_event_pool::get_global(usb_ocp_ep0_retry_control::FINAL_ACK_HIT).trigger();
      final_in_ack_armed <= 0;
      `uvm_info("OCP_FINAL_IN_ACK",
        "DUT samples ULPI ACK PID c2 instead of host/VIP d2; PID complement invalid", UVM_NONE)
    end
  end

  // Device 0 packet-memory signals.
  logic [63:0] dev0_memory_read_data;
  logic [63:0] dev0_memory_write_data;
  logic [63:0] dev0_memory_write_mask;
  logic [$clog2(USB_DEV0_RAM_DEPTH)-1:0] dev0_memory_address;
  logic dev0_memory_request;
  logic dev0_memory_write_enable_n;

  // Device 1 packet-memory signals.
  logic [63:0] dev1_memory_read_data;
  logic [63:0] dev1_memory_write_data;
  logic [63:0] dev1_memory_write_mask;
  logic [$clog2(USB_DEV1_RAM_DEPTH)-1:0] dev1_memory_address;
  logic dev1_memory_request;
  logic dev1_memory_write_enable_n;

  // --------------------------------------------------------------------------
  // Testbench interfaces
  // --------------------------------------------------------------------------
  svt_usb_if usb_20_mac_if();
  svt_usb_if usb_20_ulpi_if();
  logic ocp_payload_available;
  logic ocp_image_activated;
  usb_ocp_recovery_if ocp_recovery_if (
    .payload_available(ocp_payload_available),
    .image_activated(ocp_image_activated)
  );

  // One AXI USER filter policy interface per wrapper policy input group.
  usb_axi_user_filter_if #(
    .UW(usb_tb_pkg::USB_TB_AXI_USER_WIDTH),
    .NUM_USERS(usb_tb_pkg::USB_COMBO_NUM_PRIV_AXI_USERS)
  ) combo_filter_if (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );

  usb_axi_user_filter_if #(
    .UW(usb_tb_pkg::USB_TB_AXI_USER_WIDTH),
    .NUM_USERS(usb_tb_pkg::USB_DEV1_NUM_PRIV_AXI_USERS)
  ) dev1_filter_if (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );

  // Low-power AXI handshaking is outside this focused TB, so each manager
  // permanently requests an active interface and leaves status outputs open.
  aaxi_intf combo_manager_vif (
    .ACLK(bus_clk),
    .ARESETn(bus_reset_n),
    .CACTIVE(),
    .CSYSREQ(1'b1),
    .CSYSACK()
  );
  aaxi_intf dev0_memory_manager_vif (
    .ACLK(bus_clk),
    .ARESETn(bus_reset_n),
    .CACTIVE(),
    .CSYSREQ(1'b1),
    .CSYSACK()
  );
  aaxi_intf dev1_csr_manager_vif (
    .ACLK(bus_clk),
    .ARESETn(bus_reset_n),
    .CACTIVE(),
    .CSYSREQ(1'b1),
    .CSYSACK()
  );
  aaxi_intf dev1_memory_manager_vif (
    .ACLK(bus_clk),
    .ARESETn(bus_reset_n),
    .CACTIVE(),
    .CSYSREQ(1'b1),
    .CSYSACK()
  );

  // Parameterized AXI interfaces connect the managers to the DUT.
  axi_if #(
    .AW(USB_AXI_ADDR_WIDTH),
    .DW(USB_AXI_DATA_WIDTH),
    .IW(USB_TB_AXI_ID_WIDTH),
    .UW(USB_TB_AXI_USER_WIDTH)
  ) combo_axi_bus (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );
  axi_if #(
    .AW(USB_AXI_ADDR_WIDTH),
    .DW(USB_AXI_DATA_WIDTH),
    .IW(USB_TB_AXI_ID_WIDTH),
    .UW(USB_TB_AXI_USER_WIDTH)
  ) dev0_memory_axi_bus (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );
  axi_if #(
    .AW(USB_AXI_ADDR_WIDTH),
    .DW(USB_AXI_DATA_WIDTH),
    .IW(USB_TB_AXI_ID_WIDTH),
    .UW(USB_TB_AXI_USER_WIDTH)
  ) dev1_csr_axi_bus (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );
  axi_if #(
    .AW(USB_AXI_ADDR_WIDTH),
    .DW(USB_AXI_DATA_WIDTH),
    .IW(USB_TB_AXI_ID_WIDTH),
    .UW(USB_TB_AXI_USER_WIDTH)
  ) dev1_memory_axi_bus (
    .clk(bus_clk),
    .rst_n(bus_reset_n)
  );

  // --------------------------------------------------------------------------
  // Testbench infrastructure
  // --------------------------------------------------------------------------
  `ifndef VERILATOR
  usb_cov_bind i_usb_cov_bind();
  `endif

  // Each connection adapts one Avery manager to the DUT's AXI interface.
  usb_axi_manager_connection #(
    .MANAGER_NAME("combo")
  ) combo_axi_connection (
    .clk(bus_clk),
    .rst_n(bus_reset_n),
    .manager_vif(combo_manager_vif),
    .axi_bus(combo_axi_bus)
  );
  usb_axi_manager_connection #(
    .MANAGER_NAME("dev0_memory")
  ) dev0_memory_axi_connection (
    .clk(bus_clk),
    .rst_n(bus_reset_n),
    .manager_vif(dev0_memory_manager_vif),
    .axi_bus(dev0_memory_axi_bus)
  );
  usb_axi_manager_connection #(
    .MANAGER_NAME("dev1_csr")
  ) dev1_csr_axi_connection (
    .clk(bus_clk),
    .rst_n(bus_reset_n),
    .manager_vif(dev1_csr_manager_vif),
    .axi_bus(dev1_csr_axi_bus)
  );
  usb_axi_manager_connection #(
    .MANAGER_NAME("dev1_memory")
  ) dev1_memory_axi_connection (
    .clk(bus_clk),
    .rst_n(bus_reset_n),
    .manager_vif(dev1_memory_manager_vif),
    .axi_bus(dev1_memory_axi_bus)
  );

  // The packet SRAMs adapt active-low write enables and bit-granular masks.
  caliptra_prim_generic_ram_1p #(
    .Width(64),
    .Depth(USB_DEV0_RAM_DEPTH),
    .DataBitsPerMask(1)
  ) dev0_packet_memory (
    .clk_i(bus_clk),
    .req_i(dev0_memory_request),
    .write_i(~dev0_memory_write_enable_n),
    .addr_i(dev0_memory_address),
    .wdata_i(dev0_memory_write_data),
    .wmask_i(dev0_memory_write_mask),
    .rdata_o(dev0_memory_read_data),
    .cfg_i('0)
  );

  caliptra_prim_generic_ram_1p #(
    .Width(64),
    .Depth(USB_DEV1_RAM_DEPTH),
    .DataBitsPerMask(1)
  ) dev1_packet_memory (
    .clk_i(bus_clk),
    .req_i(dev1_memory_request),
    .write_i(~dev1_memory_write_enable_n),
    .addr_i(dev1_memory_address),
    .wdata_i(dev1_memory_write_data),
    .wmask_i(dev1_memory_write_mask),
    .rdata_o(dev1_memory_read_data),
    .cfg_i('0)
  );

  usb_packet_memory_monitor_if dev1_memory_monitor (
    .clk(bus_clk),
    .req(dev1_memory_request),
    .write(~dev1_memory_write_enable_n),
    .word_addr(32'(dev1_memory_address))
  );

  // --------------------------------------------------------------------------
  // Device under test
  // --------------------------------------------------------------------------
  // Keep the DUT connected to the SVT UTMI interface in both scenarios;
  // register-only tests use the same wiring, not a separate idle-PHY fallback.
  ip_xxx_3511_hs_mem_compound_wrapper #(
    .C_HUB_FIFO_SIZE(USB_HUB_FIFO_SIZE),
    .COMBO_NUM_PRIV_AXI_USERS(USB_COMBO_NUM_PRIV_AXI_USERS),
    .DEV1_NUM_PRIV_AXI_USERS(USB_DEV1_NUM_PRIV_AXI_USERS),
    .C_DEV0_RAM_ADDRWIDTH($clog2(USB_DEV0_RAM_DEPTH)),
    .C_DEV1_RAM_ADDRWIDTH($clog2(USB_DEV1_RAM_DEPTH)),
    .C_DEV0_NBPHYSEP(USB_DEV0_NBPHYSEP),
    .C_DEV1_NBPHYSEP(USB_DEV1_NBPHYSEP),
    .C_EPUB(USB_EPUB),
    .C_DAUB(USB_DAUB),
    .C_DALB(USB_DALB),
    .C_SINGLE_BUFFER_SUPPORTED(USB_SINGLE_BUFFER_SUPPORTED),
    .C_DOUBLE_BUFFER_SUPPORTED(USB_DOUBLE_BUFFER_SUPPORTED),
    .C_TOGGLE_REG_READABLE(USB_TOGGLE_REG_READABLE),
    .C_EPFIFO_PAGE(USB_EPFIFO_PAGE),
    .C_DATAFIFO_PAGE(USB_DATAFIFO_PAGE),
    .G_SIM_CHIRP_TIMERS(1)
  ) dut (
    .usb_axi_aclk(bus_clk),
    .usb_axi_aresetn(bus_reset_n),
    .combo_enable_axi_user_filtering_i(combo_filter_if.enable_axi_user_filtering),
    .combo_priv_axi_users_i(combo_filter_if.priv_axi_users),
    .dev1_enable_axi_user_filtering_i(dev1_filter_if.enable_axi_user_filtering),
    .dev1_priv_axi_users_i(dev1_filter_if.priv_axi_users),
    .combo_axi_if_w_sub(combo_axi_bus),
    .combo_axi_if_r_sub(combo_axi_bus),
    .dev0_mem_axi_if_w_sub(dev0_memory_axi_bus),
    .dev0_mem_axi_if_r_sub(dev0_memory_axi_bus),
    .dev1_csr_axi_if_w_sub(dev1_csr_axi_bus),
    .dev1_csr_axi_if_r_sub(dev1_csr_axi_bus),
    .dev1_mem_axi_if_w_sub(dev1_memory_axi_bus),
    .dev1_mem_axi_if_r_sub(dev1_memory_axi_bus),
    .dev0_mem_q(dev0_memory_read_data),
    .dev0_mem_d(dev0_memory_write_data),
    .dev0_mem_cs(dev0_memory_request),
    .dev0_mem_a(dev0_memory_address),
    .dev0_mem_web_out(dev0_memory_write_enable_n),
    .dev0_mem_bsel(dev0_memory_write_mask),
    .dev1_mem_q(dev1_memory_read_data),
    .dev1_mem_d(dev1_memory_write_data),
    .dev1_mem_cs(dev1_memory_request),
    .dev1_mem_a(dev1_memory_address),
    .dev1_mem_web_out(dev1_memory_write_enable_n),
    .dev1_mem_bsel(dev1_memory_write_mask),
    .dev0_usb_irq(),
    .dev0_usb_fiq(),
    .dev1_usb_irq(),
    .dev1_usb_fiq(),
    .usb_frametoggle(),
    .payload_available     (ocp_payload_available),
    .ocp_firmware_activated(ocp_image_activated),
    // Device-mode VBus indication comes from the selected SVT PHY path.
    .USB_VBus(usb_ulpi_selected ? usb_20_ulpi_if.utmi_dut_mac_if.VbusValid : usb_20_mac_if.utmi_dut_mac_if.VbusValid),
    .utmi_clk(dut_utmi_clk),
    .utmi_rxdata(dut_utmi_rxdata),
    .utmi_rxvalid(usb_20_mac_if.utmi_dut_mac_if.RXValid),
    .utmi_rxactive(usb_20_mac_if.utmi_dut_mac_if.RXActive),
    .utmi_rxerror(usb_20_mac_if.utmi_dut_mac_if.RXError),
    .utmi_txdata(dut_utmi_txdata),
    .utmi_txvalid(dut_utmi_txvalid),
    .utmi_txready(usb_20_mac_if.utmi_dut_mac_if.TXReady),
    .utmi_reset(dut_utmi_reset),
    .utmi_suspendm(dut_utmi_suspendm),
    .utmi_xcvrselect(dut_utmi_xcvrselect),
    .utmi_termselect(dut_utmi_termselect),
    .utmi_opmode(dut_utmi_opmode),
    .utmi_linestate(usb_20_mac_if.utmi_dut_mac_if.LineState),
    .utmi_vcontrol(),
    .utmi_vcontrolloadm(),
    .utmi_vstatus(8'h00),
    // The ULPI path is always connected; the DUT selects it with PHY_MODE.
    .ulpi_clk(dut_ulpi_clk),
    .ulpi_rxdata(dut_ulpi_rxdata),
    .ulpi_txdata(ulpi_link_data),
    .ulpi_txenable(ulpi_link_oe),
    .ulpi_dir(usb_20_ulpi_if.ulpi_dut_mac_if.dir),
    .ulpi_stp(usb_20_ulpi_if.ulpi_dut_mac_if.stp),
    .ulpi_nxt(usb_20_ulpi_if.ulpi_dut_mac_if.nxt),
    .ulpi_ddr_sel(ulpi_ddr),
    .usb_needclk(),
    // System wake/test policy is not modeled by this standalone harness.
    .sys_donotwakeup_n(1'b1),
    .sys_dev_wakeup_n(1'b1),
    .sys_utmi_clkin_lock(phy_clock_locked),
    .USB_EnableHub(1'b0),
    .USB_self_powered(usb_self_powered),
    .scan_mode(1'b0),
    .scan_pie_clk_sel(1'b0)
  );

  // --------------------------------------------------------------------------
  // Clock generation and static USB connectivity
  // --------------------------------------------------------------------------
  // Select AXI frequency once; the modeled PHY owns the DUT's gated UTMI CLK.
  initial begin : generate_bus_clock
    int unsigned frequency_mhz;
    int unsigned min_mhz;
    int unsigned clock_select;
    string requested_mhz;
    string requested_min_mhz;
    bit forced;
    realtime half_period;
    realtime phase_offset;
    string selected_test;

    // 1ns to separate clock edges when phases align.
    phase_offset = 1ns;

    min_mhz = 60;
    if ($test$plusargs("usb_axi_clk_min_mhz")) begin
      void'($value$plusargs("usb_axi_clk_min_mhz=%s", requested_min_mhz));
      case (requested_min_mhz)
        "60": min_mhz = 60;
        "400": min_mhz = 400;
        "800": min_mhz = 800;
        default: `uvm_fatal("USB_TOP", "+usb_axi_clk_min_mhz must be exactly 60, 400, or 800")
      endcase
    end

    forced = $test$plusargs("usb_axi_clk_mhz");
    if (forced) begin
      void'($value$plusargs("usb_axi_clk_mhz=%s", requested_mhz));
      case (requested_mhz)
        "60": clock_select = 0;
        "400": clock_select = 1;
        "800": clock_select = 2;
        default: `uvm_fatal("USB_TOP", "+usb_axi_clk_mhz must be exactly 60, 400, or 800")
      endcase
    end else if (min_mhz == 800) begin
      clock_select = 2;
    end else if (min_mhz == 400) begin
      clock_select = $urandom_range(2, 1);
    end else begin
      clock_select = $urandom_range(2, 0);
    end

    case (clock_select)
      0: begin
        frequency_mhz = 60;
        half_period = USB_PHY_CLOCK_HALF_PERIOD;
      end
      1: begin
        frequency_mhz = 400;
        half_period = USB_AXI_FAST_CLOCK_PERIOD / 2.0;
      end
      2: begin
        frequency_mhz = 800;
        half_period = USB_AXI_FAST_CLOCK_PERIOD / 4.0;
      end
    endcase
    if (forced && frequency_mhz < min_mhz) begin
      `uvm_fatal("USB_TOP", $sformatf("+usb_axi_clk_mhz=%0d is below +usb_axi_clk_min_mhz=%0d",
                                    frequency_mhz, min_mhz))
    end
    if ($test$plusargs("usb_ocp_warm_reset_60mhz")) begin
      if (!$value$plusargs("UVM_TESTNAME=%s",selected_test) ||
          selected_test != "usb_ocp_warm_reset_test")
        `uvm_fatal("USB_TOP", "The warm-reset clock profile requires its owning test")
      if ((forced && frequency_mhz != 60) || min_mhz > 60)
        `uvm_fatal("USB_TOP", "The warm-reset 60 MHz profile conflicts with +usb_axi_clk_mhz/+usb_axi_clk_min_mhz")
      frequency_mhz = 60;
      half_period = USB_PHY_CLOCK_HALF_PERIOD;
    end
    `uvm_info("USB_TOP", $sformatf("AXI clock selected: nominal=%0dMHz period=%0.3fns phase_offset=%0.3fns forced=%0b min=%0dMHz",
                                 frequency_mhz, 2.0 * half_period / 1ns, phase_offset / 1ns, forced, min_mhz), UVM_LOW)
    #(phase_offset);
    forever #(half_period) bus_clk = ~bus_clk;
  end
  // Fixed 60MHz reference for the VIP testbench clock.
  always #(USB_PHY_CLOCK_HALF_PERIOD) phy_clk = ~phy_clk;

  // The compound wrapper exposes device-side UTMI controls. Host pull-downs,
  // 16-bit UTMI, serial mode, and optional low-power controls are unsupported.
  assign usb_20_mac_if.utmi_dut_mac_if.DataIn = dut_utmi_txdata;
  assign usb_20_mac_if.utmi_dut_mac_if.TXValid = dut_utmi_txvalid;
  assign usb_20_mac_if.utmi_dut_mac_if.Reset = dut_utmi_reset;
  assign usb_20_mac_if.utmi_dut_mac_if.SuspendM = dut_utmi_suspendm;
  // The wrapper exposes ordinary SuspendM but no USB LPM sleep controls. This
  // bench does not generate L1 or deep/shallow LPM states, so drive the
  // SVT-only extension pins to fixed known values.
  assign usb_20_mac_if.utmi_dut_mac_if.SleepM = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.L1SuspendM = 1'b0;
  // The DUT has a scalar XcvrSelect output; the SVT interface has two bits.
  assign usb_dut_vip_xcvrselect = {1'b0, dut_utmi_xcvrselect};
  assign usb_20_mac_if.utmi_dut_mac_if.XcvrSelect = usb_dut_vip_xcvrselect;
  assign usb_20_mac_if.utmi_dut_mac_if.TermSelect = dut_utmi_termselect;
  assign usb_20_mac_if.utmi_dut_mac_if.OpMode = dut_utmi_opmode;
  // The DUT is a fixed peripheral, not a downstream-facing host port. Keep
  // its host pull-down controls disabled; the SVT host owns host termination.
  assign usb_20_mac_if.utmi_dut_mac_if.DpPulldown = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.DmPulldown = 1'b0;
  // Model the device full-speed pull-up from the DUT's TermSelect control.
  assign usb_20_mac_if.utmi_dut_mac_if.FsPullup = (dut_utmi_termselect == 1'b1) ? 1'b1 : 1'bz;
  // A high-speed-capable device initially attaches with the FS pull-up before
  // speed negotiation; this DUT never advertises a low-speed attachment.
  assign usb_20_mac_if.utmi_dut_mac_if.LsPullup = 1'b0;
  // The compound wrapper implements the 8-bit UTMI data path only. There is no
  // upper transmit byte to validate, and DataBus16_8 selects 8-bit operation.
  assign usb_20_mac_if.utmi_dut_mac_if.TXValidH = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.DataBus16_8 = 1'b0;
  // DataIn/TXValid above carry normal parallel UTMI traffic. Disable the
  // alternate FS/LS serial path, deassert its active-low output enable, and
  // hold its unused raw data and SE0 controls low.
  assign usb_20_mac_if.utmi_dut_mac_if.Tx_Enable_N = 1'b1;
  assign usb_20_mac_if.utmi_dut_mac_if.Tx_DAT = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.Tx_SE0 = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.FsLsSerialMode = 1'b0;
  // Role selection is fixed to device mode, so the PHY must not sample an OTG
  // ID pin or switch between A-device and B-device behavior.
  assign usb_20_mac_if.utmi_dut_mac_if.IdPullup = 1'b0;
  // The standalone harness models an already powered cable/session and does
  // not exercise OTG VBUS negotiation. Keep the SVT PHY's VBUS drive request
  // asserted for that session and disable charge/discharge pulses.
  assign usb_20_mac_if.utmi_dut_mac_if.DrvVbus = 1'b1;
  assign usb_20_mac_if.utmi_dut_mac_if.ChrgVbus = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.DischrgVbus = 1'b0;
  // These enables apply only to the VIP's raw transmit OpMode. The DUT uses
  // normal encoded UTMI traffic, and the high-byte control is also absent on
  // the selected 8-bit interface.
  assign usb_20_mac_if.utmi_dut_mac_if.TxBitstuffEnable = 1'b0;
  assign usb_20_mac_if.utmi_dut_mac_if.TxBitstuffEnableH = 1'b0;
  assign usb_20_mac_if.testbench_clock = phy_clk;

  // ULPI path: the SVT ULPI transceiver drives this interface's UTMI MAC-side
  // controls, so only the static pins above are repeated here. The device
  // FS pull-up follows the transceiver's TermSelect.
  assign usb_20_ulpi_if.utmi_dut_mac_if.SleepM = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.L1SuspendM = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.DpPulldown = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.DmPulldown = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.FsPullup = (usb_20_ulpi_if.utmi_dut_mac_if.TermSelect == 1'b1) ? 1'b1 : 1'bz;
  assign usb_20_ulpi_if.utmi_dut_mac_if.LsPullup = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.TXValidH = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.DataBus16_8 = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.Tx_Enable_N = 1'b1;
  assign usb_20_ulpi_if.utmi_dut_mac_if.Tx_DAT = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.Tx_SE0 = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.FsLsSerialMode = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.IdPullup = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.DrvVbus = 1'b1;
  assign usb_20_ulpi_if.utmi_dut_mac_if.ChrgVbus = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.DischrgVbus = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.TxBitstuffEnable = 1'b0;
  assign usb_20_ulpi_if.utmi_dut_mac_if.TxBitstuffEnableH = 1'b0;
  assign usb_20_ulpi_if.testbench_clock = phy_clk;
  `include "usb_ulpi_phy_connection.svh"

  // --------------------------------------------------------------------------
  // Testbench control and UVM startup
  // --------------------------------------------------------------------------
  caliptra_ss_usb_ocp_collision_bind ocp_collision_bind();
  usb_ocp_cov_bind ocp_exercise_bind();

  initial begin
    usb_20_mac_if.utmi_dut_mac_if.generate_clk = 1'b1;
    usb_20_mac_if.utmi_dut_mac_if.enable_hs_fs_clk = 1'b1;
    // Both SVT UTMI PHYs own a suspend-gated CLK; on the ULPI path it is the
    // ULPI transceiver's PHYCLOCK.
    usb_20_ulpi_if.utmi_dut_mac_if.generate_clk = 1'b1;
    usb_20_ulpi_if.utmi_dut_mac_if.enable_hs_fs_clk = 1'b1;
    `uvm_info("USB_TOP", "SVT PHY owns suspend-gated UTMI CLK; DUT wakeup is required", UVM_LOW)
  end

  // The PHY selection is fixed for the whole test once the test locks it.
  // Declaration initialization (x to 0) is itself a negedge, so track the lock.
  bit phy_sel_was_locked = 1'b0;
  logic phy_sel_locked_ulpi;
  always @(phy_sel.locked) begin
    if (phy_sel.locked === 1'b1) begin
      phy_sel_was_locked = 1'b1;
      phy_sel_locked_ulpi = phy_sel.ulpi;
    end else if (phy_sel_was_locked) begin
      `uvm_fatal("USB_PHY_IF", "PHY selection lock was released")
    end
  end
  always @(phy_sel.ulpi) begin
    if (phy_sel_was_locked && phy_sel.ulpi !== phy_sel_locked_ulpi) begin
      `uvm_fatal("USB_PHY_IF", "PHY selection changed after it was locked")
    end
  end
  // The unselected PHY models an SoC without that PHY clock.
  always @(posedge dut.utmi_clk) begin
    if (!usb_utmi_selected) begin
      `uvm_error("USB_PHY_IF", "DUT utmi_clk toggled while UTMI is not selected")
    end
  end
  always @(posedge dut.ulpi_clk) begin
    if (!usb_ulpi_selected) begin
      `uvm_error("USB_PHY_IF", "DUT ulpi_clk toggled while ULPI is not selected")
    end
  end

  // Preserve the time-zero reset/bootstrap owner.
  initial begin
    $assertoff(0, dut);
    wait (bus_reset_n === 1'b0);
    repeat (2) @(posedge bus_clk);
    @(negedge bus_clk);
    $asserton(0, dut);
  end

  initial begin
    // Schedule a real time-zero reset edge after all initial event controls are armed.
    bus_reset_ctrl.reset_n <= 1'b0;
    `uvm_info("USB_TOP", "Time-zero reset assertion scheduled; starting bus and UTMI PHY clocks", UVM_LOW)
    // Establish PHY lock before releasing the AXI reset.
    repeat (8) @(negedge bus_clk);
    if (phy_sel.locked !== 1'b1) begin
      `uvm_fatal("USB_PHY_IF", "usb_base_test must lock the PHY selection before PHY clock lock")
    end
    phy_clock_locked = 1'b1;
    repeat (8) @(negedge bus_clk);
    // Hold reset across PHY clock edges so the synchronous PIE reset
    // synchronizer and PIE-domain flops initialize cleanly at any bus_clk ratio.
    if (usb_ulpi_selected) begin
      repeat (8) @(negedge dut_ulpi_clk);
    end else begin
      repeat (8) @(negedge dut_utmi_clk);
    end
    @(negedge bus_clk);
    bus_reset_ctrl.reset_n = 1'b1;
    `uvm_info("USB_TOP", "PHY clock lock established and reset released", UVM_LOW)
  end

  initial begin
    `uvm_info("USB_TOP", "Waiting for time-zero reset initialization before UVM bootstrap", UVM_LOW)
    @(reset_asserted_cb);
    if ($realtime != 0.0 || !(bus_reset_n === 1'b0)) begin
      `uvm_fatal("USB_CONFIG", "Reset initialization must settle at time zero before UVM bootstrap")
    end
    `uvm_info("USB_TOP", "Time-zero reset initialization settled; starting UVM without advancing time", UVM_LOW)
    // The native Avery interfaces are macro-sized and must agree with the
    // parameterized AXI interfaces connected to the DUT.
    if (AAXI_DATA_WIDTH != USB_AXI_DATA_WIDTH ||
        AAXI_ADDR_WIDTH != USB_AXI_ADDR_WIDTH ||
        AAXI_INTC_ID_WIDTH != USB_TB_AXI_ID_WIDTH ||
        AAXI_AWUSER_WIDTH != USB_TB_AXI_USER_WIDTH ||
        AAXI_ARUSER_WIDTH != USB_TB_AXI_USER_WIDTH ||
        AAXI_WUSER_WIDTH != USB_TB_AXI_USER_WIDTH ||
        AAXI_BUSER_WIDTH != USB_TB_AXI_USER_WIDTH ||
        AAXI_RUSER_WIDTH != USB_TB_AXI_USER_WIDTH) begin
      `uvm_fatal("USB_CONFIG", "Avery widths do not match the USB testbench configuration")
    end
`ifndef AVERY_ASSERT_ON
    `uvm_fatal("USB_CONFIG", "AVERY_ASSERT_ON is required for continuous AXI protocol checking")
`endif
    // Publish the four independent AXI managers, USB PHY, and filter policy
    // interfaces to any env instance named "env", so the environment can be reused
    // under a different parent.
    uvm_config_db#(virtual aaxi_intf)::set(null, "*.env", "combo_vif", combo_manager_vif);
    uvm_config_db#(virtual aaxi_intf)::set(null, "*.env", "dev0_memory_vif", dev0_memory_manager_vif);
    uvm_config_db#(virtual aaxi_intf)::set(null, "*.env", "dev1_csr_vif", dev1_csr_manager_vif);
    uvm_config_db#(virtual aaxi_intf)::set(null, "*.env", "dev1_memory_vif", dev1_memory_manager_vif);
    uvm_config_db#(virtual svt_usb_if)::set(null, "*.env", "usb_20_mac_if", usb_20_mac_if);
    uvm_config_db#(virtual svt_usb_if)::set(null, "*.env", "usb_20_ulpi_if", usb_20_ulpi_if);
    uvm_config_db#(virtual usb_phy_sel_if)::set(null, "uvm_test_top", "phy_sel_vif", phy_sel);
    uvm_config_db#(virtual usb_ocp_recovery_if)::set(null, "*.env", "ocp_recovery_vif", ocp_recovery_if);
    uvm_config_db#(virtual usb_hub_image_control_if)::set(null, "*.env.hub_image_access", "control_vif", hub_image_control);
    uvm_config_db#(virtual usb_bus_reset_if)::set(null, "*.env", "bus_reset_vif", bus_reset_ctrl);
    uvm_config_db#(virtual usb_ocp_fsm_observation_if)::set(null, "*", "ocp_fsm_vif", ocp_fsm_observation);
    uvm_config_db#(virtual usb_packet_memory_monitor_if)::set(null, "*", "dev1_memory_monitor_vif", dev1_memory_monitor);
    uvm_config_db#(usb_combo_filter_vif_t)::set(null, "*.env", "combo_filter_vif", combo_filter_if);
    uvm_config_db#(usb_dev1_filter_vif_t)::set(null, "*.env", "dev1_filter_vif", dev1_filter_if);
    run_test();
  end
endmodule
