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
// Included by usb_top_tb. SVT's remote PHY exchanges UTMI traffic with the SVT
// ULPI transceiver (svt_usb_phy_ulpi) on usb_20_ulpi_if. The wiring follows
// the SVT example tb_usb_svt_uvm_20_ulpi_phy: PHYCLOCK is the SVT UTMI PHY's
// CLK, which stops while the transceiver drives SuspendM low (ULPI 1.1 3.7.1.1:
// the output clock stops while the PHY is suspended), and the transceiver's
// ULPICLOCK clocks the link. All bus activity, including suspend, resume and
// reset, comes from SVT sequences. POR setup below corrects only the
// Function Control reset value. While UTMI is selected the
// transceiver is held in ULPIPOR and usb_top_tb ties the DUT ulpi_clk low.
`define USB_VIP_UTMI usb_20_ulpi_if.utmi_dut_mac_if
`define USB_VIP_ULPI usb_20_ulpi_if.ulpi_dut_mac_if
  wire [7:0] ulpi_phy_data, ulpi_phy_oe;
  wire ulpi_phy_por = !bus_reset_n || !usb_ulpi_selected;
  `define USB_CORE dut.u_hub_compound
  bit check_suspend_request = $test$plusargs("USB_CHECK_ULPI_SUSPEND_REQUEST");
  ap_suspend_request_mode: assert property (@(posedge `USB_CORE.usb_pie_1.pie_clk)
    disable iff (!usb_ulpi_selected || !check_suspend_request || !`USB_CORE.usb_pie_1.reset_n)
    `USB_CORE.usb_pie_1.set_ulpi_req_low_power_mode |-> `USB_CORE.usb_pie_1.phy_mode) else begin
    `uvm_error("ULPI_SUSPEND_MODE", "PIE requested ULPI low power outside ULPI mode")
  end

  // A new request has priority over a simultaneous clear.
  ap_suspend_command_cancel: assert property (@(posedge `USB_CORE.usb_pie_1.pie_clk)
    disable iff (!usb_ulpi_selected || !check_suspend_request || !`USB_CORE.usb_pie_1.reset_n)
    (`USB_CORE.usb_pie_1.clear_ulpi_req_low_power_mode && !`USB_CORE.usb_pie_1.set_ulpi_req_low_power_mode)
    |=> !`USB_CORE.usb_pie_1.ulpi_req_txcmd_fct_ctrl_susp_r) else begin
    `uvm_error("ULPI_SUSPEND_CANCEL", "A pending suspend command survived cancellation of the low-power request")
  end
  `undef USB_CORE

  // Match the SVT DDR link pad timing: launch low then high nibble;
  // sample the low nibble at the falling edge and leave the high nibble live
  // for the DUT's next rising edge and for asynchronous low-power status.
  // The SVT reference link switches its output nibble 1 ps after the edge.
  wire #1ps ddr_launch_clk = `USB_VIP_ULPI.clock;
  wire [3:0] ddr_tx_pins = ddr_launch_clk ? ulpi_link_data[3:0] : ulpi_link_data[7:4];
  logic [3:0] ddr_rx_low;
  always @(negedge `USB_VIP_ULPI.clock) begin
    ddr_rx_low <= `USB_VIP_ULPI.data[3:0];
  end
  assign ulpi_link_rxdata = ulpi_ddr ? {`USB_VIP_ULPI.data[3:0], ddr_rx_low} : `USB_VIP_ULPI.data;
  assign `USB_VIP_ULPI.data = ulpi_link_oe ? (ulpi_ddr ? {4'hz, ddr_tx_pins} : ulpi_link_data) : 8'hzz;
  for (genvar i = 0; i < 8; i++) begin : gen_phy_data
    assign `USB_VIP_ULPI.data[i] = ulpi_phy_oe[i] && (!ulpi_ddr || i < 4) ? ulpi_phy_data[i] : 1'bz;
  end

  svt_usb_phy_ulpi ulpi_phy (
    .usb_20_ulpi_if(usb_20_ulpi_if),
    .ULPIPOR(ulpi_phy_por),
    .DDRMODE(ulpi_ddr),
    .PHYCLOCK(`USB_VIP_UTMI.CLK),
    .ULPICLOCK(`USB_VIP_ULPI.clock),
    .ULPIDIR(`USB_VIP_ULPI.dir),
    .ULPINXT(`USB_VIP_ULPI.nxt),
    .ULPISTP(`USB_VIP_ULPI.stp),
    .ULPIDATAIN(`USB_VIP_ULPI.data),
    .ULPIDATAOUT(ulpi_phy_data),
    .ULPIDATAOE(ulpi_phy_oe),
    .DATAOUT(`USB_VIP_UTMI.DataOut[7:0]),
    .TXREADY(`USB_VIP_UTMI.TXReady),
    .RXACTIVE(`USB_VIP_UTMI.RXActive),
    .RXVALID(`USB_VIP_UTMI.RXValid),
    .RXERROR(`USB_VIP_UTMI.RXError),
    .LINESTATE(`USB_VIP_UTMI.LineState),
    .VBUSVALID(`USB_VIP_UTMI.VbusValid),
    .AVALID(`USB_VIP_UTMI.AValid === 1'b1),
    .SESSEND(`USB_VIP_UTMI.SessEnd === 1'b1),
    .HOSTDISCONNECT(1'b0),
    .IDDIG(1'b1),
    .FSVPLUS(`USB_VIP_UTMI.Rx_DP),
    .FSVMINUS(`USB_VIP_UTMI.Rx_DM),
    .FSLSRCV(`USB_VIP_UTMI.Rx_RCV),
    .DATAIN(`USB_VIP_UTMI.DataIn[7:0]),
    .TXVALID(`USB_VIP_UTMI.TXValid),
    .SUSPENDM(`USB_VIP_UTMI.SuspendM),
    .XCVRSEL(`USB_VIP_UTMI.XcvrSelect),
    .TERMSEL(`USB_VIP_UTMI.TermSelect),
    .OPMODE(`USB_VIP_UTMI.OpMode),
    .UTMIRESET(`USB_VIP_UTMI.Reset),
    .EXTVBUSIND(1'b0), .ALTINT(1'b0), .EXTREGRDDATA('0),
    .VENDID(16'h0000), .PRODID(16'h0000),
    .TESTENB(1'b0), .SCANENB(1'b0), .SCANCLK(1'b0), .SCANNSI(1'b0), .SCANPSI(1'b0),
`ifndef DWC_NODFTSETINT
    .SCANSETINTRREG(1'b0),
`endif
    .ULPIPUPDN(), .SLEEPM(), .TERMSELREG(), .OPMODEREG(), .TXBITSTUFFEN(), .IDPULLUP(),
    .DPPULLDOWN(), .DMPULLDOWN(), .DRVVBUS(), .CHRGVBUS(), .DISCHRGVBUS(), .DRVVBUSEXT(),
    .EXTVBUSINDSEL(), .AUTORESUMEENB(), .BYPASSDPDATA(), .BYPASSDMDATA(), .BYPASSDPENB(),
    .BYPASSDMENB(), .BYPASSSEL(), .FSXCVROWNER(), .TXENABLEN(), .FSDATAEXT(), .FSSE0EXT(),
    .EXTREGWRENB(), .EXTREGADDR(), .SCANNSO(), .SCANPSO()
  );

  // The model starts TermSelect at 1; ULPI 1.1 Table 22 requires 0.
  // Let POR assignments settle, then leave later writes under link control.
  always @(negedge ulpi_phy_por) begin
    #1step;
    ulpi_phy.function_ctrl_reg[2] = 1'b0;
  end
`undef USB_VIP_ULPI
`undef USB_VIP_UTMI
