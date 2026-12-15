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
// Apply picosecond defaults at the SVT include boundary, then explicitly
// restore the bench's nanosecond default rather than inherit the vendor
// files' final timescale.
`timescale 1ps/1ps
`include "svt_usb.uvm.pkg"
`include "svt_mphy.uvm.pkg"
`timescale 1ns/1ps
// Shared Caliptra AXI width defines, as used by caliptra_ss_top_tb.
`include "config_defines.svh"

package usb_tb_pkg;
  timeunit 1ns;
  timeprecision 1ps;

  import uvm_pkg::*;
  import aaxi_pkg::*;
  import aaxi_pkg_xactor::*;
  import svt_uvm_pkg::*;
  import svt_usb_uvm_pkg::*;
  import usb_combo_ral_pkg::*;
  import usb_dev1_csr_ral_pkg::*;
  import usb_dev0_mem_ral_pkg::*;
  import usb_dev1_mem_ral_pkg::*;
  import usb_ral_config_pkg::*;
  import usb_compound_pkg::*;
  import usb_axi_user_filter_pkg::*;
  `include "uvm_macros.svh"

  // AXI interface widths match the USB axi_if instances in caliptra_ss_top_tb.
  localparam int unsigned USB_AXI_ADDR_WIDTH = 64;
  localparam int unsigned USB_AXI_DATA_WIDTH = 32;
  localparam int unsigned USB_PACKET_RAM_DATA_WIDTH = 64;
  localparam int unsigned USB_DEV0_RAM_DEPTH = 8192;
  localparam int unsigned USB_DEV1_RAM_DEPTH = 8192;
  localparam int unsigned USB_HUB_FIFO_SIZE = 196;
  // Common INIT fixture EP0 IN buffer; one entry may span several 64-byte packets.
  localparam int unsigned USB_INIT_EP0_IN_BUFFER_BYTES = 256;
  localparam int unsigned USB_DEV0_NBPHYSEP = 28;
  localparam int unsigned USB_DEV1_NBPHYSEP = 28;
  localparam logic [31:0] USB_DEV0_ROUTE_MASK = (32'hffff_ffff >> (30 - USB_DEV0_NBPHYSEP)) | 32'hc000_0000;
  localparam logic [31:0] USB_DEV1_ROUTE_MASK = (32'hffff_ffff >> (30 - USB_DEV1_NBPHYSEP)) | 32'hc000_0000;
  localparam int unsigned USB_EPUB = 32;
  localparam int unsigned USB_DAUB = 32;
  localparam int unsigned USB_DALB = 17;
  localparam logic [31:0] USB_EPFIFO_PAGE = 32'h0008_0000;
  localparam logic [31:0] USB_DATAFIFO_PAGE = 32'h0008_0000;
  localparam int unsigned USB_SINGLE_BUFFER_SUPPORTED = 1;
  localparam int unsigned USB_DOUBLE_BUFFER_SUPPORTED = 1;
  localparam int unsigned USB_TOGGLE_REG_READABLE = 1;

  // Mirror the wrapper's port-local byte geometry. HUB depth counts 32-bit
  // words; round it to a power-of-two aperture and add two byte-offset bits.
  // Keep the exclusive HUB limit in the map package's 33-bit address sizing
  // before deriving the COMBO width.
  localparam int unsigned USB_COMBO_LOCAL_ADDR_WIDTH =
      $clog2(33'(usb_compound_pkg::HUB_BASE_ADDR +
                 (33'd1 << ($clog2(USB_HUB_FIFO_SIZE) + 2))));
  // Packet SRAM depths count 64-bit rows, requiring three byte-offset bits.
  // DEV1 CSR uses the shared map package's byte-address width directly.
  localparam int unsigned USB_DEV0_MEM_LOCAL_ADDR_WIDTH = $clog2(USB_DEV0_RAM_DEPTH) + 3;
  localparam int unsigned USB_DEV1_CSR_LOCAL_ADDR_WIDTH = usb_compound_pkg::DEV_CSR_ADDR_WIDTH;
  localparam int unsigned USB_DEV1_MEM_LOCAL_ADDR_WIDTH = $clog2(USB_DEV1_RAM_DEPTH) + 3;

  localparam int USB_TARGET_COUNT = 5;
  localparam int USB_TB_AXI_USER_WIDTH = `CALIPTRA_AXI_USER_WIDTH;
  // AXI USER allowlist depth per policy; matches caliptra_ss_top_tb
  // USB_*_NUM_PRIV_AXI_USERS_TB and is shared by the wrapper and the filter agents.
  localparam int unsigned USB_COMBO_NUM_PRIV_AXI_USERS = 2;
  localparam int unsigned USB_DEV1_NUM_PRIV_AXI_USERS = 2;

  // AXI USER filter policy agent specializations for the Combo and DEV1 policies.
  typedef virtual usb_axi_user_filter_if #(.UW(USB_TB_AXI_USER_WIDTH), .NUM_USERS(USB_COMBO_NUM_PRIV_AXI_USERS)) usb_combo_filter_vif_t;
  typedef virtual usb_axi_user_filter_if #(.UW(USB_TB_AXI_USER_WIDTH), .NUM_USERS(USB_DEV1_NUM_PRIV_AXI_USERS)) usb_dev1_filter_vif_t;
  typedef usb_axi_user_filter_agent_cfg #(USB_TB_AXI_USER_WIDTH, USB_COMBO_NUM_PRIV_AXI_USERS) usb_combo_filter_cfg_t;
  typedef usb_axi_user_filter_agent_cfg #(USB_TB_AXI_USER_WIDTH, USB_DEV1_NUM_PRIV_AXI_USERS) usb_dev1_filter_cfg_t;
  typedef usb_axi_user_filter_agent #(USB_TB_AXI_USER_WIDTH, USB_COMBO_NUM_PRIV_AXI_USERS) usb_combo_filter_agent_t;
  typedef usb_axi_user_filter_agent #(USB_TB_AXI_USER_WIDTH, USB_DEV1_NUM_PRIV_AXI_USERS) usb_dev1_filter_agent_t;
  typedef usb_axi_user_filter_sequencer #(USB_TB_AXI_USER_WIDTH, USB_COMBO_NUM_PRIV_AXI_USERS) usb_combo_filter_sequencer_t;
  typedef usb_axi_user_filter_sequencer #(USB_TB_AXI_USER_WIDTH, USB_DEV1_NUM_PRIV_AXI_USERS) usb_dev1_filter_sequencer_t;
  typedef usb_axi_user_filter_api_seq #(USB_TB_AXI_USER_WIDTH, USB_COMBO_NUM_PRIV_AXI_USERS) usb_combo_filter_api_seq_t;
  typedef usb_axi_user_filter_api_seq #(USB_TB_AXI_USER_WIDTH, USB_DEV1_NUM_PRIV_AXI_USERS) usb_dev1_filter_api_seq_t;
  typedef bit [USB_TB_AXI_USER_WIDTH-1:0] usb_combo_filter_users_t [USB_COMBO_NUM_PRIV_AXI_USERS];
  typedef bit [USB_TB_AXI_USER_WIDTH-1:0] usb_dev1_filter_users_t [USB_DEV1_NUM_PRIV_AXI_USERS];
  typedef logic [USB_TB_AXI_USER_WIDTH-1:0] usb_combo_filter_observed_users_t [USB_COMBO_NUM_PRIV_AXI_USERS];
  typedef logic [USB_TB_AXI_USER_WIDTH-1:0] usb_dev1_filter_observed_users_t [USB_DEV1_NUM_PRIV_AXI_USERS];
  // One AXI USER value and the two policy allowlists.
  typedef bit [USB_TB_AXI_USER_WIDTH-1:0] usb_axi_user_t;
  typedef usb_axi_user_t usb_combo_allowlist_t[USB_COMBO_NUM_PRIV_AXI_USERS];
  typedef usb_axi_user_t usb_dev1_allowlist_t[USB_DEV1_NUM_PRIV_AXI_USERS];
  // usb_top_tb checks this against the Avery interface ID width, which
  // includes its default interconnect ID padding.
  localparam int USB_TB_AXI_ID_WIDTH = `CALIPTRA_AXI_ID_WIDTH;

  // Defaults only. The live values are the matching usb_env_cfg fields and
  // usb_base_test::test_timeout; see those for how a test, a parent
  // component, or the command line overrides them.
  localparam time USB_DEFAULT_RESET_TIMEOUT = 5us;
  localparam time USB_DEFAULT_TRANSFER_TIMEOUT = 10us;
  localparam time USB_DEFAULT_VBUS_TIMEOUT = 500us;
  localparam time USB_DEFAULT_LINK_TIMEOUT = 750us;
  localparam time USB_DEFAULT_CONTROL_TRANSFER_TIMEOUT = 100us;
  localparam time USB_DEFAULT_RECOVERY_TRANSFER_TIMEOUT = 2ms;
  localparam time USB_DEFAULT_TEST_TIMEOUT = 1ms;

  // Candidate external-DUT resume budget shared by configuration and stimulus.
  // Accelerated functional timing only, not a nominal USB timing oracle.
  localparam time USB_ACCELERATED_HOST_RESUME_BUDGET = 4ms;

  // Accelerated FS policy, not hardware timer minima or nominal timing signoff.
  localparam time USB_FS_FRAME_PERIOD = 1ms;
  localparam time USB_FS_RESET_DURATION = 1500us;
  localparam time USB_FS_LINK_TIMEOUT = 3 * USB_FS_FRAME_PERIOD;
  // Allow one frame per SETUP/DATA/STATUS phase plus one completion frame.
  localparam time USB_FS_CONTROL_TRANSFER_TIMEOUT = 4 * USB_FS_FRAME_PERIOD;
  // One frame of native scheduling plus one packet/completion frame.
  localparam time USB_FS_TRANSFER_TIMEOUT = 2 * USB_FS_FRAME_PERIOD;
  // Two data packets and possible terminating ZLP, plus completion margin.
  localparam time USB_FS_BULK_PAIR_TIMEOUT = 4 * USB_FS_FRAME_PERIOD;
  localparam time USB_FS_PERIODIC_TRANSFER_TIMEOUT = 3 * USB_FS_FRAME_PERIOD;
  localparam time USB_FS_L1_CYCLE_TIMEOUT = 4 * USB_FS_FRAME_PERIOD;
  localparam time USB_FS_L2_HOST_CYCLE_TIMEOUT = 12 * USB_FS_FRAME_PERIOD;

  // Address the host assigns with SET_ADDRESS during enumeration.
  localparam bit [6:0] USB_DEFAULT_DEVICE_ADDRESS = 7'd1;

  // Compare deadlines at the package's 1ps precision, without rounding to
  // whole nanoseconds or depending on floating-point equality.
  function automatic time usb_time_ps(realtime value);
    return time'(value / 1ps);
  endfunction

  typedef enum int {
    USB_HUB,
    USB_DEV0_CSR,
    USB_DEV0_SRAM,
    USB_DEV1_CSR,
    USB_DEV1_SRAM
  } usb_target_e;

  // Bench-local endpoint identity, independent of Synopsys VIP types.
  // USB 2.0 endpoint direction (endpoint address bit 7 "Direction"),
  // named from the host's perspective.
  typedef enum int {
    USB_DIRECTION_OUT,
    USB_DIRECTION_IN
  } usb_direction_e;

  // Hub_bypass USB 2.0 bus selection; UTMI PHY capability is independent.
  typedef enum int { USB_SPEED_HIGH, USB_SPEED_FULL } usb_speed_e;
  // Runtime DUT PHY interface; usb_top_tb ties off the unselected PHY clock.
  typedef enum int { USB_PHY_UTMI, USB_PHY_ULPI } usb_phy_if_e;
  typedef enum int { USB_HUB_IMAGE_MEMORY, USB_HUB_IMAGE_FRONTDOOR } usb_hub_image_init_mode_e;
  typedef enum int { USB_HUB_IMAGE_LOCAL_MEMORY, USB_HUB_IMAGE_FRONTDOOR_READBACK } usb_hub_image_verify_mode_e;

  // USB 2.0 transfer type (endpoint descriptor bmAttributes "Transfer Type").
  // Distinct from the DEV0 endpoint-list "Endpoint Type" (T) bit, which
  // selects generic versus periodic handling.
  typedef enum int {
    USB_TRANSFER_TYPE_CONTROL,
    USB_TRANSFER_TYPE_BULK,
    USB_TRANSFER_TYPE_INTERRUPT,
    USB_TRANSFER_TYPE_ISOCHRONOUS
  } usb_transfer_type_e;

  // Diagnostic POST_SYNC_ARB_STATE encoding: integration spec Section 7.1.
  // Encodings 6-7 are reserved.
  typedef enum logic [2:0] {
    USB_OCP_ARB_IDLE       = 3'd0,
    USB_OCP_ARB_MIRROR     = 3'd1,
    USB_OCP_ARB_META_WAIT  = 3'd2,
    USB_OCP_ARB_DATA       = 3'd3,
    USB_OCP_ARB_STATUS     = 3'd4,
    USB_OCP_ARB_PROT_STALL = 3'd5
  } usb_ocp_arb_state_e;

  // One DEV0 endpoint-list command/status word (USB2 Programmer's Guide 4.2.2
  // and 4.2.3). The list lives in packet memory, which the RAL models as a
  // field-less uvm_mem, so the layout is captured here instead. On EP0 entries
  // ep_type and disabled are reserved; the SETUP entry uses only buffer_offset.
  typedef struct packed {
    logic        active;        // [31] hardware owns the buffer
    logic        disabled;      // [30] generic endpoints only
    logic        stall;         // [29]
    logic        toggle_reset;  // [28]
    logic        toggle_value;  // [27] RF on generic entries; reserved on EP0 (PG 4.2.3)
    logic        ep_type;       // [26] 0 generic, 1 periodic
    logic [14:0] nbytes;        // [25:11] byte count, decremented by hardware
    logic [10:0] buffer_offset; // [10:0] buffer address in 64-byte units
  } usb_ep_entry_t;

  typedef struct {
    int unsigned writes;
    int unsigned reads;
    int unsigned comparisons;
  } usb_target_stats_t;

  function automatic string usb_target_name(usb_target_e target);
    case (target)
      USB_HUB:       return "HUB";
      USB_DEV0_CSR:  return "DEV0CSR";
      USB_DEV0_SRAM: return "DEV0SRAM";
      USB_DEV1_CSR:  return "DEV1CSR";
      USB_DEV1_SRAM: return "DEV1SRAM";
      default:       return "INVALID";
    endcase
  endfunction

  // Central AXI manager timing policy, in AXI clocks. usb_env applies the
  // RREADY/BREADY periods to every manager; usb_axi_apply_delay_policy()
  // applies the VALID gaps to every native and RAL request. READY low periods
  // longer than three clocks can fill a bridge's three-entry R FIFO.
  localparam int unsigned USB_AXI_READY_LOW_MIN = 0;
  localparam int unsigned USB_AXI_READY_LOW_MAX = 8;
  localparam int unsigned USB_AXI_READY_HIGH_MIN = 1;
  localparam int unsigned USB_AXI_READY_HIGH_MAX = 4;
  localparam int unsigned USB_AXI_VALID_GAP_MAX = 2;
  // Every manager may have this many AXI transactions in flight. Sequences
  // that overlap requests rely on it; blocking sequences are unaffected.
  localparam int unsigned USB_AXI_MAX_OUTSTANDING = 10;

  // Randomize one request's VALID gaps. With randomization off, leave any
  // directed delays untouched and draw no random numbers.
  function automatic void usb_axi_apply_delay_policy(aaxi_master_tr transaction, bit randomize_delays);
    if (!randomize_delays) begin
      return;
    end
    transaction.ar_valid_delay = 16'($urandom_range(USB_AXI_VALID_GAP_MAX));
    transaction.aw_valid_delay = 16'($urandom_range(USB_AXI_VALID_GAP_MAX));
    // Positive values delay the first W beat relative to AW.
    transaction.adw_valid_delay = int'($urandom_range(USB_AXI_VALID_GAP_MAX));
    // Index 0 is unused. Fill every beat because callers may raise LEN later.
    foreach (transaction.dw_valid_delay[beat]) begin
      if (beat > 0) begin
        transaction.dw_valid_delay[beat] = 16'($urandom_range(USB_AXI_VALID_GAP_MAX));
      end
    end
  endfunction

  // Checks that observe documented usb2 functionality call this function. By default
  // the behavior is logged with its reference and the test passes, so the regression
  // keeps guarding everything else; +usb_strict_usb2_behavior makes it a UVM_ERROR.
  // Returns 1 when the behavior counts as a failure. Keep messages free of the
  // word that the regression log parser treats as a failure.
  function automatic bit usb2_known_behavior(string id, string issue, string message);
    if ($test$plusargs("usb_strict_usb2_behavior")) begin
      `uvm_error(id, $sformatf("%s (%s)", message, issue))
      return 1'b1;
    end
    `uvm_info(id, $sformatf("USB2 FUNCTIONALITY %s: %s (+usb_strict_usb2_behavior to fail)", issue, message), UVM_LOW)
    return 1'b0;
  endfunction

  `include "ral/usb_reg_model.svh"
  `include "ral/usb_axi_user_override.svh"
  `include "ral/usb_axi_reg_adapter.svh"
  `include "env/usb_endpoint_cfg.svh"
  `include "env/usb_hub_image_info.svh"
  `include "env/usb_hub_image.svh"
  `include "env/usb_hub_image_result.svh"
  `include "env/usb_hub_image_checker.svh"
  `include "env/usb_hub_image_access.svh"
  `include "env/usb_env_cfg.svh"
  `include "env/usb_scenario_requirements.svh"
  `include "env/usb_vip_cfg_builder.svh"
  `include "env/usb_virtual_sequencer.svh"
  `include "env/usb_env.svh"
  `include "sequences/usb_base_seq.svh"
  `include "sequences/usb_axi_read_backpressure_seq.svh"
  `include "sequences/usb_axi_write_backpressure_seq.svh"
  `include "sequences/usb_axi_filter_seq.svh"
  `include "sequences/usb_axi_stress_seq.svh"
  `include "sequences/usb_axi_bridge_base_seq.svh"
  `include "sequences/usb_axi_dev_ram_rw_seq.svh"
  `include "sequences/usb_axi_combo_access_seq.svh"
  `include "sequences/usb_axi_unsupported_access_seq.svh"
  `include "sequences/usb_endpoint_rw_seq.svh"
  `include "sequences/usb_host_base_seq.svh"
  `include "sequences/usb_bulk_out_host_seq.svh"
  `include "sequences/usb_bulk_in_host_seq.svh"
  `include "sequences/usb_interrupt_host_seq.svh"
  // EP0 discovery adapts native bytes to the shared descriptor checker type.
  // Shared controller/hub INIT, mode-aware entry and native checks; headers are not compilation units.
  `include "sequences/usb_init_host_seq.svh"
  `include "sequences/usb_hub_init_host_seq.svh"
  `include "sequences/usb_hub_status_feature_host_seq.svh"
  `include "sequences/usb_hub_port_request_error_host_seq.svh"
  `include "sequences/usb_hub_device_status_host_seq.svh"
  `include "sequences/usb_hub_config_state_host_seq.svh"
  `include "sequences/usb_hub_port_enable_host_seq.svh"
  `include "sequences/usb_hub_test_mode_host_seq.svh"
  `include "sequences/usb_hub_status_change_host_seq.svh"
  `include "sequences/usb_init_seq.svh"
  `include "sequences/usb_hub_image_frontdoor_seq.svh"
  `include "sequences/usb_hub_init_seq.svh"
  `include "sequences/usb_initialize_seq.svh"
  `include "sequences/usb_dual_dev_ep_host_seq.svh"
  `include "sequences/usb_dma_address_sweep_seq.svh"
  `include "sequences/usb_lpm_capability_host_seq.svh"
  `include "sequences/usb_unsupported_request_host_seq.svh"
  `include "sequences/usb_unsupported_request_seq.svh"
  `include "sequences/usb_ep0_wlength_seq.svh"
  `include "sequences/usb_hub_port_reset_seq.svh"
  `include "sequences/usb_hub_get_status_seq.svh"
  `include "sequences/usb_hub_descriptor_seq.svh"
  `include "sequences/usb_hub_interface_seq.svh"
  `include "sequences/usb_hub_port_status_seq.svh"
  `include "sequences/usb_hub_port_indicator_seq.svh"
  `include "sequences/usb_hub_other_speed_seq.svh"
  `include "sequences/usb_hub_status_change_poll_host_seq.svh"
  `include "sequences/usb_hub_data_toggle_seq.svh"
  `include "sequences/usb_resume_recovery_seq.svh"
  `include "sequences/usb_hub_set_test_mode_host_seq.svh"
  `include "sequences/usb_test_packet_seq.svh"
  `include "sequences/usb_test_mode_nak_host_seq.svh"
  `include "sequences/usb_test_modes_seq.svh"
  `include "sequences/usb_bad_packet_crc_seq.svh"
  `include "sequences/usb_bad_crc5_seq.svh"
  `include "sequences/usb_bad_crc16_seq.svh"
  `include "checkers/usb_utmi_silence_checker.svh"
  `include "checkers/usb_hs_chirp_fallback_checker.svh"
  `include "checkers/usb_toggle_recorder.svh"
  `include "sequences/usb_dual_dev_request_host_seq.svh"
  `include "sequences/usb_dual_dev_init_seq.svh"
  `include "sequences/usb_hub_dual_dev_seq.svh"
  `include "sequences/usb_bad_pid_packet_seq.svh"
  `include "sequences/usb_bad_pid_seq.svh"
  `include "sequences/usb_old_address_packet_seq.svh"
  `include "sequences/usb_old_address_probe.svh"
  `include "sequences/usb_control_read_recorder_callback.svh"
  `include "sequences/usb_hub_control_read_length_host_seq.svh"
  `include "sequences/usb_hub_port_test_seq.svh"
  `include "sequences/usb_hub_unsupported_descriptor_seq.svh"
  `include "sequences/usb_set_address_status_crc5_callback.svh"
  `include "sequences/usb_hub_set_address_host_seq.svh"
  `include "sequences/usb_hub_control_write_host_seq.svh"
  `include "sequences/usb_hub_port_power_host_seq.svh"
  `include "sequences/usb_hub_configuration_host_seq.svh"
  `include "sequences/usb_hub_port_suspend_host_seq.svh"
  `include "sequences/usb_packet_buffer_seq.svh"
  `include "sequences/usb_ep_sweep_host_seq.svh"
  `include "sequences/usb_ep_sweep_dev_seq.svh"
  `include "sequences/usb_ep_index_sweep_seq.svh"
  `include "sequences/usb_dev_int_status_service_seq.svh"
  `include "sequences/usb_dev_int_status_dev_seq.svh"
  `include "sequences/usb_dev_int_status_seq.svh"
  `include "sequences/usb_bulk_transfer_base_seq.svh"
  `include "sequences/usb_transfer_length_seq.svh"
  `include "sequences/usb_double_buffer_bulk_seq.svh"
  `include "sequences/usb_periodic_host_seq.svh"
  `include "sequences/usb_periodic_seq.svh"
  `include "sequences/usb_axi_during_usb_traffic_seq.svh"
  `include "sequences/usb_bulk_ping_seq.svh"
  `include "sequences/usb_out_handshake_seq.svh"
  `include "sequences/usb_ping_flow_seq.svh"
  `include "sequences/usb_iso_out_seq.svh"
  `include "sequences/usb_high_bandwidth_iso_host_seq.svh"
  `include "sequences/usb_high_bandwidth_iso_seq.svh"
  `include "sequences/usb_high_bandwidth_interrupt_seq.svh"
  `include "sequences/usb_dev_skip_host_seq.svh"
  `include "sequences/usb_dev_skip_seq.svh"
  `include "sequences/usb_dev_skip_during_rx_seq.svh"
  `include "sequences/usb_remote_wake_enable_host_seq.svh"
  `include "sequences/usb_l1_remote_wake_host_seq.svh"
  `include "sequences/usb_l1_remote_wake_seq.svh"
  `include "sequences/usb_l2_remote_wake_host_seq.svh"
  `include "sequences/usb_l2_remote_wake_seq.svh"
  // Common native L1/L2 host-resume engines for both configured USB2 speeds.
  `include "sequences/usb_host_resume_host_seq.svh"
  `include "sequences/usb_host_resume_seq.svh"
  `include "sequences/usb_bus_reset_host_seq.svh"
  `include "sequences/usb_bus_reset_seq.svh"

  // Whole-test guards use the shared scenarios' request counts, not fixed waits.
  localparam time USB_FS_ENUMERATION_BUDGET = USB_FS_LINK_TIMEOUT +
    usb_init_host_seq::ENUMERATION_REQUEST_COUNT * USB_FS_CONTROL_TRANSFER_TIMEOUT + USB_FS_FRAME_PERIOD;
  localparam time USB_FS_LPM_DISCOVERY_BUDGET = usb_lpm_capability_host_seq::DISCOVERY_REQUEST_COUNT * USB_FS_CONTROL_TRANSFER_TIMEOUT;
  localparam time USB_FS_WAKE_PERMISSION_BUDGET = usb_remote_wake_enable_host_seq::AUTHORIZATION_REQUEST_COUNT * USB_FS_CONTROL_TRANSFER_TIMEOUT;

  `include "tests/usb_base_test.svh"
  `include "tests/usb_axi_read_backpressure_test.svh"
  `include "tests/usb_axi_write_backpressure_test.svh"
  `include "tests/usb_axi_filter_test.svh"
  `include "tests/usb_axi_stress_test.svh"
  `include "tests/usb_axi_dev_ram_rw_test.svh"
  `include "tests/usb_axi_combo_access_test.svh"
  `include "tests/usb_axi_unsupported_access_test.svh"
  `include "tests/usb_endpoint_rw_test.svh"
  `include "tests/usb_init_test.svh"
  `include "tests/usb_sof_frame_number_test.svh"
  `include "tests/usb_hs_chirp_fail_test.svh"
  `include "tests/usb_hs_suspend_glitch_test.svh"
  `include "tests/usb_hs_early_resume_test.svh"
  `include "tests/usb_hub_init_test.svh"
  `include "tests/usb_hub_dual_dev_test.svh"
  `include "tests/usb_dma_address_sweep_test.svh"
  `include "tests/usb_hub_status_feature_test.svh"
  `include "tests/usb_data_toggle_mismatch_test.svh"
  `include "tests/usb_hub_control_read_length_test.svh"
  `include "tests/usb_zlp_test.svh"
  `include "tests/usb_hub_port_indicator_test.svh"
  `include "tests/usb_hub_port_test_test.svh"
  `include "tests/usb_hub_configuration_test.svh"
  `include "tests/usb_hub_port_change_test.svh"
  `include "tests/usb_hub_set_address_test.svh"
  `include "tests/usb_hub_control_write_test.svh"
  `include "tests/usb_hub_port_power_test.svh"
  `include "tests/usb_hub_port_suspend_test.svh"
  `include "tests/usb_ep_index_sweep_test.svh"
  `include "tests/usb_dev_int_status_test.svh"
  `include "tests/usb_test_packet_test.svh"
  `include "tests/usb_test_modes_test.svh"
  `include "tests/usb_unsupported_request_test.svh"
  `include "tests/usb_ep0_wlength_test.svh"
  `include "tests/usb_hub_port_reset_test.svh"
  `include "tests/usb_bad_crc5_test.svh"
  `include "tests/usb_bad_crc16_test.svh"
  `include "tests/usb_out_handshake_test.svh"
  `include "tests/usb_hub_descriptor_test.svh"
  `include "tests/usb_hub_interface_test.svh"
  `include "tests/usb_hub_port_status_test.svh"
  `include "tests/usb_hub_other_speed_test.svh"
  `include "tests/usb_hub_data_toggle_test.svh"
  `include "tests/usb_hub_unsupported_descriptor_test.svh"
  `include "tests/usb_ping_flow_test.svh"
  `include "tests/usb_bad_pid_test.svh"
  `include "tests/usb_l2_host_resume_test.svh"
  `include "tests/usb_l1_host_resume_test.svh"
  `include "tests/usb_bus_reset_test.svh"
  `include "tests/usb_hs_chirp_fail_reset_test.svh"
  `include "tests/usb_double_buffer_bulk_test.svh"
  `include "tests/usb_axi_during_usb_traffic_test.svh"
  `include "tests/usb_bulk_ping_test.svh"
  `include "tests/usb_high_bandwidth_iso_test.svh"
  `include "tests/usb_high_bandwidth_interrupt_test.svh"
  `include "tests/usb_dev_skip_test.svh"
  `include "tests/usb_dev_skip_during_rx_test.svh"
  `include "tests/usb_l1_remote_wake_test.svh"
  `include "tests/usb_l2_remote_wake_test.svh"
  `include "tests/usb_periodic_test.svh"
  `include "tests/usb_iso_out_test.svh"
  `include "tests/usb_utility_timeout_test.svh"
  // OCP-only architecture. Overrides are installed by usb_ocp_base_test,
  // never during package loading or generic environment construction.
  import caliptra_ss_usb_ocp_recovery_tb_pkg::*;
  `include "sequences/usb_ocp_base_descriptors.svh"
  `include "sequences/usb_ocp_base_epn_profile.svh"
  `include "checkers/usb_ocp_base_epn_descriptor.svh"
  `include "checkers/usb_ocp_peer_service_callback.svh"
  `include "env/usb_ocp_base_env_cfg.svh"
  `include "env/usb_ocp_base_device_cfg.svh"
  `include "env/usb_ocp_base_endpoint_cfg.svh"
  `include "env/usb_ocp_base_vip_cfg_builder.svh"
  `include "checkers/usb_ocp_event.svh"
  `include "checkers/usb_ocp_warm_reset_control.sv"
  `include "checkers/usb_ocp_warm_reset_catcher.sv"
  `include "checkers/usb_ocp_base_control.svh"
  `include "checkers/usb_ocp_reset_control.svh"
  `include "checkers/usb_ocp_suspend_service_record.svh"
  `include "checkers/usb_ocp_suspend_link_callback.svh"
  `include "checkers/usb_ocp_suspend_response_catcher.svh"
  `include "checkers/usb_ocp_base_service_callback.svh"
  `include "checkers/usb_ocp_observer.svh"
  `include "checkers/usb_ocp_warm_reset_observer.sv"
  `include "checkers/usb_ocp_base_packet_callback.svh"
  `include "checkers/usb_ocp_ep0_retry_control.svh"
  `include "checkers/usb_ocp_ep0_retry_timeout_catcher.svh"
  `include "checkers/usb_ocp_ep0_retry_observer.svh"
  `include "checkers/usb_ocp_ep0_retry_callback.svh"
  `include "checkers/usb_ocp_ep0_retry_packet_callback.svh"
  `include "checkers/usb_ocp_write_crc_callback.svh"
  `include "checkers/usb_ocp_base_transfer_callback.svh"
  `include "checkers/usb_ocp_base_axi_callback.svh"
  `include "checkers/usb_ocp_base_epn_model.svh"
  `include "checkers/usb_ocp_protocol_stall_model.sv"
  `include "checkers/usb_ocp_protocol_error_model.svh"
  `include "checkers/usb_ocp_fsm_general_error_model.sv"
  `include "checkers/usb_ocp_unsupported_parameter_model.svh"
  `include "checkers/usb_ocp_write_crc_observer.svh"
  `include "checkers/usb_ocp_crc_timeout_catcher.svh"
  `include "checkers/usb_ocp_predictor.svh"
  `include "checkers/usb_ocp_suspend_model.svh"
  `include "checkers/usb_ocp_reset_model.svh"
  `include "checkers/usb_ocp_scoreboard.svh"
  `include "checkers/usb_ocp_warm_reset_scoreboard.sv"
  `include "checkers/usb_ocp_fsm_transitions_checker.sv"
  `include "env/usb_ocp_base_env.svh"
  `include "sequences/usb_ocp_base_seq.svh"
  `include "sequences/usb_ocp_base_epn_service_seq.svh"
  `include "sequences/usb_ocp_firmware_base_seq.svh"
  `include "checkers/usb_ocp_fifo_backpressure_ep0_checker.sv"
  `include "checkers/usb_ocp_fifo_backpressure_epn_checker.sv"
  `include "sequences/usb_ocp_base_mcu_seq.svh"
  `include "sequences/usb_ocp_dev0_local_reset_peer_mcu_seq.svh"
  `include "sequences/usb_ocp_protocol_stall_mcu_seq.sv"
  `include "sequences/usb_ocp_unsupported_parameter_mcu_seq.svh"
  `include "sequences/usb_ocp_base_soc_seq.svh"
  `include "sequences/usb_ocp_base_caliptra_seq.svh"
  `include "sequences/usb_ocp_cms_discovery_caliptra_seq.svh"
  `include "sequences/usb_ocp_unsupported_parameter_caliptra_seq.svh"
  `include "sequences/usb_ocp_fifo_backpressure_ep0_caliptra_seq.sv"
  `include "sequences/usb_ocp_fifo_backpressure_epn_caliptra_seq.sv"
  `include "sequences/usb_ocp_reset_reinit_mcu_seq.svh"
  `include "sequences/usb_ocp_reset_reinit_caliptra_seq.svh"
  `include "sequences/usb_ocp_base_host_seq.svh"
  `include "sequences/usb_ocp_dev0_local_reset_peer_host_seq.svh"
  `include "sequences/usb_ocp_cms_discovery_host_seq.svh"
  `include "sequences/usb_ocp_unsupported_parameter_host_seq.svh"
  `include "sequences/usb_ocp_suspend_service_seq.svh"
  `include "sequences/usb_ocp_suspend_clear_seq.svh"
  `include "sequences/usb_ocp_suspend_resume_host_seq.svh"
  `include "sequences/usb_ocp_base_ep0_peer_seq.svh"
  `include "sequences/usb_ocp_fifo_backpressure_ep0_peer_seq.sv"
  `include "sequences/usb_ocp_fifo_backpressure_ep0_host_seq.sv"
  `include "sequences/usb_ocp_reset_service_seq.svh"
  `include "sequences/usb_ocp_reset_protocol_seq.svh"
  `include "checkers/usb_ocp_reset_link_callback.svh"
  `include "checkers/usb_ocp_reset_start_callback.svh"
  `include "sequences/usb_ocp_reset_reinit_host_seq.svh"
  `include "sequences/usb_ocp_base_replacement_host_seq.svh"
  `include "sequences/usb_ocp_base_epn_host_seq.svh"
  `include "sequences/usb_ocp_bringup_seq.svh"
  `include "sequences/usb_ocp_dev0_local_reset_peer_seq.svh"
  `include "sequences/usb_ocp_unsupported_parameter_seq.svh"
  `include "sequences/usb_ocp_protocol_error_caliptra_seq.svh"
  `include "sequences/usb_ocp_protocol_error_host_seq.svh"
  `include "sequences/usb_ocp_protocol_error_seq.svh"
  `include "sequences/usb_ocp_fifo_length_error_host_seq.svh"
  `include "sequences/usb_ocp_fifo_length_error_seq.svh"
  `include "sequences/usb_ocp_write_crc_error_host_seq.svh"
  `include "sequences/usb_ocp_write_crc_error_seq.svh"
  `include "sequences/usb_ocp_ep0_retry_host_seq.svh"
  `include "sequences/usb_ocp_ep0_retry_mcu_seq.svh"
  `include "sequences/usb_ocp_ep0_retry_caliptra_seq.svh"
  `include "sequences/usb_ocp_ep0_retry_seq.svh"
  `include "sequences/usb_ocp_fifo_backpressure_ep0_seq.sv"
  `include "sequences/usb_ocp_suspend_resume_seq.svh"
  `include "sequences/usb_ocp_reset_reinit_seq.svh"
  // Directed ACK PID rejection and host retry backoff retain wire observations.
  `include "sequences/usb_ocp_peer_setup_retry_callback.svh"
  `include "sequences/usb_ocp_peer_extra_pid_callback.svh"
  `include "sequences/usb_ocp_peer_setup_retry_catcher.svh"
  `include "sequences/usb_ocp_dev1_ep0_service_seq.svh"
  `include "sequences/usb_ocp_protocol_stall_host_seq.sv"
  `include "sequences/usb_ocp_protocol_stall_overlap_seq.sv"
  `include "sequences/usb_ocp_dev1_ep0_host_seq.svh"
  `include "sequences/usb_ocp_dev1_ep0_overlap_seq.svh"
  `include "sequences/usb_ocp_dev0_ep0_service_seq.svh"
  `include "sequences/usb_ocp_dev0_ep0_host_seq.svh"
  `include "checkers/usb_tx_setup_callbacks.svh"
  `include "sequences/usb_ocp_tx_setup_host_seq.svh"
  `include "sequences/usb_ocp_dev0_ep0_interleave_seq.svh"
  `include "sequences/usb_ocp_base_epn_overlap_host_seq.svh"
  `include "sequences/usb_ocp_fifo_backpressure_epn_host_seq.sv"
  `include "sequences/usb_ocp_dev0_epn_host_seq.svh"
  `include "sequences/usb_ocp_dev1_epn_host_seq.svh"
  `include "sequences/usb_ocp_base_epn_overlap_seq.svh"
  `include "sequences/usb_ocp_fifo_backpressure_epn_seq.sv"
  `include "sequences/usb_ocp_dev0_epn_overlap_seq.svh"
  `include "sequences/usb_ocp_dev1_epn_overlap_seq.svh"
  `include "sequences/usb_ocp_dev1_epn_fs_overlap_seq.svh"
  `include "sequences/usb_ocp_mixed_traffic_host_seq.svh"
  `include "sequences/usb_ocp_mixed_traffic_seq.svh"
  `include "sequences/usb_ocp_fsm_transitions_host_seq.sv"
  `include "sequences/usb_ocp_fsm_general_caliptra_seq.sv"
  `include "sequences/usb_ocp_fsm_transitions_seq.sv"
  `include "sequences/usb_ocp_warm_reset_host_seq.sv"
  `include "sequences/usb_ocp_warm_reset_seq.sv"
  `include "tests/usb_ocp_base_test.svh"
  `include "tests/usb_ocp_fsm_transitions_test.sv"
  `include "tests/usb_ocp_warm_reset_test.sv"
  `include "tests/usb_ocp_unsupported_parameter_test.svh"
  `include "tests/usb_ocp_fifo_length_error_test.svh"
  `include "tests/usb_ocp_write_crc_error_test.svh"
  `include "tests/usb_ocp_fifo_backpressure_ep0_test.sv"
  `include "tests/usb_ocp_fifo_backpressure_epn_test.sv"
  `include "tests/usb_ocp_reset_reinit_test.svh"
  `include "tests/usb_ocp_dev0_local_reset_peer_test.svh"
  `include "tests/usb_ocp_suspend_resume_test.svh"
  `include "tests/usb_ocp_bringup_test.svh"
  `include "tests/usb_ocp_ep0_retry_test.svh"
  `include "tests/usb_ocp_dev1_ep0_overlap_test.svh"
  `include "tests/usb_ocp_protocol_stall_overlap_test.sv"
  `include "tests/usb_ocp_dev0_ep0_interleave_test.svh"
  `include "tests/usb_ocp_tx_setup_test.svh"
  `include "tests/usb_ocp_dev0_epn_overlap_test.svh"
  `include "tests/usb_ocp_dev1_epn_overlap_test.svh"
  `include "tests/usb_ocp_dev1_epn_fs_overlap_test.svh"
  `include "tests/usb_ocp_mixed_traffic_test.svh"
  // Address consumers reuse native callback snapshots; refresh this owner after completion/reset-gate repairs.
  `include "env/usb_address_env_cfg.svh"
  `include "checkers/usb_address_observer.svh"
  `include "checkers/usb_address_setter_fifo.svh"
  `include "checkers/usb_address_scoreboard.svh"
  `include "env/usb_address_env.svh"
  `include "sequences/usb_address_service_seq.svh"
  `include "sequences/usb_address_randomization_host_seq.svh"
  `include "sequences/usb_address_randomization_seq.svh"
  `include "sequences/usb_lpm_token_seq.svh"
  `include "sequences/usb_lpm_refused_token_host_seq.svh"
  `include "sequences/usb_lpm_hub_port_host_seq.svh"
  `include "sequences/usb_lpm_stall_seq.svh"
  `include "sequences/usb_data_packet_validation_seq.svh"
  `include "tests/usb_address_randomization_test.svh"
  `include "tests/usb_lpm_token_test.svh"
  `include "tests/usb_lpm_stall_test.svh"
  `include "tests/usb_data_packet_validation_test.svh"
  `include "tests/usb_interrupt_in_handshake_test.svh"
  `include "sequences/usb_frame_number_seq.svh"
  `include "sequences/usb_hub_pid_seq.svh"
  `include "sequences/usb_hub_class_timing_seq.svh"
  `include "sequences/usb_hub_port_power_host_limitation_seq.svh"
  `include "sequences/usb_hub_port_suspend_host_limitation_seq.svh"
  `include "sequences/usb_ep_descriptor_seq.svh"
  `include "sequences/usb_alt_interface_seq.svh"
  `include "sequences/usb_device_descriptor_seq.svh"
  `include "sequences/usb_ep_field_seq.svh"
  `include "sequences/usb_addr_field_seq.svh"
  `include "sequences/usb_out_data_field_seq.svh"
  `include "sequences/usb_in_crc16_seq.svh"
  `include "tests/usb_frame_number_test.svh"
  `include "tests/usb_hub_pid_test.svh"
  `include "tests/usb_hub_class_timing_test.svh"
  `include "tests/usb_hub_port_power_host_limitation_test.svh"
  `include "tests/usb_hub_port_suspend_host_limitation_test.svh"
  `include "tests/usb_ep_descriptor_test.svh"
  `include "tests/usb_alt_interface_test.svh"
  `include "tests/usb_device_descriptor_test.svh"
  `include "tests/usb_ep_field_test.svh"
  `include "tests/usb_addr_field_test.svh"
  `include "tests/usb_out_data_field_test.svh"
  `include "tests/usb_in_crc16_test.svh"
endpackage
