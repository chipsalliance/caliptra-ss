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
// RECONCILE (bulk-land): this file is a UNION of the legacy NXP test package
// (100+ internal device/dev1/hub/status/loopback tests) and upstream's OCP
// recovery test package. The legacy include ordering is preserved as the base;
// upstream-only additions (common_pkg / ocp_recovery_tb_pkg imports,
// nak_monitor_callback, hs_dev_sanity_suspend, and the full OCP recovery
// sequence/test block) are injected. Neither side's tests are dropped. Final

// de-duplication and init_sequence reconciliation are deferred to the cleanup
// phase.

package caliptra_ss_usb_test_pkg;

  // Force VCS recompile when USB UVM package contents change.
  localparam int USB_PKG_VERSION = 398;


  import uvm_pkg::*;
  `include "uvm_macros.svh"
  import svt_uvm_pkg::*;
  import svt_usb_uvm_pkg::*;
  import caliptra_ss_usb_common_pkg::*;
  import caliptra_ss_usb_ocp_recovery_tb_pkg::*;

  `include "caliptra_ss_usb_data_check_api.svh"
  `include "caliptra_ss_usb_data_check_api_impl.svh"

  `include "caliptra_ss_usb_shared_cfg.svh"
  `include "caliptra_ss_usb_env.svh"
  // Common host-side base sequence. Every device/dev1/hub, init and OCP
  // recovery sequence below extends this class, so it must be included first.
  `include "caliptra_ss_usb_base_sequence.svh"
  `include "caliptra_ss_usb_init_sequence.svh"

  `include "caliptra_ss_usb_nak_monitor_callback.svh"
  // Handshake (ACK/NAK/STALL) counter used by the HS unsupported-endpoint test
  // to prove the device stays silent. Must precede the sequence that uses it.
  `include "caliptra_ss_usb_handshake_counter_callback.svh"
  `include "caliptra_ss_usb_get_status_sequence.svh"
  `include "caliptra_ss_usb_hub_qualifier_sequence.svh"
  `include "caliptra_ss_usb_hub_config_descriptor_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_hub_config_descriptor_sequence.svh"
  `include "caliptra_ss_usb_get_hub_status_sequence.svh"
  `include "caliptra_ss_usb_get_hub_descriptor_sequence.svh"
  `include "caliptra_ss_usb_get_bos_descriptor_sequence.svh"
  `include "caliptra_ss_usb_get_interface_sequence.svh"
  `include "caliptra_ss_usb_hs_hub_test_mode_sequence.svh"
  `include "caliptra_ss_usb_fs_hub_test_mode_sequence.svh"
  `include "caliptra_ss_usb_hs_hub_endpoint_halt_sequence.svh"
  // Hub EP0 unsupported-feature / SETUP mask-and-length coverage scenario.
  `include "caliptra_ss_usb_hs_hub_ep0_unsupported_features_valid_port_sequence.svh"
  `include "caliptra_ss_usb_fs_hub_endpoint_halt_sequence.svh"
  `include "caliptra_ss_usb_hs_hub_int_ep_status_change_sequence.svh"
  `include "caliptra_ss_usb_hs_hub_class_req_stall_sequence.svh"
  // Extends the class_req_stall sequence: hub-itself Clear/SetHubFeature,
  // accepted no-op port features, out-of-range ports, invalid selectors,
  // wValue/wIndex toggle patterns, undefined class bRequest codes and a
  // firmware-patched SETUP-row opcode. Must follow its parent.
  `include "caliptra_ss_usb_hs_hub_class_req_invalid_sequence.svh"
  // GetPortStatus (and friends) on an UNSUPPORTED hub port. Standalone: it
  // extends the base sequence, NOT class_req_stall, and needs no firmware
  // SETUP-table patch. Also covers the two usb_app_hw_hub L1 branch holes
  // (ClearPortFeature(PORT_L1) on a port not in L1, and
  // SetAndTestPortFeature(PORT_L1) on an enabled port with LPM unsupported).
  `include "caliptra_ss_usb_hs_hub_unsupported_get_port_status_sequence.svh"

  `include "caliptra_ss_usb_get_device_descriptor_sequence.svh"

  `include "caliptra_ss_usb_base_test.svh"
  `include "caliptra_ss_usb_basic_utmi_test.svh"
  `include "caliptra_ss_usb_ocp_base_test.svh"

  // FS testcases (pre-existing)
  `include "caliptra_ss_usb_fs_clock_sequence.svh"
  `include "caliptra_ss_usb_fs_clock_test.svh"

  // Shared observation-window sequence for the standalone register / RAM access
  // tests below. Those tests drive no USB traffic; the sequence only holds the
  // main_phase objection open for a per-test run_window_us while the MCU
  // firmware does the checking. Must precede the tests that use it.
  `include "caliptra_ss_usb_mem_rw_sequence.svh"

  // Standalone dev0/dev1 register read/write access test (no link bring-up).
  `include "caliptra_ss_usb_dev_reg_rw_test.svh"

  // Standalone dev RAM (DMA/SRAM window) random read/write access test (no link
  // bring-up).
  `include "caliptra_ss_usb_dev_ram_rw_test.svh"

  // USBDC1 (device1) variant of the standalone RAM (DMA/SRAM window) random
  // read/write access test. Same firmware, built with -DUSB_DEV_SEL=1 to target
  // the USBDC1 aperture (0x2001_0100); no link bring-up.
  `include "caliptra_ss_usb_dev1_ram_rw_test.svh"

  // Standalone HUB descriptor-array (ep0_mem) RW / write-lock test (no link
  // bring-up). Verifies the 196-word hub descriptor array is writable when
  // unlocked (HUB_EN only) and frozen when locked (HUB_EN and HUB_CONNECT both
  // set).
  `include "caliptra_ss_usb_hub_ram_rw_test.svh"
  `include "caliptra_ss_usb_fs_host_traffic_sequence.svh"

  `include "caliptra_ss_usb_fs_host_traffic_test.svh"

  // HS testcases
  `include "caliptra_ss_usb_hs_conn_sequence.svh"
  `include "caliptra_ss_usb_hs_conn_test.svh"
  `include "caliptra_ss_usb_hs_dev_bulk_out_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_bulk_out_test.svh"
  // Error-injection family. Stimulus for usb_transfer_outcome_cg.cp_errortype
  // in src/usb/coverage/usb_dev_ep_cov.sv, whose bins were all at zero except
  // timeout (0x6) and sent_received_NAK (0x9) because nothing in the
  // regression ever drove an error. Include order matters: the packet sequence
  // is referenced by the base sequence, the base sequence declares the shared
  // helpers the concrete sequences call, and every test references its
  // sequence class by name.
  //
  // Injection happens at PACKET level: a svt_usb_packet_exception can only
  // attach to a svt_usb_packet, never to a svt_usb_transfer. See the header of
  // caliptra_ss_usb_err_inject_packet_sequence.svh.
  //
  //   _err_crc_sequence             -> data_crc (0x5), token_crc (0x4)
  //   _err_pid_sequence             -> pid_encoding (0x1), pid_unknown (0x2)
  //   _err_length_sequence          -> tr_eop (0x8), overrun (0xB)
  //   _err_sequence_sequence        -> wrong_data_toggle (0xF)
  //   _err_stall_sequence           -> sent_stall (0xA), firmware driven
  //   _err_pkt_unexpected_sequence  -> packet_unexpected (0x3), ISO only
  // The quiet-bus catcher is referenced by the base sequence, so it has to be
  // included ahead of it. It is only constructed when a test sets
  // expect_quiet_bus, so including it here changes nothing for the sequences
  // that do not opt in.
  `include "caliptra_ss_usb_err_inject_packet_sequence.svh"
  `include "caliptra_ss_usb_err_inject_quiet_bus_catcher.svh"
  `include "caliptra_ss_usb_err_inject_base_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_crc_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_pid_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_length_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_sequence_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_stall_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_pkt_unexpected_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_data_crc_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_token_crc_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_pid_check_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_pid_illegal_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_short_pkt_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_long_pkt_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_toggle_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_stall_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_pkt_unexpected_test.svh"
  // Extended error-injection coverage (closing additional usb_pie.m.vhdl
  // live sites of codes already partly covered by the nine suites above).
  // See docs/CaliptraSSUSBErrorInjection.md "Additional PIE error-path
  // tests" section.
  `include "caliptra_ss_usb_hs_dev_err_pid_check_data_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_pid_check_data_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_missing_data_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_missing_data_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_ping_stall_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_ping_stall_test.svh"
  `include "caliptra_ss_usb_hs_dev_err_iso_stalled_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_iso_stalled_test.svh"
  // Closes pid_unknown (0x2) at line 2632 (PID_MDATA unexpected on a
  // single-buffer, non high-bandwidth ISO endpoint).
  `include "caliptra_ss_usb_hs_dev_err_iso_pid_seq_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_iso_pid_seq_test.svh"

  // Forked sibling of the above, high-bandwidth ISO OUT endpoint. Closes
  // pid_unknown (0x2) at line 2704 (PID_DATA0 unexpected when
  // iso_mdata_cnt_up /= 00), which the non-HBW suite above cannot reach -
  // see that suite's README and this sequence's header for the rationale.
  `include "caliptra_ss_usb_hs_dev_err_iso_pid_seq_hbw_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_iso_pid_seq_hbw_test.svh"

  // Token-direction mismatch while an ISO transaction is pending.
  // Closes RTL line/branch coverage of usb_pie.m.vhdl lines
  // 2192/2211/2231/2251 (packet_unexpected 0x3, same bin as
  // err_pkt_unexpected / err_iso_stalled - see sequence header).
  `include "caliptra_ss_usb_hs_dev_err_iso_token_mismatch_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_err_iso_token_mismatch_test.svh"

  // BULK OUT token to an endpoint number with no physical endpoint behind it
  // (EP15 for C_DEV0_NBPHYSEP = 28): the device must not respond at all (no

  // ACK/NAK/STALL), checked by a bounded bus-silence observation.
  `include "caliptra_ss_usb_hs_dev_unsupported_ep_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_unsupported_ep_test.svh"
  // BULK OUT token to a DISABLED endpoint (EP4, a real hardware-backed
  // endpoint whose EP command/status list word carries D = 1): same observable
  // as the unsupported-endpoint pair above - no ACK/NAK/STALL - but a
  // different RTL cause. Enable/disable is NOT a register operation on this
  // controller: EPSKIP/EPINUSE/EPBUFCFG are buffer controls and the only
  // per-endpoint enable is the D field, bit 30, of the EP list word.
  `include "caliptra_ss_usb_hs_dev_disabled_ep_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_disabled_ep_test.svh"
  // usb_dma READ_EPINFO coverage: rate-feedback mode and descriptor TR/TV
  // set/clear on both words of the 64-bit EP-list read (EP5 OUT).
  `include "caliptra_ss_usb_hs_dev_epinfo_rate_feedback_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_epinfo_rate_feedback_test.svh"
  `include "caliptra_ss_usb_hs_dev_disconnect_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_disconnect_test.svh"
  `include "caliptra_ss_usb_hs_dev_vbus_absent_boot_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_vbus_absent_boot_test.svh"

  // Hub-bypass enumeration: firmware leaves HUB_CTRL.HUB_EN clear, so the
  // compound muxes device0 straight onto the upstream link and the hub is not
  // a bus participant. The only enumerating test that exercises the
  // hub_enable_q = '0' legs of the compound structure muxes. Self-contained:
  // it calls no hub_enum_stepA/B/C helper and USBDC0 takes address 1 (not the
  // address 2 of every hub-mode test).
  `include "caliptra_ss_usb_hs_dev_hub_bypass_enum_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_hub_bypass_enum_test.svh"
  `include "caliptra_ss_usb_hs_dev_nbyte_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_nbyte_test.svh"
  `include "caliptra_ss_usb_hs_dev_hub_port_suspend_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_hub_port_suspend_test.svh"
  `include "caliptra_ss_usb_hs_dev_hub_port_suspend_remotewake_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_hub_port_suspend_remotewake_test.svh"
  `include "caliptra_ss_usb_hs_dev_powerdown_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_powerdown_test.svh"
  `include "caliptra_ss_usb_hs_dev_global_suspend_L2_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_global_suspend_L2_test.svh"
  `include "caliptra_ss_usb_hs_dev_lpm_l1_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_lpm_l1_test.svh"
  // Full-speed sibling of the pair above, with its own sequence.
  //
  // The sequence is a branch of the HS one, not a reuse, so FS changes cannot
  // regress the HS flow (which is proven in the waves). The FS-only deltas are
  // a much shorter ENABLED_POLL_MAX_US and step 8 not failing the
  // device-driven leg; see that file's header for the measurements behind
  // both, including why the ~51 ms resume seen in the waveform is the step-8
  // ceiling expiring rather than a late host resume.

  `include "caliptra_ss_usb_fs_dev_lpm_l1_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_lpm_l1_test.svh"
  // The hub-request counterpart of the lpm_l1 pair above lives with the other
  // dual-device tests: caliptra_ss_usb_dual_device_hs_hub_port_l1. There is no
  // separate hub-targeted L1 test because there is no such request - see the
  // note there.
  // Host-driven HS global suspend/resume sanity check on dev0. Renamed from
  // caliptra_ss_usb_hs_dev_remote_wakeup: it never drove a device-initiated
  // wakeup, so the old name was misleading. The verdict is DUT-side, in
  // caliptra_ss_usb_suspend_resume_checker.
  `include "caliptra_ss_usb_hs_dev_sanity_suspend_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_sanity_suspend_test.svh"
  `include "caliptra_ss_usb_hs_dev_resume_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_resume_test.svh"
//  `include "caliptra_ss_usb_hs_dev_ctrl_ep_sequence.svh"
//  `include "caliptra_ss_usb_hs_dev_ctrl_ep_test.svh"
//  `include "caliptra_ss_usb_hs_dev_sof_sequence.svh"
//  `include "caliptra_ss_usb_hs_dev_sof_test.svh"
  `include "caliptra_ss_usb_hs_dev_iso_out_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_iso_out_test.svh"
  `include "caliptra_ss_usb_hs_host_bulk_out_sequence.svh"
  `include "caliptra_ss_usb_hs_host_bulk_out_test.svh"
  `include "caliptra_ss_usb_hs_host_iso_out_sequence.svh"
  `include "caliptra_ss_usb_hs_host_iso_out_test.svh"
//  `include "caliptra_ss_usb_hs_host_powerdown_sequence.svh"
//  `include "caliptra_ss_usb_hs_host_powerdown_test.svh"
  `include "caliptra_ss_usb_hs_host_remotewakeup_sequence.svh"
  `include "caliptra_ss_usb_hs_host_remotewakeup_test.svh"
//  `include "caliptra_ss_usb_hs_host_resume_sequence.svh"
//  `include "caliptra_ss_usb_hs_host_resume_test.svh"

  // FS additional testcases
  `include "caliptra_ss_usb_fs_dev_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_bulk_loopback_test.svh"
  `include "caliptra_ss_usb_fs_dev_disconnect_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_disconnect_test.svh"
//  `include "caliptra_ss_usb_fs_host_intnak_sequence.svh"
//  `include "caliptra_ss_usb_fs_host_intnak_test.svh"
//  `include "caliptra_ss_usb_fs_host_remotewakeup_sequence.svh"
//  `include "caliptra_ss_usb_fs_host_remotewakeup_test.svh"
  // Re-enabled: both the sequence and the firmware were rewritten to actually
  // test device-initiated remote wakeup (the sequence now waits on
  // svt_usb_status::device_remote_wakeup_in_progress instead of driving an
  // unconditional host resume after a fixed delay). See the test README.
  `include "caliptra_ss_usb_fs_host_remotewakeup_fromdevice_sequence.svh"
  `include "caliptra_ss_usb_fs_host_remotewakeup_fromdevice_test.svh"
  `include "caliptra_ss_usb_hs_host_remotewakeup_fromdevice_sequence.svh"
  `include "caliptra_ss_usb_hs_host_remotewakeup_fromdevice_test.svh"
//  `include "caliptra_ss_usb_fs_idau_sec_level_sequence.svh"
//  `include "caliptra_ss_usb_fs_idau_sec_level_test.svh"
//  `include "caliptra_ss_usb_fs_root2_sequence.svh"
//  `include "caliptra_ss_usb_fs_root2_test.svh"

  // ACC-generated FS<->HS counterpart testcases (ported with acc)
  `include "caliptra_ss_usb_hs_clock_sequence.svh"
  `include "caliptra_ss_usb_hs_clock_test.svh"
  // cptra_ss_usb_frametoggle_o primary-output functionality. Same link-up +
  // SOF + observe shape as hs_clock; verdict owned by
  // caliptra_ss_usb_frametoggle_checker.sv.
  `include "caliptra_ss_usb_hs_dev_frametoggle_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_frametoggle_test.svh"

  // Full speed leg of the frame toggle output check. Same shape as the high
  // speed pair above, with high_speed_capable=0, boot_usb_core_fs() firmware
  // and a 1 ms expected frame period instead of the 125 us microframe.
  `include "caliptra_ss_usb_fs_dev_frametoggle_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_frametoggle_test.svh"

  `include "caliptra_ss_usb_hs_dev_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_bulk_loopback_test.svh"
  `include "caliptra_ss_usb_hs_dev_int_loopback_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_int_loopback_test.svh"
  // Combined INTERRUPT (EP1) + ISOCHRONOUS (EP2) + INTERRUPT (EP3) device
  // test. Endpoint access order is EP1 -> EP2 -> EP3, with all three
  // endpoints armed concurrently in the same EP command/status list. The
  // sequence runs two loops of EP1 -> EP2 -> EP3 with a per-loop data pattern
  // shift, so firmware re-arming of all three endpoints is also covered.
  `include "caliptra_ss_usb_hs_dev_int_iso_mix_sequence.svh"
  `include "caliptra_ss_usb_hs_dev_int_iso_mix_test.svh"
  `include "caliptra_ss_usb_fs_conn_sequence.svh"
  `include "caliptra_ss_usb_fs_conn_test.svh"
  `include "caliptra_ss_usb_fs_dev_bulk_out_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_bulk_out_test.svh"
  // Full-Speed sibling of caliptra_ss_usb_hs_dev_unsupported_ep: BULK OUT
  // token to an endpoint number with no physical endpoint behind it (EP15 for
  // C_DEV0_NBPHYSEP = 28). The endpoint map is speed independent, so only the
  // wire speed, packet sizes and observation delays differ.
  `include "caliptra_ss_usb_fs_dev_unsupported_ep_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_unsupported_ep_test.svh"
  `include "caliptra_ss_usb_fs_dev_iso_out_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_iso_out_test.svh"
  // Full Speed sibling of caliptra_ss_usb_hs_dev_int_iso_mix: INTERRUPT EP1 +
  // ISOCHRONOUS EP2 + INTERRUPT EP3 armed concurrently and driven in the order
  // EP1 -> EP2 -> EP3. Only ONE loop is run (the HS test runs two), because at
  // Full Speed every token costs far more simulation time. The ISO side follows
  // the FS rules proven by caliptra_ss_usb_fs_dev_iso_out: ISO OUT re-armed per
  // 512-byte token and ISO IN ping-pong with RF selecting ISO.
  `include "caliptra_ss_usb_fs_dev_int_iso_mix_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_int_iso_mix_test.svh"
  `include "caliptra_ss_usb_fs_dev_nbyte_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_nbyte_test.svh"
  `include "caliptra_ss_usb_fs_dev_powerdown_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_powerdown_test.svh"
  `include "caliptra_ss_usb_fs_dev_global_suspend_L2_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_global_suspend_L2_test.svh"
  `include "caliptra_ss_usb_fs_dev_resume_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_resume_test.svh"

  // USBDC1 (device1) replicated testcases. Same scenarios as the USBDC0
  // families above, but the host brings up hub downstream port 2 and the
  // firmware is built with -DUSB_DEV_SEL=1 so the shared USB library targets
  // the USBDC1 aperture at 0x2001_0000. Generated by
  // tools/scripts/gen_usb_dev_variants.py.
  `include "caliptra_ss_usb_hs_dev1_bulk_out_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_bulk_out_test.svh"
  // USBDC1 replica of caliptra_ss_usb_hs_dev_unsupported_ep: BULK OUT token
  // to an endpoint number with no physical endpoint behind it (EP15 for
  // C_DEV1_NBPHYSEP = 28). The endpoint map is identical on both device
  // instances, so only the hub downstream port (port 2) and the firmware
  // build flag (-DUSB_DEV_SEL=1) differ.
  `include "caliptra_ss_usb_hs_dev1_unsupported_ep_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_unsupported_ep_test.svh"
  `include "caliptra_ss_usb_hs_dev1_nbyte_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_nbyte_test.svh"
  `include "caliptra_ss_usb_hs_dev1_iso_out_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_iso_out_test.svh"
  `include "caliptra_ss_usb_hs_dev1_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_bulk_loopback_test.svh"
  // Dual-device parallel bulk loopback: exercises BOTH embedded controllers
  // (USBDC0 port 1 @addr2, USBDC1 port 2 @addr3) in one image. The matching
  // firmware is built with -DUSB_HUB_COMPOUND_DEV1_IRQ (NOT -DUSB_DEV_SEL=1)
  // and services dev1 on PIC vector 6 via the TB IRQ loopback.
  `include "caliptra_ss_usb_dual_device_hs_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_dual_device_hs_bulk_loopback_test.svh"
  `include "caliptra_ss_usb_dual_device_hs_dev0_hotplug_sequence.svh"
  `include "caliptra_ss_usb_dual_device_hs_dev0_hotplug_test.svh"
  // The hub-request L1 scenario: SetAndTestPortFeature(PORT_L1) targeting each
  // of the two downstream devices in turn, checking per-port isolation, the
  // SUCCESS/NYET/STALL-code response ladder and the request validation (a
  // wIndex port field of 0 - i.e. the hub itself - must STALL, since
  // SetAndTestPortFeature(PORT_L1) is only legal against a downstream port).
  // Dual-device because the hub's per-port L1 inputs come from the DEVICE CSRs,
  // so port 2 can only answer SUCCESS if USBDC1 is booted. The firmware polls
  // both controllers from one loop, so unlike the bulk loopback pair above it
  // needs neither -DUSB_HUB_COMPOUND_DEV1_IRQ nor the TB IRQ loopback plusarg.
  `include "caliptra_ss_usb_dual_device_hs_hub_port_l1_sequence.svh"
  `include "caliptra_ss_usb_dual_device_hs_hub_port_l1_test.svh"
  // Full-speed port of the pair above. Unlike the lpm_l1 FS variant this one
  // does get its own sequence copy: the HS sequence hard-codes its own class
  // name in the test's config_db lookup, so the two cannot share one object.
  `include "caliptra_ss_usb_dual_device_fs_hub_port_l1_sequence.svh"
  `include "caliptra_ss_usb_dual_device_fs_hub_port_l1_test.svh"

  // Full-speed port of the dual-device bulk loopback pair above. Same dual
  // aperture firmware topology and same TB dev1 IRQ loopback; the link is
  // forced to FS (host high_speed_capable=0 plus boot_usb_core_fs() in the
  // firmware) and the TB FS line-speed checker is armed by the test .mk so the
  // run fails if the link silently came up at HS.
  `include "caliptra_ss_usb_dual_device_fs_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_dual_device_fs_bulk_loopback_test.svh"
  `include "caliptra_ss_usb_hs_dev1_disconnect_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_disconnect_test.svh"
  `include "caliptra_ss_usb_hs_dev1_powerdown_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_powerdown_test.svh"
  `include "caliptra_ss_usb_hs_dev1_global_suspend_L2_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_global_suspend_L2_test.svh"
  `include "caliptra_ss_usb_hs_dev1_resume_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_resume_test.svh"
  `include "caliptra_ss_usb_fs_dev1_bulk_loopback_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_bulk_loopback_test.svh"
  `include "caliptra_ss_usb_fs_dev1_bulk_out_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_bulk_out_test.svh"
  `include "caliptra_ss_usb_fs_dev1_disconnect_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_disconnect_test.svh"
  `include "caliptra_ss_usb_fs_dev1_iso_out_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_iso_out_test.svh"
  `include "caliptra_ss_usb_fs_dev1_nbyte_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_nbyte_test.svh"
  `include "caliptra_ss_usb_fs_dev1_powerdown_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_powerdown_test.svh"
  `include "caliptra_ss_usb_fs_dev1_global_suspend_L2_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_global_suspend_L2_test.svh"
  `include "caliptra_ss_usb_fs_dev1_resume_sequence.svh"
  `include "caliptra_ss_usb_fs_dev1_resume_test.svh"

  // USBDC1 (device1) bring-up / link-observation counterparts of the dev0
  // non-device tests. caliptra_ss_usb_dev1_init runs the full hub + USBDC1
  // enumeration; the other three only observe link bring-up while the
  // firmware drives USBDC1 (-DUSB_DEV_SEL=1). The dev1 init variant reuses
  // caliptra_ss_usb_port_reset_sequence from caliptra_ss_usb_init_sequence.svh
  // and therefore must be included after it.
  `include "caliptra_ss_usb_dev1_init_sequence.svh"
  `include "caliptra_ss_usb_dev1_init_test.svh"
  `include "caliptra_ss_usb_hs_dev1_clock_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_clock_test.svh"
  `include "caliptra_ss_usb_hs_dev1_conn_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_conn_test.svh"
  `include "caliptra_ss_usb_usbd1_conn_sequence.svh"
  `include "caliptra_ss_usb_usbd1_conn_test.svh"

  // USBD testcases
  `include "caliptra_ss_usb_usbd_conn_sequence.svh"
  `include "caliptra_ss_usb_usbd_conn_test.svh"

  // Device-status / qualifier testcases, split into three focused scenarios,
  // each with an HS and an FS variant:
  //   - get_status:     SetFeature/ClearFeature(DEVICE_REMOTE_WAKEUP)+GET_STATUS
  //                     for hub and dev0 (caliptra_ss_usb_get_status_sequence).
  //   - hub_qualifier:  GetDeviceQualifier for the hub
  //                     (caliptra_ss_usb_hub_qualifier_sequence).
  //   - get_hub_status: hub-class GetHubStatus
  //                     (caliptra_ss_usb_get_hub_status_sequence).
  //   - get_device_descriptor: standard GET_DESCRIPTOR(DEVICE) for hub and dev0
  //                     (caliptra_ss_usb_get_device_descriptor_sequence).
  //   - get_bos_descriptor: standard GET_DESCRIPTOR(BOS) for the hub, read
  //                     twice (5-byte header, then the full 12 bytes)
  //                     (caliptra_ss_usb_get_bos_descriptor_sequence).
  `include "caliptra_ss_usb_hs_dev_get_status_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_status_test.svh"
  `include "caliptra_ss_usb_hs_dev_hub_qualifier_test.svh"
  `include "caliptra_ss_usb_fs_dev_hub_qualifier_test.svh"
  `include "caliptra_ss_usb_hs_dev_get_hub_status_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_hub_status_test.svh"
  `include "caliptra_ss_usb_hs_dev_get_hub_descriptor_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_hub_descriptor_test.svh"
  `include "caliptra_ss_usb_hs_dev_get_bos_descriptor_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_bos_descriptor_test.svh"
  // Standard GET_INTERFACE on the hub and on dev0 (both return
  // bAlternateSetting=0; the hub answers in EP0 hardware, dev0 in firmware).
  // The FS sibling reuses the same sequence and only applies the FS VIP
  // conversion block. The dev1 variant (HS only) lives with the other dev1
  // command-value-check tests below.
  `include "caliptra_ss_usb_hs_dev_get_interface_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_interface_test.svh"
  // HS-only hub CONFIGURATION / OTHER_SPEED_CONFIGURATION descriptor check
  // (OTHER_SPEED_CONFIGURATION is defined only for HS-capable devices).
  `include "caliptra_ss_usb_hs_dev_hub_config_descriptor_test.svh"
  `include "caliptra_ss_usb_hs_dev_hub_descriptor_all_offsets_test.svh"
  `include "caliptra_ss_usb_hs_dev_ep_config_upper_word_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_ep_config_upper_word_test.svh"
  `include "caliptra_ss_usb_hs_dev_ep_config_upper_word_test.svh"
  // FS variant: CONFIGURATION-only descriptor check (no OTHER_SPEED_CONFIG),
  // IRQ-driven MCU firmware.
  `include "caliptra_ss_usb_fs_dev_hub_config_descriptor_test.svh"

  `include "caliptra_ss_usb_hs_dev_get_device_descriptor_test.svh"
  `include "caliptra_ss_usb_fs_dev_get_device_descriptor_test.svh"

  // USBDC1 (device1) replicas of the four device-status / qualifier families
  // above. Each brings up hub downstream port 2 (USBDC1) and checks the
  // addressed device as "dev1"; the matching firmware is built with
  // -DUSB_DEV_SEL=1. These four families share a non-prefixed base sequence
  // for the dev0 variants, so the dev1 sequences are dedicated files (they
  // cannot be produced by gen_usb_dev_variants.py). Only HS variants are
  // provided (dev1-only Full Speed is not a supported configuration - see
  // claude_md/15_usb_dev1_replication.md section 8). Sequences must precede
  // their tests.
  `include "caliptra_ss_usb_hs_dev1_get_status_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_hub_qualifier_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_get_hub_status_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_get_device_descriptor_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_get_interface_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_get_status_test.svh"
  `include "caliptra_ss_usb_hs_dev1_hub_qualifier_test.svh"
  `include "caliptra_ss_usb_hs_dev1_get_hub_status_test.svh"
  `include "caliptra_ss_usb_hs_dev1_get_device_descriptor_test.svh"
  // Standard GET_INTERFACE on the hub and on dev1 (both return
  // bAlternateSetting=0; the hub answers in EP0 hardware, dev1 in firmware).
  `include "caliptra_ss_usb_hs_dev1_get_interface_test.svh"

  // HS-only hub SET_FEATURE(DEVICE, TEST_MODE): one random invalid test
  // selector (6..255, must be stalled) then one random valid selector (1..5,
  // must be accepted), both observed on the RTL usb_phy_test_mode register
  // through check_phy_test_mode(). Hub-only enumeration; the accepted request
  // is the last USB activity because the PIE then enters BUS_EVENT_TEST_MODE
  // until a power cycle.
  `include "caliptra_ss_usb_hs_hub_test_mode_test.svh"

  // Full-speed sibling of the hub SET_FEATURE(DEVICE, TEST_MODE) test above.
  // The EP0 request decode is speed-independent, so the same accept/reject
  // scenario is run with the FS VIP conversion applied. The accepted request
  // is still the last USB activity: at FS it also forces the HS electrical
  // gate and drops the link, which is harmless only because the final check
  // reads the RTL usb_phy_test_mode probe and not the bus.
  `include "caliptra_ss_usb_fs_hub_test_mode_test.svh"

  // HS-only hub ENDPOINT_HALT round trip on the one Halt-able hub endpoint
  // (endpoint 1 IN, wIndex=0x0081): GET_STATUS baseline, SET_FEATURE,
  // GET_STATUS, CLEAR_FEATURE, GET_STATUS. Control transfers only, hub-only
  // enumeration; the status bit is read back out of
  // usb_ep_config_handler.reg_ep_stall through epconfig_stall.
  `include "caliptra_ss_usb_hs_hub_endpoint_halt_test.svh"
  // Hub EP0 control requests for unsupported features, SETUP mask/length
  // patterns outside the standard request set, GetConfiguration and the EP0 IN
  // STALL legs of usb_ep0_handler.m.vhdl. Code-coverage directed test; the
  // firmware patches one SETUP-table word to make the last-row wIndex
  // mismatch reachable (see the sequence header section 3).
  `include "caliptra_ss_usb_hs_hub_ep0_unsupported_features_valid_port_test.svh"
  `include "caliptra_ss_usb_fs_hub_endpoint_halt_test.svh"
  `include "caliptra_ss_usb_hs_hub_int_ep_status_change_test.svh"
  `include "caliptra_ss_usb_hs_hub_class_req_stall_test.svh"
  `include "caliptra_ss_usb_hs_hub_class_req_invalid_test.svh"
  `include "caliptra_ss_usb_hs_hub_unsupported_get_port_status_test.svh"

  // USBDC1 (device1) replicas of the two remaining hub-descriptor families.
  // Both issue hub-class GET_DESCRIPTOR with wIndex=0, which is a hub-global
  // request carrying no downstream port number, so the transfers themselves
  // are unchanged from the dev0 source. The only delta is that enumeration
  // brings up hub downstream port 2 and the firmware targets USBDC1. Both
  // are interrupt driven, so they are built with -DUSB_HUB_COMPOUND_DEV1_IRQ
  // and select USBDC1 at RUNTIME via usb_select_device(1) rather than with
  // -DUSB_DEV_SEL=1; see their .c files for why the compile-time alias is
  // unsafe when PIC vector 3 is also enabled. Sequences must precede tests.

  `include "caliptra_ss_usb_hs_dev1_get_hub_descriptor_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_hub_config_descriptor_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_get_hub_descriptor_test.svh"
  `include "caliptra_ss_usb_hs_dev1_hub_config_descriptor_test.svh"

  // USBDC1 (device1) replicas of the hub downstream port-suspend and the
  // INTERRUPT-endpoint loopback families. Unlike the descriptor families
  // above, port_suspend does steer a specific downstream port, so its port
  // under test moves from 1 to 2 and bring-up uses
  // hub_port_bringup_stepB_dev1() / usbdc1_enum_stepC().
  `include "caliptra_ss_usb_hs_dev1_hub_port_suspend_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_int_loopback_sequence.svh"
  `include "caliptra_ss_usb_hs_dev1_hub_port_suspend_test.svh"
  `include "caliptra_ss_usb_hs_dev1_int_loopback_test.svh"

  // Full-Speed variants of the three device families that previously existed
  // only at High Speed. The device controller under test is unchanged
  // (USBDC0); the test puts the VIP into FS-only mode and the firmware poll
  // budget is scaled for the slower link.
  `include "caliptra_ss_usb_fs_dev_hub_port_suspend_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_int_loopback_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_lpm_l1_sequence.svh"
  `include "caliptra_ss_usb_fs_dev_hub_port_suspend_test.svh"
  `include "caliptra_ss_usb_fs_dev_int_loopback_test.svh"
  `include "caliptra_ss_usb_fs_dev_lpm_l1_test.svh"


//  `include "caliptra_ss_usb_usbd_wakeup_sequence.svh"
//  `include "caliptra_ss_usb_usbd_wakeup_test.svh"
//  `include "caliptra_ss_usb_usbd_wakeup_fromdevice_sequence.svh"
//  `include "caliptra_ss_usb_usbd_wakeup_fromdevice_test.svh"

  // ==== Upstream OCP Recovery sequences (preserved from upstream test_pkg) ====
  `include "caliptra_ss_usb_ocp_recovery_base_sequence.svh"
  `include "caliptra_ss_usb_ocp_arbiter_packet_callback.svh"
  `include "caliptra_ss_usb_ocp_stall_model.svh"
  `include "caliptra_ss_usb_ocp_fifo_packet_model.svh"
  `include "caliptra_ss_usb_ocp_scoreboard.svh"
  `include "caliptra_ss_usb_ocp_arbiter_checker.svh"
  `include "caliptra_ss_usb_supersession_evidence.svh"
  `include "caliptra_ss_usb_supersession_packet_callback.svh"
  `include "caliptra_ss_usb_supersession_transfer_subscriber.svh"
  `include "caliptra_ss_usb_supersession_expected_report_catcher.svh"
  `include "caliptra_ss_usb_supersession_selftest_catcher.svh"
  `include "caliptra_ss_usb_supersession_checker.svh"
  `include "caliptra_ss_usb_ocp_malformed_timeout_catcher.svh"
  `include "caliptra_ss_usb_ocp_corrupt_setup_timeout_catcher.svh"
  `include "caliptra_ss_usb_stale_publication_protocol.svh"
  `include "caliptra_ss_usb_supersession_fault_callback.svh"
  `include "caliptra_ss_usb_setup_incomplete_callback.svh"
  `include "caliptra_ss_usb_ocp_post_sync_arbiter_base_sequence.svh"
  `include "caliptra_ss_usb_ocp_disconnect_sequence.svh"
  `include "caliptra_ss_usb_ocp_fifo_flow_control_sequence.svh"
  `include "caliptra_ss_usb_ocp_fifo_boundaries_sequence.svh"
  `include "caliptra_ss_usb_ocp_flow_random_image_sequence.svh"
  `include "caliptra_ss_usb_ocp_flow_multistage_sequence.svh"
  `include "caliptra_ss_usb_ocp_recovery_sequence.svh"
  `include "caliptra_ss_usb_ocp_fifo_ring_sequence.svh"
  `include "caliptra_ss_usb_ocp_cmd_handling_sequence.svh"
  `include "caliptra_ss_usb_ocp_cmd_register_toggle_sequence.svh"
  `include "caliptra_ss_usb_ocp_access_collision_sequence.svh"
  `include "caliptra_ss_usb_ocp_device_status_access_semantics_sequence.svh"
  `include "caliptra_ss_usb_ocp_w1dc_access_semantics_sequence.svh"
  `include "caliptra_ss_usb_ocp_recovery_activation_access_semantics_sequence.svh"
  `include "caliptra_ss_usb_ocp_firmware_status_ownership_sequence.svh"
  `include "caliptra_ss_usb_ocp_directed_packet_sequence.svh"
  `include "caliptra_ss_usb_ocp_raw_response_callback.svh"
  `include "caliptra_ss_usb_ocp_stall_base_sequence.svh"
  `include "caliptra_ss_usb_ocp_protocol_stall_matrix_sequence.svh"
  `include "caliptra_ss_usb_ocp_persistent_stall_sequence.svh"
  `include "caliptra_ss_usb_ocp_fifo_local_behavior_sequence.svh"
  `include "caliptra_ss_usb_ocp_packet_observer_selftest_sequence.svh"
  `include "caliptra_ss_usb_ocp_firmware_protocol_error_sequence.svh"
  `include "caliptra_ss_usb_ocp_interrupted_transfer_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_base_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_supersession_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_malformed_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_stale_negative_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_debug_csr_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_debug_wrap_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_termination_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_address_handoff_sequence.svh"
  `include "caliptra_ss_usb_ocp_setup_incomplete_packet_sequence.svh"

  `include "caliptra_ss_usb_ocp_recovery_env.svh"

  // ==== Upstream OCP Recovery tests (preserved from upstream test_pkg) ====
  `include "caliptra_ss_usb_ocp_recovery_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_ring_test.svh"
  `include "caliptra_ss_usb_ocp_cmd_handling_test.svh"
  `include "caliptra_ss_usb_ocp_cmd_register_toggle_test.svh"
  `include "caliptra_ss_usb_ocp_access_collision_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_flow_control_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_boundaries_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_flow_indices_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_flow_status_flags_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_flow_usb_nak_test.svh"
  `include "caliptra_ss_usb_ocp_flow_random_image_test.svh"
  `include "caliptra_ss_usb_ocp_flow_multistage_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_large_multitransfer_image_test.svh"
  `include "caliptra_ss_usb_ocp_device_status_access_semantics_test.svh"
  `include "caliptra_ss_usb_ocp_w1dc_access_semantics_test.svh"
  `include "caliptra_ss_usb_ocp_device_fifo_clear_test.svh"
  `include "caliptra_ss_usb_ocp_recovery_activation_access_semantics_test.svh"
  `include "caliptra_ss_usb_ocp_firmware_status_ownership_test.svh"
  `include "caliptra_ss_usb_ocp_arbiter_test.svh"
  `include "caliptra_ss_usb_ocp_setup_supersession_test.svh"
  `include "caliptra_ss_usb_ocp_setup_malformed_test.svh"
  `include "caliptra_ss_usb_ocp_setup_stale_negative_test.svh"
  `include "caliptra_ss_usb_ocp_setup_debug_csr_test.svh"
  `include "caliptra_ss_usb_ocp_setup_debug_wrap_test.svh"
  `include "caliptra_ss_usb_ocp_setup_termination_test.svh"
  `include "caliptra_ss_usb_ocp_setup_address_handoff_test.svh"
  `include "caliptra_ss_usb_ocp_setup_incomplete_packet_test.svh"
  `include "caliptra_ss_usb_ocp_disconnect_test.svh"
  `include "caliptra_ss_usb_ocp_dcon_disconnect_test.svh"
  `include "caliptra_ss_usb_ocp_protocol_stall_matrix_test.svh"
  `include "caliptra_ss_usb_ocp_firmware_protocol_error_test.svh"
  `include "caliptra_ss_usb_ocp_interrupted_transfer_test.svh"
  `include "caliptra_ss_usb_ocp_fifo_local_behavior_test.svh"

endpackage

// File contains AI-generated response based on internal company sources
