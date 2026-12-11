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

// LPM response sweep: +usb_lpm_response=ACK|NYET|STALL selects the DUT answer,
// HIRD 0..15 is swept. +usb_lpm_hird=N runs one HIRD only (debug).
// +usb_lpm_check_wlength adds the SetAndTest wLength Request Error cases (hub STALL).
// +usb_lpm_check_hub_pending adds a HUB NYET case with a hub status change pending (hub NYET).
// +usb_lpm_check_l1_entry_change requires C_PORT_L1 = 0 after a successful SetAndTest (hub).
// +usb_lpm_check_l1_noop repeats SetAndTest to a port in L1 and requires a no-op with Success (hub ACK).
// +usb_lpm_check_clear_hird sends the SetAndTest HIRD in ClearPortFeature(PORT_L1) wIndex[7:4] (hub ACK).
class usb_lpm_response_test extends usb_base_test;
  `uvm_component_utils(usb_lpm_response_test)

  function new(string name = "usb_lpm_response_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 60ms;
  endfunction

  // Legacy HIRD timing at build; the ACK sweep reprograms the resume drive per HIRD.
  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    cfg.lpm_timing_policy = usb_env_cfg::USB_LPM_TIMING_LEGACY_HIRD1;
    cfg.recovery_transfer_timeout = cfg.speed == USB_SPEED_FULL ? USB_FS_L1_CYCLE_TIMEOUT : USB_DEFAULT_LINK_TIMEOUT;
  endfunction

  virtual function time full_speed_timeout();
    return USB_FS_ENUMERATION_BUDGET + USB_FS_LPM_DISCOVERY_BUDGET +
      40 * USB_FS_L1_CYCLE_TIMEOUT + USB_FS_TRANSFER_TIMEOUT + USB_FS_FRAME_PERIOD;
  endfunction

  task run_phase(uvm_phase phase);
    usb_lpm_response_seq sequence_handle;
    uvm_cmdline_processor clp;
    string values[$];

    phase.raise_objection(this);
    env.wait_for_reset();
    sequence_handle = usb_lpm_response_seq::type_id::create("lpm_response_sequence");
    clp = uvm_cmdline_processor::get_inst();
    if (clp.get_arg_values("+usb_lpm_response=", values) != 1) begin
      `uvm_fatal("USB_LPM_TEST", "Supply exactly one +usb_lpm_response=ACK|NYET|STALL")
    end
    case (values[0])
      "ACK": begin
        sequence_handle.mode = usb_lpm_response_seq::LPM_RESPONSE_ACK;
      end
      "NYET": begin
        sequence_handle.mode = usb_lpm_response_seq::LPM_RESPONSE_NYET;
      end
      "STALL": begin
        sequence_handle.mode = usb_lpm_response_seq::LPM_RESPONSE_STALL;
      end
      default: begin
        `uvm_fatal("USB_LPM_TEST", $sformatf("+usb_lpm_response must be ACK, NYET or STALL, not '%s'", values[0]))
      end
    endcase
    values.delete();
    case (clp.get_arg_values("+usb_lpm_hird=", values))
      0: begin
      end
      1: begin
        // Decimal 0..15 only; atoi() would turn a typo into HIRD 0.
        if (values[0].len() == 0 || values[0].len() > 2) begin
          `uvm_fatal("USB_LPM_TEST", $sformatf("+usb_lpm_hird must be 0..15, not '%s'", values[0]))
        end
        for (int i = 0; i < values[0].len(); i++) begin
          if (values[0][i] < 8'h30 || values[0][i] > 8'h39) begin
            `uvm_fatal("USB_LPM_TEST", $sformatf("+usb_lpm_hird must be 0..15, not '%s'", values[0]))
          end
        end
        sequence_handle.hird_only = values[0].atoi();
        if (sequence_handle.hird_only > 15) begin
          `uvm_fatal("USB_LPM_TEST", $sformatf("+usb_lpm_hird must be 0..15, not '%s'", values[0]))
        end
      end
      default: begin
        `uvm_fatal("USB_LPM_TEST", "Supply at most one +usb_lpm_hird=N")
      end
    endcase
    sequence_handle.check_set_and_test_wlength = clp.get_arg_matches("+usb_lpm_check_wlength", values) > 0;
    sequence_handle.check_hub_change_pending = clp.get_arg_matches("+usb_lpm_check_hub_pending", values) > 0;
    sequence_handle.check_l1_entry_change = clp.get_arg_matches("+usb_lpm_check_l1_entry_change", values) > 0;
    sequence_handle.check_l1_noop = clp.get_arg_matches("+usb_lpm_check_l1_noop", values) > 0;
    sequence_handle.check_clear_hird = clp.get_arg_matches("+usb_lpm_check_clear_hird", values) > 0;
    if (env_cfg.speed == USB_SPEED_FULL) begin
      sequence_handle.l1_timeout = USB_FS_L1_CYCLE_TIMEOUT;
    end
    sequence_handle.start(env.virtual_sequencer);
    if (!sequence_handle.completed) begin
      `uvm_fatal("USB_LPM_TEST", "LPM response sequence incomplete")
    end
    scenario_completed = sequence_handle.completed;
    phase.drop_objection(this);
  endtask
endclass
