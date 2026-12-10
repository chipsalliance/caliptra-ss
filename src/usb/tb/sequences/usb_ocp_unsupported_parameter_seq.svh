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

class usb_ocp_unsupported_parameter_seq extends usb_ocp_bringup_seq;
  `uvm_object_utils(usb_ocp_unsupported_parameter_seq)
  usb_ocp_scoreboard scoreboard;

  function new(string name = "usb_ocp_unsupported_parameter_seq");
    super.new(name);
  endfunction

  virtual function usb_ocp_base_host_seq ocp_prepare_host();
    usb_ocp_unsupported_parameter_host_seq host;
    host = usb_ocp_unsupported_parameter_host_seq::type_id::create("host");
    host.scoreboard = scoreboard;
    host.parameter_model = scoreboard.model.parameter_model;
    void'($value$plusargs("usb_ocp_parameter_samples=%d",host.samples));
    if (host.samples != 32)
      `uvm_fatal("OCP_PARAMETER_GUARD", "Select 32 samples to cover all five reset capability bits")
    return host;
  endfunction

  virtual function usb_ocp_base_mcu_seq ocp_prepare_mcu();
    usb_ocp_unsupported_parameter_mcu_seq mcu;
    mcu = usb_ocp_unsupported_parameter_mcu_seq::type_id::create("mcu");
    mcu.parameter_model = scoreboard.model.parameter_model;
    return mcu;
  endfunction

  virtual function usb_ocp_base_caliptra_seq ocp_prepare_caliptra();
    return usb_ocp_unsupported_parameter_caliptra_seq::type_id::create("caliptra");
  endfunction

  task body();
    if (!uvm_config_db#(usb_ocp_scoreboard)::get(p_sequencer,"","ocp_scoreboard",scoreboard) ||
        scoreboard.model.parameter_model != null || scoreboard.model.stall_model != null ||
        scoreboard.model.error_model != null)
      `uvm_fatal("OCP_PARAMETER_GUARD", "Missing mandatory scoreboard or duplicate scalar owner")
    if (ocp_cfg.full_speed || scoreboard.l2_model != null || scoreboard.reset_model != null ||
        scoreboard.model.require_dev0_ep0_replacement ||
        scoreboard.model.require_dev1_ep0_overlap || scoreboard.model.require_mixed_epn ||
        $test$plusargs("usb_ocp_control_zlp_canary") ||
        $test$plusargs("usb_ocp_cms_discovery") ||
        $test$plusargs("usb_ocp_stall_negative_") || $test$plusargs("usb_ocp_negative_"))
      `uvm_fatal("OCP_PARAMETER_GUARD", "Scalar stage2 does not own FS/reset/L2/replacement/canary/discovery modes")
    foreach (ocp_cfg.epn_profiles[i])
      if (ocp_cfg.epn_profiles[i] != null)
        `uvm_fatal("OCP_PARAMETER_GUARD", "Scalar stage2 requires unmodified standalone EP0 actors")
    scoreboard.model.parameter_model =
      usb_ocp_unsupported_parameter_model::type_id::create("unsupported_parameter_model");
    // The existing bounded control helper remains authoritative for hangs.
    // Missing STALL is recoverable only with real successful wire/native end.
    // Persistent firmware may idle for idle_poll_max before servicing an
    // ordinary SETUP. Budget that real service, not just hardware OCP latency.
    ocp_cfg.control_transfer_timeout = 4ms;
    super.body();
  endtask
endclass
