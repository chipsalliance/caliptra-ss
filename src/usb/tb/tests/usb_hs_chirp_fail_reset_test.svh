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
// usb_bus_reset_test with the USB 2.0 7.1.7.5 step 8b fallback checked on both
// resets: the power-on reset and the target reset from L2 or L1. The host sends
// +usb_chirp_kj_pairs=1..2 Chirp K-J pairs on each reset, so the DUT must revert
// to FS TWTFS after its chirp while reset SE0 is still driven, every time.
class usb_hs_chirp_fail_reset_test extends usb_bus_reset_test;
  `uvm_component_utils(usb_hs_chirp_fail_reset_test)

  int kj_pairs;

  function new(string name = "usb_hs_chirp_fail_reset_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    kj_pairs = cfg.hs_chirp_kj_pairs;
    if (!(kj_pairs inside {[1:2]})) begin
      `uvm_fatal("USB_CHIRP", "Requires +usb_chirp_kj_pairs=1..2")
    end
    // The checker observes the DUT UTMI XcvrSelect, OpMode, TXValid and LineState.
    cfg.require_phy_if(USB_PHY_UTMI);
  endfunction

  task run_phase(uvm_phase phase);
    usb_hs_chirp_fallback_checker chirp_checker;

    chirp_checker = usb_hs_chirp_fallback_checker::type_id::create("chirp_checker");
    chirp_checker.mac_if = env.usb_20_mac_if;
    chirp_checker.expected_k = kj_pairs;
    chirp_checker.expected_j = kj_pairs;
    // Sibling branches: env.wait_for_reset() ends in disable fork (IEEE 1800-2023
    // 9.6.3), which would kill a join_none child of this process.
    fork
      begin
        // Own objection: a missing chirp on either reset must time out, not pass.
        phase.raise_objection(this);
        chirp_checker.check_reset("Power-on reset");
        chirp_checker.check_reset($sformatf("L%0d target reset", l1 ? 1 : 2));
        phase.drop_objection(this);
      end
      begin
        super.run_phase(phase);
      end
    join
  endtask
endclass
