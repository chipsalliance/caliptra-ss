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
// USB 2.0 7.1.7.5 step 8b: the host answers the DUT chirp K with fewer than the
// three Chirp K-J pairs the device needs. usb_hs_chirp_fallback_checker proves
// the DUT reverts to FS TWTFS after its chirp while reset SE0 is still driven;
// the normal FS INIT enumeration and speed check follow.
//   +usb_chirp_kj_pairs=N  native host K-J pairs, 0..2 (usb_base_test)
//   +usb_chirp_raw_k       with N=0, drive one native physical-service K instead,
//                          so the DUT sees a Chirp K but never a Chirp J
class usb_hs_chirp_fail_test extends usb_init_test;
  `uvm_component_utils(usb_hs_chirp_fail_test)

  // Longer than the DUT 2.5 us (3.2 us debounced) Chirp K filter (USB 2.0 TFILT).
  localparam time RAW_K_DURATION = 8us;

  int kj_pairs;
  bit raw_k;

  function new(string name = "usb_hs_chirp_fail_test", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void configure_env_cfg(usb_env_cfg cfg);
    super.configure_env_cfg(cfg);
    kj_pairs = cfg.hs_chirp_kj_pairs;
    raw_k = $test$plusargs("usb_chirp_raw_k");
    if (cfg.speed != USB_SPEED_FULL || kj_pairs < 0 || (raw_k && kj_pairs != 0)) begin
      `uvm_fatal("USB_CHIRP", "Requires +usb_speed=FS and +usb_chirp_kj_pairs=0..2; +usb_chirp_raw_k requires 0 pairs")
    end
    // The checker observes the DUT UTMI XcvrSelect, OpMode, TXValid and LineState.
    cfg.require_phy_if(USB_PHY_UTMI);
  endfunction

  // Drive one native SVT physical-service line state on the host PHY.
  task drive_line(svt_usb_physical_service::physical_command_type_enum command);
    svt_configuration base_cfg;
    svt_usb_configuration host_cfg;
    svt_usb_physical_service service;

    env.host_agent.virt_sequencer.get_cfg(base_cfg);
    if (!$cast(host_cfg, base_cfg)) begin
      `uvm_fatal("USB_CHIRP", "SVT host configuration is unavailable")
    end
    service = svt_usb_physical_service::type_id::create("service");
    service.speed = host_cfg.speed;
    service.cfg = host_cfg;
    if (!service.randomize() with { physical_command == command; device_address == 0; }) begin
      `uvm_fatal("USB_CHIRP", "Unable to randomize the physical service")
    end
    `uvm_info("USB_CHIRP", $sformatf("Driving native physical service %s", command.name()), UVM_LOW)
    env.host_agent.virt_sequencer.usb_20_phys_service_sequencer.execute_item(service);
  endtask

  // Check the power-on reset chirp. With +usb_chirp_raw_k, one native host K
  // starts after the host's own TWTDCH following the DUT chirp.
  task check_reset_chirp();
    usb_hs_chirp_fallback_checker chirp_checker;

    chirp_checker = usb_hs_chirp_fallback_checker::type_id::create("chirp_checker");
    chirp_checker.mac_if = env.usb_20_mac_if;
    chirp_checker.expected_k = raw_k ? 1 : kj_pairs;
    chirp_checker.expected_j = kj_pairs;
    if (raw_k) begin
      fork
        begin
          wait (chirp_checker.dut_chirp_done);
          #(env.vip_cfg_builder.host_cfg.twtdch * 1ps + 10us);
          drive_line(svt_usb_physical_service::DRIVE_K);
          #(RAW_K_DURATION);
          drive_line(svt_usb_physical_service::DRIVE_OFF);
        end
      join_none
    end
    chirp_checker.check_reset("Power-on reset");
  endtask

  task run_phase(uvm_phase phase);
    // Sibling branches: env.wait_for_reset() ends in disable fork (IEEE 1800-2023
    // 9.6.3), which would kill a join_none child of this process.
    fork
      begin
        // Own objection: a missing DUT chirp must time out, not pass silently.
        phase.raise_objection(this);
        check_reset_chirp();
        phase.drop_objection(this);
      end
      begin
        // INIT ends with check_device_speed(), which requires FS in this FS bench.
        super.run_phase(phase);
      end
    join
  endtask
endclass
