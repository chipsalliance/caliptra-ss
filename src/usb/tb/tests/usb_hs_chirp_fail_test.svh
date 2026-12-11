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
// USB 2.0 7.1.7.5 step 8b: an HS-capable host answers the DUT chirp K with fewer
// than the three Chirp K-J pairs the device needs. The DUT must time out (TWTFS)
// in its HS detection handshake, revert to FS before reset ends, and then pass
// the normal FS INIT enumeration and speed check.
//   +usb_chirp_kj_pairs=N  native host K-J pairs, 0..2 (usb_base_test)
//   +usb_chirp_raw_k       with N=0, drive one native physical-service K instead,
//                          so the DUT sees a Chirp K but never a Chirp J
class usb_hs_chirp_fail_test extends usb_init_test;
  `uvm_component_utils(usb_hs_chirp_fail_test)

  // UTMI 1.05 Table 1 LineState encoding.
  localparam logic [1:0] LINESTATE_J = 2'b01;
  localparam logic [1:0] LINESTATE_K = 2'b10;
  // Host chirps end tens of us after the DUT chirp; the 1500 us reset hides FS
  // traffic, so this window sees only reset signaling.
  localparam time CHIRP_OBSERVE_WINDOW = 500us;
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

  // Prove the stimulus: the DUT drove its Chirp K, then the bus carried exactly
  // the requested host chirp. The raw K starts after the host's own TWTDCH.
  task check_reset_chirp();
    int unsigned k_count;
    int unsigned j_count;
    logic [1:0] previous;

    wait (env.usb_20_mac_if.utmi_dut_mac_if.TXValid === 1'b1);
    wait (env.usb_20_mac_if.utmi_dut_mac_if.TXValid === 1'b0);
    `uvm_info("USB_CHIRP", $sformatf("DUT Chirp K ended; expecting %0d host Chirp K-J pairs raw_k=%0b", kj_pairs, raw_k), UVM_LOW)
    if (raw_k) begin
      fork
        begin
          #(env.vip_cfg_builder.host_cfg.twtdch * 1ps + 10us);
          drive_line(svt_usb_physical_service::DRIVE_K);
          #(RAW_K_DURATION);
          drive_line(svt_usb_physical_service::DRIVE_OFF);
        end
      join_none
    end
    fork
      begin
        fork
          begin
            forever begin
              @(env.usb_20_mac_if.utmi_dut_mac_if.LineState);
              previous = env.usb_20_mac_if.utmi_dut_mac_if.LineState;
              if (previous === LINESTATE_K) begin
                k_count++;
              end else if (previous === LINESTATE_J) begin
                j_count++;
              end
            end
          end
          begin
            #(CHIRP_OBSERVE_WINDOW);
          end
        join_any
        disable fork;
      end
    join
    if (k_count != (raw_k ? 1 : kj_pairs) || j_count != kj_pairs) begin
      `uvm_fatal("USB_CHIRP", $sformatf("Reset chirp mismatch: K=%0d J=%0d, expected K=%0d J=%0d",
        k_count, j_count, raw_k ? 1 : kj_pairs, kj_pairs))
    end
    `uvm_info("USB_CHIRP", $sformatf("Reset chirp verified: host K=%0d J=%0d", k_count, j_count), UVM_LOW)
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
