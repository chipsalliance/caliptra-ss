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

// Enumerate the hub and both children with persistent EP0 services, then run
// concurrently: the DEV0 endpoint sweep, the DEV1 endpoint sweep, and the hub
// status-change endpoint halt sequence. Each controller's lane count is random.
class usb_ep_index_sweep_seq extends usb_hub_init_seq;
  `uvm_object_utils(usb_ep_index_sweep_seq)

  localparam logic [7:0] HUB_STATUS_ENDPOINT = 8'h81;

  time scenario_timeout = 1s;
  time lane_timeout = 2ms;

  function new(string name = "usb_ep_index_sweep_seq");
    super.new(name);
  endfunction

  // USB 2.0 9.4.5/11.12.3: halt and recover the hub status-change endpoint while
  // the children carry traffic. The halted endpoint must answer STALL.
  task run_hub_thread(usb_ep_sweep_host_seq host);
    byte unsigned bitmap[$];
    bit [6:0] hub_address;
    bit halted;

    hub_address = p_sequencer.cfg.device_address;
    host.set_endpoint_halt(0, hub_address, HUB_STATUS_ENDPOINT, 1'b1, "HUB_EP1_SET_HALT");
    host.endpoint_halted(0, hub_address, HUB_STATUS_ENDPOINT, "HUB_EP1_STATUS_HALTED", halted);
    if (halted !== 1'b1) begin
      `uvm_fatal("USB_EP_SWEEP", "Hub EP1 IN GET_STATUS did not report Halt")
    end
    host.hub_status_poll(hub_address, 1'b1, "HUB_EP1_STALL", bitmap);
    host.reset_host_endpoint(hub_address, 1, USB_DIRECTION_IN);
    host.set_endpoint_halt(0, hub_address, HUB_STATUS_ENDPOINT, 1'b0, "HUB_EP1_CLEAR_HALT");
    host.endpoint_halted(0, hub_address, HUB_STATUS_ENDPOINT, "HUB_EP1_STATUS_CLEAR", halted);
    if (halted !== 1'b0) begin
      `uvm_fatal("USB_EP_SWEEP", "Hub EP1 IN GET_STATUS still reports Halt")
    end
    `uvm_info("USB_EP_SWEEP", "Hub EP1 IN halt and recovery complete", UVM_LOW)
  endtask

  // After the sweep traffic: stop the host service, re-admit one child, then
  // stop the persistent EP0 services and wait for their final INIT checks.
  task finish_scenario(usb_ep_sweep_host_seq host, uvm_event stop);
    int unsigned readmit;

    host.stop.trigger();

    // Re-admit one child after the sweep. Its port reset raises C_PORT_RESET, so the
    // status-change poll returns data and the hub retires the toggle reset left by
    // the hub thread's ClearFeature(ENDPOINT_HALT).
    readmit = $urandom_range(0, 1);
    `uvm_info("USB_EP_SWEEP", $sformatf("Re-admitting DEV%0d after the sweep", readmit), UVM_LOW)
    controller_initializers[readmit].run_host_scenario();
    if (!controller_initializers[readmit].host_scenario_completed) begin
      `uvm_fatal("USB_EP_SWEEP", $sformatf("DEV%0d re-admission did not complete", readmit))
    end

    // Each persistent controller service runs its final INIT checks after stop.
    stop.trigger();
    fork
      begin
        fork
          wait (controller_initializers[0].completed && controller_initializers[1].completed);
          #(lane_timeout);
        join_any
        disable fork;
      end
    join
    if (!controller_initializers[0].completed || !controller_initializers[1].completed) begin
      `uvm_fatal("USB_EP_SWEEP", "Persistent controller services did not retire after stop")
    end
  endtask

  virtual task body();
    usb_ep_sweep_host_seq host;
    usb_ep_sweep_dev_seq workers[2];
    uvm_event stop;
    uvm_barrier phase_barrier;

    stop = new("ep_sweep_services_stop");
    // The two workers and the hub/scenario thread meet at each phase.
    phase_barrier = new("ep_sweep_sync", 3);
    for (int unsigned index = 0; index < 2; index++) begin
      controller_initializers[index] = usb_init_seq::type_id::create($sformatf("dev%0d_service", index), null, get_full_name());
      controller_initializers[index].device_index = index;
      controller_initializers[index].copy_fixture_configuration(this);
      controller_initializers[index].service_stop = stop;
      controller_initializers[index].persistent_service_timeout = scenario_timeout;
    end
    super.body();
    completed = 1'b0;

    host = usb_ep_sweep_host_seq::type_id::create("ep_sweep_host");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = get_endpoint(0, USB_DIRECTION_OUT);
    host.transfer_timeout = lane_timeout;
    fork
      host.start(p_sequencer.host_sequencer, this);
    join_none
    host.ready.wait_on();

    for (int unsigned index = 0; index < 2; index++) begin
      workers[index] = usb_ep_sweep_dev_seq::type_id::create($sformatf("dev%0d_sweep", index), null, get_full_name());
      workers[index].device_index = index;
      workers[index].host = host;
      workers[index].slot = p_sequencer.cfg.init_device_anchor(index);
      workers[index].address = p_sequencer.cfg.init_device_address(index);
      workers[index].max_lanes = $urandom_range(2, 8);
      workers[index].lane_timeout = lane_timeout;
      workers[index].phase_barrier = phase_barrier;
    end
    `uvm_info("USB_EP_SWEEP", $sformatf("Starting concurrent sweep: DEV0 lanes=%0d DEV1 lanes=%0d plus hub EP1 IN",
      workers[0].max_lanes, workers[1].max_lanes), UVM_LOW)
    fork
      workers[0].start(p_sequencer, this);
      workers[1].start(p_sequencer, this);
      begin
        run_hub_thread(host);
        // Phase 1: every lane and the hub thread have ended; the workers check
        // all endpoints. Phase 2: those checks are done.
        phase_barrier.wait_for();
        phase_barrier.wait_for();
        finish_scenario(host, stop);
        // Phase 3: the workers check all endpoints again at shutdown.
        phase_barrier.wait_for();
      end
    join
    completed = workers[0].completed && workers[1].completed;
    if (!completed) begin
      `uvm_fatal("USB_EP_SWEEP", "Endpoint sweep returned incomplete")
    end
    `uvm_info("USB_EP_SWEEP", "Concurrent endpoint-index sweep complete on DEV0, DEV1 and hub EP1 IN", UVM_LOW)
  endtask
endclass
