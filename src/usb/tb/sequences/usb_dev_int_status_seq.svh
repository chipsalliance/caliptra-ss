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

// Enumerate the hub and both children with persistent EP0 services, run the
// DEV0 and DEV1 NAK-interrupt phases concurrently, stop the services, then run
// each controller's INTSETSTAT register phase.
class usb_dev_int_status_seq extends usb_hub_init_seq;
  `uvm_object_utils(usb_dev_int_status_seq)

  time scenario_timeout = 1s;
  time phase_timeout = 1ms;

  function new(string name = "usb_dev_int_status_seq");
    super.new(name);
  endfunction

  // Stop the host service and the persistent EP0 services, then wait for the
  // services' final INIT checks (including the EP0 interrupt drain).
  task stop_services(usb_ep_sweep_host_seq host, uvm_event stop);
    host.stop.trigger();
    stop.trigger();
    fork
      begin
        fork
          wait (controller_initializers[0].completed && controller_initializers[1].completed);
          #(phase_timeout);
        join_any
        disable fork;
      end
    join
    if (!controller_initializers[0].completed || !controller_initializers[1].completed) begin
      `uvm_fatal("USB_INT_STATUS", "Persistent controller services did not retire after stop")
    end
  endtask

  virtual task body();
    usb_dev_int_status_service_seq services[2];
    usb_dev_int_status_dev_seq workers[2];
    usb_ep_sweep_host_seq host;
    usb_toggle_recorder recorder;
    svt_usb_agent host_agent;
    uvm_event stop;
    uvm_barrier phase_barrier;

    stop = new("int_status_services_stop");
    // The two workers and the scenario thread meet at each phase.
    phase_barrier = new("int_status_phases", 3);
    for (int unsigned index = 0; index < 2; index++) begin
      services[index] = usb_dev_int_status_service_seq::type_id::create($sformatf("dev%0d_service", index), null, get_full_name());
      services[index].device_index = index;
      services[index].copy_fixture_configuration(this);
      services[index].service_stop = stop;
      services[index].persistent_service_timeout = scenario_timeout;
      controller_initializers[index] = services[index];
    end
    super.body();
    completed = 1'b0;

    if (!$cast(host_agent, p_sequencer.host_sequencer.get_parent()) || host_agent.link_mon == null) begin
      `uvm_fatal("USB_INT_STATUS", "The interrupt status scenario requires the SVT host agent link monitor")
    end
    recorder = usb_toggle_recorder::type_id::create("int_status_recorder");
    uvm_callbacks#(svt_usb_link_monitor)::add(host_agent.link_mon, recorder);

    host = usb_ep_sweep_host_seq::type_id::create("int_status_host");
    host.topology = p_sequencer.cfg;
    host.control_endpoint = get_endpoint(0, USB_DIRECTION_OUT);
    host.transfer_timeout = phase_timeout;
    fork
      host.start(p_sequencer.host_sequencer, this);
    join_none
    host.ready.wait_on();

    for (int unsigned index = 0; index < 2; index++) begin
      workers[index] = usb_dev_int_status_dev_seq::type_id::create($sformatf("dev%0d_int_status", index), null, get_full_name());
      workers[index].device_index = index;
      workers[index].host = host;
      workers[index].service = services[index];
      workers[index].recorder = recorder;
      workers[index].slot = p_sequencer.cfg.init_device_anchor(index);
      workers[index].address = p_sequencer.cfg.init_device_address(index);
      workers[index].phase_timeout = phase_timeout;
      workers[index].phase_barrier = phase_barrier;
    end
    `uvm_info("USB_INT_STATUS", "Starting concurrent DEV0/DEV1 NAK interrupt phases", UVM_LOW)
    fork
      workers[0].start(p_sequencer, this);
      workers[1].start(p_sequencer, this);
      begin
        // Phase 1: every NAK phase has ended. Phase 2: the services have stopped.
        phase_barrier.wait_for();
        stop_services(host, stop);
        phase_barrier.wait_for();
      end
    join
    uvm_callbacks#(svt_usb_link_monitor)::delete(host_agent.link_mon, recorder);
    completed = workers[0].completed && workers[1].completed;
    if (!completed) begin
      `uvm_fatal("USB_INT_STATUS", "Interrupt status scenario returned incomplete")
    end
    `uvm_info("USB_INT_STATUS", "Interrupt status read/write and NAK interrupt checks complete on DEV0 and DEV1", UVM_LOW)
  endtask
endclass
