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

`ifndef CALIPTRA_SS_USB_OCP_SETUP_INCOMPLETE_PACKET_TEST_SVH
`define CALIPTRA_SS_USB_OCP_SETUP_INCOMPLETE_PACKET_TEST_SVH
class caliptra_ss_usb_ocp_setup_incomplete_packet_test
    extends caliptra_ss_usb_ocp_setup_supersession_test;
    `uvm_component_utils(caliptra_ss_usb_ocp_setup_incomplete_packet_test)
    caliptra_ss_usb_setup_incomplete_context observation;
    caliptra_ss_usb_setup_incomplete_protocol_callback incomplete_protocol_cb;
    caliptra_ss_usb_setup_incomplete_link_callback incomplete_link_cb;
    caliptra_ss_usb_setup_incomplete_physical_callback incomplete_physical_cb;
    caliptra_ss_usb_setup_incomplete_protocol incomplete_protocol;
    logic physical_attached = 0;

    function new(string name = "caliptra_ss_usb_ocp_setup_incomplete_packet_test",
                 uvm_component parent = null);
        super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
        svt_usb_protocol::type_id::set_inst_override(
            caliptra_ss_usb_setup_incomplete_protocol::get_type(),
            {get_full_name(), ".env.host_agent.prot"});
        super.build_phase(phase);
        mixed_checker.mode = "INCOMPLETE_PACKET";
        observation = caliptra_ss_usb_setup_incomplete_context::type_id::create("observation");
        incomplete_protocol_cb =
            caliptra_ss_usb_setup_incomplete_protocol_callback::type_id::create("incomplete_protocol_cb");
        incomplete_link_cb =
            caliptra_ss_usb_setup_incomplete_link_callback::type_id::create("incomplete_link_cb");
        incomplete_physical_cb =
            caliptra_ss_usb_setup_incomplete_physical_callback::type_id::create("incomplete_physical_cb");
        incomplete_protocol_cb.observation = observation;
        incomplete_link_cb.observation = observation;
        incomplete_physical_cb.observation = observation;
        uvm_config_db#(caliptra_ss_usb_setup_incomplete_context)::set(
            null, "*", "usb_setup_incomplete_context", observation);
        uvm_config_db#(bit)::set(null, "", "usb_setup_incomplete_stimulus_completed", 0);
        uvm_config_db#(uvm_object_wrapper)::set(this,
            "env.host_agent.virt_sequencer.main_phase", "default_sequence",
            caliptra_ss_usb_ocp_setup_incomplete_packet_sequence::type_id::get());
    endfunction

    virtual task run_phase(uvm_phase phase);
        // Report once on entry to run, before inherited initialization.
        // An elaboration-phase error prevents stimulus via UVM BUILDERR.
        // Public callbacks cannot certify DUT-facing RxActive/EOP.
        `uvm_error("SETUP_INCOMPLETE_UTMI_GAP",
            "DUT-facing missing-termination is not self-checking with these public callbacks; no coverage credit, even after historical waveform qualification")
        super.run_phase(phase);
    endtask

    virtual function void connect_phase(uvm_phase phase);
        super.connect_phase(phase);
        if (!$cast(incomplete_protocol, env.host_agent.prot))
            `uvm_fatal("SETUP_INCOMPLETE_BIND", "Bound native terminal-hook override missing")
        incomplete_protocol.observation = observation;
        uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::add(
            env.host_agent.prot, incomplete_protocol_cb);
        uvm_callbacks#(svt_usb_link, svt_usb_link_callback)::add(
            env.host_agent.link, incomplete_link_cb);
        // env uses a local HOST PHY and a remote device UTMI PHY. This is
        // completed local TX evidence only; do not attach indiscriminately to
        // remote_phys or claim that this callback is the DUT receive boundary.
        if (env.host_agent.phys == null)
            `uvm_error("SETUP_INCOMPLETE_PROGRESS", "Local host PHY unavailable; active trigger cannot qualify")
        else begin
            uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::add(
                env.host_agent.phys, incomplete_physical_cb);
            physical_attached = 1;
            `uvm_info("SETUP_INCOMPLETE_TOPOLOGY", $sformatf(
                "link=%s localTX=%s; DUT-facing remote UTMI requires separate qualification",
                env.host_agent.link.get_full_name(), env.host_agent.phys.get_full_name()), UVM_NONE)
        end
    endfunction

    virtual function void check_phase(uvm_phase phase);
        bit completed;
        super.check_phase(phase);
        if (!uvm_config_db#(bit)::get(null, "", "usb_setup_incomplete_stimulus_completed", completed) ||
            (completed !== 1'b1) || observation.armed)
            `uvm_error("SETUP_INCOMPLETE_INVENTORY",
                "Both bounded candidates/dispatches/valid recoveries did not retire; no incomplete-packet coverage")
    endfunction

    virtual function void final_phase(uvm_phase phase);
        observation.armed = 0;
        uvm_callbacks#(svt_usb_protocol, svt_usb_protocol_callbacks)::delete(
            env.host_agent.prot, incomplete_protocol_cb);
        uvm_callbacks#(svt_usb_link, svt_usb_link_callback)::delete(
            env.host_agent.link, incomplete_link_cb);
        if (physical_attached)
            uvm_callbacks#(svt_usb_physical, svt_usb_physical_callback)::delete(
                env.host_agent.phys, incomplete_physical_cb);
        if (incomplete_protocol != null) incomplete_protocol.observation = null;
        super.final_phase(phase);
    endfunction
endclass
`endif
