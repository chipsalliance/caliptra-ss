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

// Sends one LPM transaction that the DUT must refuse with STALL and records the
// first handshake the host receives for it. The link stays in L0.
class usb_lpm_refused_token_host_seq extends usb_host_resume_host_seq;
  `uvm_object_utils(usb_lpm_refused_token_host_seq)

  bit [3:0] lpm_blinkstate = 4'h1;
  bit lpm_bremotewake = 1'b0;
  time handshake_timeout = 20us;
  // "ACK", "NYET", "STALL" or "NONE" when no handshake arrived.
  string observed_handshake;

  function new(string name = "usb_lpm_refused_token_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_LPM_REFUSED_TOKEN";
  endfunction

  virtual task body();
    svt_usb_protocol_service_usb_20_lpm_sequence lpm_sequence;
    process watcher;

    completed = 1'b0;
    observed_handshake = "NONE";
    resolve_host_context(1'b1);
    fork
      begin
        uvm_object observed_object;
        svt_usb_packet packet;
        watcher = process::self();
        forever begin
          host_agent.prot.NOTIFY_20_HOST_RX_PACKET.wait_trigger_data(observed_object);
          if (!$cast(packet, observed_object) || packet == null) begin
            `uvm_fatal(report_id(), "Native RX notification did not contain a USB packet")
          end
          case (packet.get_pid_name_val())
            svt_usb_packet::ACK: begin
              observed_handshake = "ACK";
            end
            svt_usb_packet::NYET: begin
              observed_handshake = "NYET";
            end
            svt_usb_packet::STALL: begin
              observed_handshake = "STALL";
            end
            default: begin
            end
          endcase
          if (observed_handshake != "NONE") begin
            break;
          end
        end
      end
    join_none
    wait (watcher != null);
    `uvm_info(report_id(), $sformatf("Sending LPM: address=%0d HIRD=%0d bLinkState=%0d bRemoteWake=%0b",
      device_address, lpm_hird, lpm_blinkstate, lpm_bremotewake), UVM_LOW)
    lpm_sequence = svt_usb_protocol_service_usb_20_lpm_sequence::type_id::create("lpm_sequence");
    lpm_sequence.blinkstate = lpm_blinkstate;
    lpm_sequence.dev_address = device_address;
    lpm_sequence.lpm_hird = lpm_hird;
    lpm_sequence.lpm_bremotewake = lpm_bremotewake;
    run_native_service(lpm_sequence, p_sequencer.prot_service_sequencer);
    fork begin
      fork
        wait (observed_handshake != "NONE");
        #(handshake_timeout);
      join_any
      disable fork;
    end join
    if (watcher.status() != process::FINISHED) begin
      watcher.kill();
    end
    completed = 1'b1;
    `uvm_info(report_id(), $sformatf("LPM handshake observed: %s", observed_handshake), UVM_LOW)
  endtask
endclass
