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
// Standard endpoint requests (USB 2.0 9.4.1, 9.4.5, 9.4.9) to one hub-topology
// anchor through the checked usb_init_host_seq control path:
//   ENDPOINT_GET_STATUS  GetStatus(endpoint), checks the Halt bit (Figure 9-6).
//   ENDPOINT_SET_HALT    SetFeature(ENDPOINT_HALT).
//   ENDPOINT_CLEAR_HALT  ClearFeature(ENDPOINT_HALT). The device must reset the
//                        endpoint data toggle to DATA0 (9.4.5). The SVT host's own
//                        view is then synchronized with the native
//                        USB_CLEAR_EP_HALT and USB_RESET_EP_SEQNUM protocol
//                        services, the same pair the SVT host_clear_ep_halt_seq
//                        and dev_reset_ep_seqnum_seq helpers issue.
// Only one control transfer is outstanding per instance, and the scenario
// never runs device traffic while one is in flight, so the inherited
// first-ended-event completion watch cannot pick up a peer completion.
// Hub port Set/ClearFeature requests use the same path.
class usb_dual_dev_request_host_seq extends usb_hub_init_host_seq;
  `uvm_object_utils(usb_dual_dev_request_host_seq)

  typedef enum {ENDPOINT_GET_STATUS, ENDPOINT_SET_HALT, ENDPOINT_CLEAR_HALT,
                HUB_PORT_SET_FEATURE, HUB_PORT_CLEAR_FEATURE, HUB_GET_PORT_STATUS} request_e;

  localparam bit [15:0] ENDPOINT_HALT_FEATURE = 16'h0000;

  request_e request;
  int unsigned target_anchor_index;
  bit [6:0] target_address;
  bit [7:0] endpoint_address;
  bit expected_halt;
  // Hub class port requests (USB 2.0 11.24.2.2 / 11.24.2.13, Table 11-17).
  bit [15:0] port_feature;
  bit [7:0] port_number;

  function new(string name = "usb_dual_dev_request_host_seq");
    super.new(name);
  endfunction

  virtual function string report_id();
    return "USB_DUAL_DEV_REQ";
  endfunction

  // Reset the SVT host's halt flag and data-toggle state for the endpoint.
  task synchronize_host_endpoint();
    svt_usb_protocol_service_clear_ep_halt_sequence clear_halt;
    svt_usb_protocol_service_reset_ep_seqnum_sequence reset_seqnum;
    svt_usb_types::ep_direction_enum ep_direction;

    ep_direction = endpoint_address[7] ? svt_usb_types::IN : svt_usb_types::OUT;
    clear_halt = svt_usb_protocol_service_clear_ep_halt_sequence::type_id::create("host_clear_ep_halt");
    if (!clear_halt.randomize() with {
          dev_add == local::target_address;
          ep_number == local::endpoint_address[3:0];
          dir_seq == ep_direction;
        }) begin
      `uvm_fatal(report_id(), "Unable to randomize the native clear-halt service")
    end
    clear_halt.start(p_sequencer.prot_service_sequencer);
    reset_seqnum = svt_usb_protocol_service_reset_ep_seqnum_sequence::type_id::create("host_reset_ep_seqnum");
    if (!reset_seqnum.randomize() with {
          dev_add == local::target_address;
          ep_number == local::endpoint_address[3:0];
          dir_seq == ep_direction;
        }) begin
      `uvm_fatal(report_id(), "Unable to randomize the native reset-seqnum service")
    end
    reset_seqnum.start(p_sequencer.prot_service_sequencer);
    `uvm_info(report_id(), $sformatf("Host endpoint state synchronized after ClearFeature(ENDPOINT_HALT): addr=%0d ep=0x%02h",
      target_address, endpoint_address), UVM_LOW)
  endtask

  virtual task body();
    byte unsigned expected[$];
    byte unsigned empty[$];
    string label;

    completed = 0;
    validated_transfer_count = 0;
    if (topology == null || !topology.hub_enabled || control_endpoint == null) begin
      `uvm_fatal(report_id(), "Endpoint requests require hub topology and the control endpoint")
    end
    device_anchor_index = target_anchor_index;
    control_transfer_timeout = topology.control_transfer_timeout;
    resolve_host_context(1);
    label = $sformatf("%s_ANCHOR%0d_EP%02h", request.name(), target_anchor_index, endpoint_address);
    case (request)
      ENDPOINT_GET_STATUS: begin
        expected = '{8'(expected_halt), 8'h00};
        hub_control(8'h82, 0, 0, {8'h00, endpoint_address}, 2, target_address, label, expected);
      end
      ENDPOINT_SET_HALT: begin
        hub_control(8'h02, 3, ENDPOINT_HALT_FEATURE, {8'h00, endpoint_address}, 0, target_address, label, empty);
      end
      ENDPOINT_CLEAR_HALT: begin
        hub_control(8'h02, 1, ENDPOINT_HALT_FEATURE, {8'h00, endpoint_address}, 0, target_address, label, empty);
        synchronize_host_endpoint();
      end
      HUB_PORT_SET_FEATURE, HUB_PORT_CLEAR_FEATURE: begin
        label = $sformatf("%s_PORT%0d_FEATURE%0d", request.name(), port_number, port_feature);
        hub_control(8'h23, request == HUB_PORT_SET_FEATURE ? 3 : 1, port_feature, {8'h00, port_number}, 0, target_address, label, empty);
      end
      // wPortStatus/wPortChange (USB 2.0 11.24.2.7) land in discovered_payload.
      HUB_GET_PORT_STATUS: begin
        get_port_status(port_number);
      end
      default: begin
        `uvm_fatal(report_id(), "Unknown endpoint request")
      end
    endcase
    completed = validated_transfer_count == 1;
    if (!completed) begin
      `uvm_fatal(report_id(), $sformatf("%s returned without one checked control transfer", label))
    end
  endtask
endclass
