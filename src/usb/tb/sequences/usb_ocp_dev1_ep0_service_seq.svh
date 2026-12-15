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

class usb_ocp_dev1_ep0_service_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_dev1_ep0_service_seq)
  localparam int unsigned PEER_SCHEDULE_PRIORITY = 99;
  logic [7:0] expected_configuration;
  bytes_t expected_descriptor;
  usb_ocp_peer_setup_retry_callback setup_retry;
  usb_ocp_scoreboard scoreboard;
  usb_ocp_dev1_ep0_service_seq replace_peer;
  svt_usb_transfer replacement_request;
  bit replacing_peer;
  bit replace_target_b;

  function new(string name = "usb_ocp_dev1_ep0_service_seq");
    super.new(name);
  endfunction

  // Native schedule_priority favors higher values; 99 remains within the
  // VIP's reasonable <100 constraint. Packet checks still require overlap.
  virtual function void ocp_configure_control_request(svt_usb_transfer tr, int device);
    tr.schedule_priority = PEER_SCHEDULE_PRIORITY;
    if (setup_retry != null && !replace_target_b) begin
      if (!setup_retry.configured) begin
        if (setup_retry.service != null && setup_retry.service.request_mode == "write") begin
          if (device != 2 ||
              tr.setup_data_bmrequesttype_dir != svt_usb_types::HOST_TO_DEVICE ||
              tr.setup_data_bmrequesttype_type != svt_usb_types::VENDOR ||
              tr.setup_data_bmrequesttype_recipient != svt_usb_types::BMREQ_DEVICE ||
              tr.setup_data_brequest != usb_ocp_peer_service_callback::VENDOR_WRITE_BREQUEST ||
              tr.setup_data_w_value != 0 || tr.setup_data_w_index != 0 ||
              tr.setup_data_w_length != 8)
            `uvm_fatal("OCP_SETUP_RETRY", "Write retry must target the selected peer vendor write")
        end else if (device != 2 || tr.setup_data_brequest != svt_usb_types::GET_CONFIGURATION) begin
          `uvm_fatal("OCP_SETUP_RETRY", "Retry must target the first peer GET_CONFIGURATION")
        end
        setup_retry.ocp_configure_retry(tr.device_address);
      end else if (!setup_retry.checked) begin
        // The next request is prepared only after the first native/payload check.
        setup_retry.ocp_check_retry();
      end
    end
  endfunction

  virtual task ocp_do_control_interleave(svt_usb_transfer tr, int device);
    svt_usb_protocol_service_abort_current_transfer_sequence abort_seq;
    bit pending_seen;
    if (!replacing_peer || device != 2) return;
    replace_peer = null;
    replacement_request = tr;
    tr.wait_for_control_transfer_stage(svt_usb_transfer::SETUP_STAGE,1);
    pending_seen = 0;
    fork
      begin
        fork
          begin
            wait (setup_retry.service.ack_eop_ps[0] != 0 &&
                  setup_retry.service.held_set_ps[0] != 0 &&
                  setup_retry.service.held_set_ps[1] != 0);
            pending_seen = 1;
          end
          begin #(ocp_cfg.control_transfer_timeout); end
        join_any
        disable fork;
      end
    join
    if (!pending_seen)
      `uvm_fatal("OCP_PEER_REPLACE", "DEV1 SETUP A was not observed pending before issuing SETUP B")
    // Reuse the native clean-abort sequence to abandon pending A, then issue B.
    abort_seq = svt_usb_protocol_service_abort_current_transfer_sequence::type_id::create("abort_seq");
    abort_seq.dev_add = tr.device_address;
    abort_seq.ep_number = 0;
    abort_seq.dir_seq = svt_usb_types::OUT;
    abort_seq.force_immd_abrt = 0;
    abort_seq.start(p_sequencer.prot_service_sequencer);
    `uvm_info("OCP_PEER_REPLACE",$sformatf(
      "Clean-aborted pending DEV1 SETUP A addr=%0d; issuing SETUP B (GET_DESCRIPTOR)",
      tr.device_address),UVM_NONE)
    replace_peer = usb_ocp_dev1_ep0_service_seq::type_id::create("replace_peer");
    replace_peer.ocp_cfg = ocp_cfg;
    replace_peer.observer = observer;
    replace_peer.expected_descriptor = expected_descriptor;
    replace_peer.replace_target_b = 1;
    replace_peer.start(p_sequencer);
  endtask

  virtual task ocp_wait_peer_completion(svt_usb_transfer tr, int device);
    if (tr == replacement_request) begin
      wait (replace_peer != null);
      wait (replace_peer.completed);
    end
  endtask

  virtual task ocp_wait_replaced_prefix(usb_ocp_event observed, output bytes_t prefix);
    if (scoreboard == null)
      `uvm_fatal("OCP_PEER_REPLACE", "Missing scoreboard for DEV1 replacement prefix check")
    wait (scoreboard.model.checked_replacement_valid[2]);
    if (scoreboard.model.checked_replacement_serial[2] != observed.transfer_serial)
      `uvm_fatal("OCP_PEER_REPLACE", "Checked DEV1 prefix belongs to another monitor completion")
    prefix = scoreboard.model.checked_replacement_bytes[2];
    scoreboard.model.checked_replacement_valid[2] = 0;
  endtask

  task ocp_do_check_device_descriptor();
    bytes_t data;
    bytes_t empty;
    ocp_do_check_control(2,8'h80,svt_usb_types::GET_DESCRIPTOR,16'h0100,0,18,empty,data);
    if (data.size() != expected_descriptor.size())
      `uvm_fatal("OCP_PEER", "Dev1 device descriptor length changed during OCP")
    foreach (data[i])
      if (data[i] !== expected_descriptor[i])
        `uvm_fatal("OCP_PEER", "Dev1 descriptor data changed or crossed device identity")
  endtask

  task body();
    bytes_t data;
    bytes_t empty;
    bytes_t write_data;
    bytes_t accepted;
    resolve_host_context(1);
    if (replace_target_b) begin
      ocp_do_check_device_descriptor();
      completed = 1;
      return;
    end
    if (setup_retry != null && setup_retry.service != null &&
        setup_retry.service.request_mode == "write") begin
      usb_ocp_peer_service_callback::ocp_prepare_write_payload(write_data);
      ocp_do_check_control(2,8'h40,usb_ocp_peer_service_callback::VENDOR_WRITE_BREQUEST,
                           16'h0000,16'h0000,16'h0008,write_data,data);
      ocp_do_check_device_descriptor();
      if (!setup_retry.checked)
        `uvm_fatal("OCP_SETUP_RETRY", "Peer write replay check did not execute")
    end else if (setup_retry != null && setup_retry.service != null &&
                 setup_retry.service.request_mode == "replace") begin
      if (scoreboard == null)
        `uvm_fatal("OCP_PEER_REPLACE", "Missing mandatory replacement checker")
      replacing_peer = 1;
      ocp_do_check_control(2,8'h80,svt_usb_types::GET_CONFIGURATION,
                           16'h0000,16'h0000,16'h0001,empty,accepted,1);
      replacing_peer = 0;
      if (accepted.size() != 0)
        `uvm_fatal("OCP_PEER_REPLACE", "Replaced DEV1 SETUP A unexpectedly accepted DATA bytes")
      setup_retry.ocp_check_retry();
      if (!setup_retry.checked)
        `uvm_fatal("OCP_PEER_REPLACE", "Peer replacement check did not execute")
    end else begin
      ocp_do_check_standard_controls(2,expected_configuration,expected_descriptor);
      if (setup_retry != null && !setup_retry.checked)
        `uvm_fatal("OCP_SETUP_RETRY", "Peer replay check did not execute")
    end
    completed = 1;
  endtask
endclass
