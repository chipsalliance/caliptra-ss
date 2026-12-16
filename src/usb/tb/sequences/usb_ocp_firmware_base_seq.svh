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

// Shared persistent MCU/SoC EP0 service. No host requests or recovery
// register operations are issued here. Standard EP0 mechanics follow
// usb_init_seq, without its bounded enumeration-request lifecycle.
class usb_ocp_firmware_base_seq extends usb_ocp_base_seq;
  `uvm_object_utils(usb_ocp_firmware_base_seq)
  typedef logic [7:0] bytes_t[$];
  int unsigned device = 1;
  usb_target_e csr_target;
  usb_target_e memory_target;
  logic [6:0] address_shadow;
  logic [7:0] configuration_shadow;
  logic [7:0] alternate_shadow;
  logic [31:0] command_shadow;
  int unsigned serviced;
  usb_ocp_peer_service_callback peer_service;
  localparam logic [31:0] SETUP_BUFFER = 'h100;
  localparam logic [31:0] OUT_BUFFER = 'h140;
  localparam logic [31:0] IN_BUFFER = 'h180;

  function new(string name = "usb_ocp_firmware_base_seq");
    super.new(name);
    serviced = 0;
  endfunction

  function logic [31:0] ocp_get_mask(string reg_name, string field_name);
    uvm_reg r;
    uvm_reg_field f;
    r = csr_block_for(csr_target).get_reg_by_name(reg_name);
    if (r == null) `uvm_fatal("OCP_FIRMWARE", "Missing device register")
    f = r.get_field_by_name(field_name);
    return ral_field_mask(f);
  endfunction

  task ocp_read_csr(string reg_name, output logic [31:0] value);
    time read_start_ps;
    if (peer_service != null) read_start_ps = usb_time_ps($realtime);
    read32(csr_target,csr_offset(csr_target,reg_name),value);
    if (peer_service != null && peer_service.ocp_service_active()) begin
      case (reg_name)
        "INTSTAT": peer_service.ocp_check_csr_sample(0,read_start_ps,
          (value & ocp_get_mask("INTSTAT","EP0OUT")) != 0);
        "DEVCMDSTAT": peer_service.ocp_check_csr_sample(1,read_start_ps,
          (value & ocp_get_mask("DEVCMDSTAT","SETUP")) != 0);
      endcase
    end
  endtask

  task ocp_write_csr(string reg_name, logic [31:0] value);
    int w1c_bit;
    w1c_bit = -1;
    if (peer_service != null) begin
      if (reg_name == "INTSTAT" && (value & ocp_get_mask("INTSTAT","EP0OUT")) !== 0)
        w1c_bit = 0;
      if (reg_name == "DEVCMDSTAT" && (value & ocp_get_mask("DEVCMDSTAT","SETUP")) !== 0)
        w1c_bit = 1;
      if (w1c_bit >= 0) peer_service.ocp_check_w1c_issue(w1c_bit);
    end
    write32(csr_target,csr_offset(csr_target,reg_name),value);
    if (w1c_bit >= 0) peer_service.ocp_check_w1c_completion(w1c_bit);
  endtask

  task ocp_write_command(logic [31:0] w1c = 0);
    logic [31:0] value;
    uvm_reg r;
    r = csr_block_for(csr_target).get_reg_by_name("DEVCMDSTAT");
    value = command_shadow | ral_field_value(r.get_field_by_name("DEV_ADDR"),address_shadow);
    ocp_write_csr("DEVCMDSTAT",value | w1c);
  endtask

  task ocp_initialize_ep0();
    write32(memory_target,endpoint_list_base(),
            endpoint_entry(1'b1,1'b0,8,OUT_BUFFER));
    write32(memory_target,endpoint_list_base()+4,
            endpoint_entry(1'b0,1'b0,0,SETUP_BUFFER));
    write32(memory_target,endpoint_list_base()+8,
            endpoint_entry(1'b0,1'b0,0,IN_BUFFER));
  endtask

  virtual task ocp_initialize_controller();
    logic [31:0] command;
    time deadline;
    time poll_interval;
    address_shadow = 0;
    configuration_shadow = 0;
    for (int offset = 0; offset < ocp_cfg.endpoint_list_bytes(); offset += 4)
      write32(memory_target,endpoint_list_base()+offset,0);
    ocp_initialize_ep0();
    ocp_write_csr("EPLISTSTART",endpoint_list_base());
    ocp_write_csr("DATABUFSTART",0);
    deadline = $time + ocp_cfg.vbus_timeout;
    poll_interval = ocp_cfg.service_poll;
    do begin
      if (ocp_cfg.stop_requested === 1'b1)
        `uvm_fatal("OCP_TEARDOWN", "Teardown before device VBUS preparation")
      if ($time >= deadline) `uvm_fatal("OCP_VBUS", "Device VBUS timeout")
      ocp_read_csr("DEVCMDSTAT",command);
      if ($time >= deadline) `uvm_fatal("OCP_VBUS", "Device VBUS timeout")
      if ((command & ocp_get_mask("DEVCMDSTAT","VBUS_DEBOUNCED")) != 0) break;
      ocp_wait_service_interval(poll_interval,deadline,"OCP_VBUS","Device VBUS timeout");
      poll_interval = ocp_get_next_idle_poll(poll_interval);
    end while (1);
    command_shadow = ocp_get_mask("DEVCMDSTAT","DEV_EN") |
                     ocp_get_mask("DEVCMDSTAT","DCON");
    ocp_write_csr("INTEN",ocp_get_mask("INTEN","DEV_INT_EN") | 3);
    ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","DEV_INT") | 3);
  endtask

  task ocp_send_ep0(bytes_t data);
    logic [31:0] word;
    if (data.size() > 64) `uvm_fatal("OCP_FIRMWARE", "Standard response exceeds EP0 buffer")
    for (int i = 0; i < data.size(); i += 4) begin
      word = 0;
      for (int j = 0; j < 4 && i+j < data.size(); j++)
        word[j*8+:8] = data[i+j];
      write32(memory_target,IN_BUFFER+i,word);
    end
    write32(memory_target,endpoint_list_base()+8,
            endpoint_entry(1'b1,1'b0,data.size(),IN_BUFFER));
    write32(memory_target,endpoint_list_base(),
            endpoint_entry(1'b1,1'b0,0,OUT_BUFFER));
  endtask

  virtual task ocp_do_check_owned_setup(logic [7:0] request_type,
      logic [7:0] request, logic [15:0] value, logic [15:0] index,
      logic [15:0] length, output bit handled);
    handled = 0;
  endtask

  // Program the vendor-write data stage with SRAM writes only. usb_dma does not
  // write back the EP0 OUT descriptor on SETUP receipt, so ACTIVE survives the
  // identical retry SETUP while DEVCMDSTAT.SETUP keeps EP0 NAKing.
  task ocp_configure_write_out_stage();
    // Keep EP0 IN disarmed until the OUT data stage is received and verified.
    write32(memory_target,endpoint_list_base()+8,
            endpoint_entry(1'b0,1'b0,0,IN_BUFFER));
    // Pre-fill OUT_BUFFER with a sentinel distinct from the expected payload.
    write32(memory_target,OUT_BUFFER,32'hdead_beef);
    write32(memory_target,OUT_BUFFER+4,32'hbeef_dead);
    write32(memory_target,endpoint_list_base(),
            endpoint_entry(1'b1,1'b0,8,OUT_BUFFER));
    peer_service.ocp_record_write_out_arm();
  endtask

  task ocp_service_peer_vendor_write();
    logic [31:0] command;
    logic [31:0] interrupts;
    logic [31:0] out_entry_word;
    logic [31:0] out_word0, out_word1;
    logic [31:0] setup_word0, setup_word1;
    usb_ep_entry_t out_entry;
    time deadline;
    if (device != 2 || peer_service == null || peer_service.request_mode != "write" ||
        peer_service.write_out_sram_checked)
      `uvm_fatal("OCP_PEER_WRITE", "Unexpected DEV1 vendor control write service")
    ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","EP0IN"));
    // Re-arming would move the arm timestamp after the first data-stage OUT.
    if (peer_service.write_out_armed_ps == 0) ocp_configure_write_out_stage();
    // Keep SETUP pending until an armed OUT/DATA1 is NAKed; a later PING NAK
    // alone does not show that SETUP gating rejected data (USB 2.0 8.5.1.1).
    deadline = $time + ocp_cfg.control_transfer_timeout;
    do begin
      if (ocp_cfg.stop_requested === 1'b1)
        `uvm_fatal("OCP_PEER_WRITE", "Teardown while waiting for an armed DEV1 EP0 OUT/DATA1 NAK")
      if ($time >= deadline)
        `uvm_fatal("OCP_PEER_WRITE", "No DEV1 OUT/DATA1 NAK after EP0 OUT arm and before SETUP W1C")
      if (peer_service.write_armed_out_naks != 0) break;
      #100ns;
    end while (1);
    ocp_write_command(ocp_get_mask("DEVCMDSTAT","SETUP"));
    deadline = $time + ocp_cfg.control_transfer_timeout;
    do begin
      if (ocp_cfg.stop_requested === 1'b1)
        `uvm_fatal("OCP_PEER_WRITE", "Teardown during DEV1 vendor write OUT stage")
      if ($time >= deadline)
        `uvm_fatal("OCP_PEER_WRITE", "DEV1 vendor write OUT data stage timeout")
      ocp_read_csr("DEVCMDSTAT",command);
      if ((command & (ocp_get_mask("DEVCMDSTAT","DRES_C") |
                      ocp_get_mask("DEVCMDSTAT","SETUP"))) != 0)
        `uvm_fatal("OCP_PEER_WRITE", "Unexpected reset or SETUP during DEV1 vendor write OUT stage")
      ocp_read_csr("INTSTAT",interrupts);
      read32(memory_target,endpoint_list_base(),out_entry_word);
      out_entry = usb_ep_entry_t'(out_entry_word);
      if ((interrupts & ocp_get_mask("INTSTAT","EP0OUT")) != 0 &&
          out_entry.active === 1'b0) begin
        if (out_entry.nbytes !== 0 || out_entry.stall !== 1'b0)
          `uvm_fatal("OCP_PEER_WRITE",$sformatf(
            "DEV1 EP0 OUT writeback incomplete: %s",describe_entry(out_entry)))
        ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","EP0OUT"));
        break;
      end
      #100ns;
    end while (1);
    read32(memory_target,OUT_BUFFER,out_word0);
    read32(memory_target,OUT_BUFFER+4,out_word1);
    peer_service.ocp_check_write_out_words(out_word0,out_word1);
    read32(memory_target,SETUP_BUFFER,setup_word0);
    read32(memory_target,SETUP_BUFFER+4,setup_word1);
    peer_service.ocp_check_write_post_setup_words(setup_word0,setup_word1);
    write32(memory_target,endpoint_list_base()+8,
            endpoint_entry(1'b1,1'b0,0,IN_BUFFER));
    serviced++;
  endtask

  task ocp_service_setup();
    usb_ocp_base_epn_profile profile;
    logic [31:0] word0;
    logic [31:0] word1;
    logic [7:0] request_type;
    logic [7:0] request;
    logic [15:0] value;
    logic [15:0] index;
    logic [15:0] length;
    bytes_t data;
    bit handled;
    read32(memory_target,SETUP_BUFFER,word0);
    read32(memory_target,SETUP_BUFFER+4,word1);
    if (peer_service != null && peer_service.ocp_service_active())
      peer_service.ocp_check_setup_words(word0,word1);
    request_type = word0[7:0];
    request = word0[15:8];
    value = word0[31:16];
    index = word1[15:0];
    length = word1[31:16];
    // OCP requests belong solely to hardware. In particular do not clear
    // SETUP, arm a response, or consume endpoint SRAM on its behalf.
    if (device == 1 && request_type inside {8'h21,8'ha1}) return;
    ocp_do_check_owned_setup(request_type,request,value,index,length,handled);
    if (handled) return;
    if (device == 2 && peer_service != null && peer_service.request_mode == "write" &&
        request_type === 8'h40 &&
        request === usb_ocp_peer_service_callback::VENDOR_WRITE_BREQUEST &&
        value === 16'h0000 && index === 16'h0000 && length === 16'h0008) begin
      ocp_service_peer_vendor_write();
      return;
    end
    profile = ocp_cfg.ocp_get_epn_profile(device);
    ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","EP0IN"));
    case (request)
      6: begin
        if (request_type !== 8'h80)
          `uvm_fatal("OCP_FIRMWARE", "Unexpected descriptor request type")
        if (profile != null)
          data = profile.ocp_prepare_descriptor(device,value);
        else
          data = usb_ocp_base_descriptors::ocp_prepare_descriptor(device,value);
        if (data.size() == 0) `uvm_fatal("OCP_FIRMWARE", "Unsupported descriptor")
        while (data.size() > length) void'(data.pop_back());
        command_shadow |= ocp_get_mask("DEVCMDSTAT","INTONNAK_CO");
        command_shadow &= ~ocp_get_mask("DEVCMDSTAT","INTONNAK_CI");
      end
      0: begin
        if (request_type !== 8'h80 || length !== 2 || value !== 0 || index !== 0)
          `uvm_fatal("OCP_FIRMWARE", "Malformed GET_STATUS")
        data = '{0,0};
      end
      5: begin
        if (request_type !== 0 || length !== 0 || index !== 0 ||
            value == 0 || value > 127)
          `uvm_fatal("OCP_FIRMWARE", "Malformed SET_ADDRESS")
      end
      8: begin
        if (request_type !== 8'h80 || length !== 1 || value !== 0 || index !== 0)
          `uvm_fatal("OCP_FIRMWARE", "Malformed GET_CONFIGURATION")
        data = '{configuration_shadow};
      end
      9: begin
        if (request_type !== 0 || length !== 0 || index !== 0 || value > 1)
          `uvm_fatal("OCP_FIRMWARE", "Malformed SET_CONFIGURATION")
        configuration_shadow = value[7:0];
        if (profile != null) begin
          alternate_shadow = 0;
          ocp_cfg.epn_enabled[device-1] = (value == 1 &&
            profile.transfer_type != USB_TRANSFER_TYPE_ISOCHRONOUS);
        end
      end
      svt_usb_types::GET_INTERFACE,svt_usb_types::SET_INTERFACE: begin
        if (profile == null ||
            configuration_shadow !== 1 || index !== 1)
          `uvm_fatal("OCP_EPN_INTERFACE", "Unsupported/unconfigured firmware interface")
        if (request == svt_usb_types::GET_INTERFACE) begin
          if (request_type !== 8'h81 || value !== 0 || length !== 1)
            `uvm_fatal("OCP_EPN_INTERFACE", "Malformed GET_INTERFACE")
          data = '{alternate_shadow};
        end else begin
          if (request_type !== 8'h01 || length !== 0 || value > 1 ||
              (value == 1 &&
               profile.transfer_type != USB_TRANSFER_TYPE_ISOCHRONOUS))
            `uvm_fatal("OCP_EPN_INTERFACE", "Unadvertised SET_INTERFACE")
          alternate_shadow = value[7:0];
          ocp_cfg.epn_enabled[device-1] = (value == 1 ||
            profile.transfer_type != USB_TRANSFER_TYPE_ISOCHRONOUS);
        end
      end
      default: `uvm_fatal("OCP_FIRMWARE", "Unimplemented standard request in bringup")
    endcase
    ocp_send_ep0(data);
    if (request == 5) address_shadow = value[6:0];
    // Address is programmed with an armed status IN, as in usb_init_seq.
    // W1C bits are explicit, not copied from a read of DEVCMDSTAT.
    ocp_write_command(ocp_get_mask("DEVCMDSTAT","SETUP"));
    serviced++;
  endtask

  virtual task ocp_connect_upstream();
  endtask

  // Called only after the owner's actual DEVCMDSTAT frontdoor detected DRES_C.
  virtual task ocp_do_check_reset_indication(logic [31:0] command);
  endtask

  virtual task body();
    usb_ocp_base_epn_service_seq epn_service;
    usb_ocp_base_epn_profile profile;
    profile = ocp_cfg.ocp_get_epn_profile(device);
    if (profile == null) begin
      ocp_do_standard_service();
      return;
    end
    epn_service = usb_ocp_base_epn_service_seq::type_id::create("epn_service");
    epn_service.profile = profile;
    epn_service.device = device;
    fork
      ocp_do_standard_service();
      epn_service.start(p_sequencer,this);
    join
    if (!epn_service.completed)
      `uvm_fatal("OCP_EPN_SERVICE", "Owned endpoint service returned incomplete")
  endtask

  // Prepare the owned controller, start service, then connect internal/upstream links.
  task ocp_do_standard_service();
    time deadline;
    process service_process;
    if (!(device inside {1,2})) `uvm_fatal("OCP_FIRMWARE", "Invalid device ownership")
    csr_target = (device == 1) ? USB_DEV0_CSR : USB_DEV1_CSR;
    memory_target = (device == 1) ? USB_DEV0_SRAM : USB_DEV1_SRAM;
    if (device == 2) peer_service = ocp_cfg.peer_service;
    ocp_initialize_controller();
    deadline = $time + ocp_cfg.actor_timeout;
    service_process = null;
    fork
      begin
        wait (service_process != null);
        ocp_write_command();
        // Retain the hub's internal-controller preparation barrier, now serviced.
        ocp_cfg.prepared[device-1] = 1;
        ocp_connect_upstream();
        `uvm_info("OCP_FIRMWARE", $sformatf("Device%0d connected with persistent reset/EP0 service active",device), UVM_LOW)
      end
      begin
        service_process = process::self();
        `uvm_info("OCP_FIRMWARE", $sformatf("Device%0d memory/interrupts prepared; reset/EP0 service starting before connection",device), UVM_LOW)
        ocp_service_standard_requests(deadline);
      end
    join
  endtask

  // Service real reset/SETUP indications until teardown under the original actor deadline.
  task ocp_service_standard_requests(time deadline);
    logic [31:0] command;
    logic [31:0] interrupts;
    logic reset_was_set;
    logic reset_is_set;
    logic progress;
    logic ep0out;
    logic [31:0] pending_word0, pending_word1;
    int unsigned serviced_before;
    time poll_interval;
    time poll_start_ps;
    poll_interval = ocp_cfg.service_poll;
    reset_was_set = 0;
    while (!ocp_cfg.stop_requested) begin
      if ($time >= deadline) `uvm_fatal("OCP_FIRMWARE", "Persistent service exceeded lifecycle bound")
      progress = 0;
      serviced_before = serviced;
      if (peer_service != null) begin
        poll_start_ps = usb_time_ps($realtime);
        peer_service.ocp_check_service_bound();
        // Sample pending SETUP before the clean retry without clearing it.
        // A replacement with identical bytes is invisible to the SRAM
        // content checks; verify write suppression separately in the waves.
        if (peer_service.wire_state == usb_ocp_peer_service_callback::WAIT_SILENCE &&
            !peer_service.badcrc_pending_sram_checked &&
            poll_start_ps >= peer_service.data_eop_ps[1] + usb_time_ps(1us)) begin
          read32(memory_target,SETUP_BUFFER,pending_word0);
          read32(memory_target,SETUP_BUFFER+4,pending_word1);
          peer_service.ocp_check_setup_words(pending_word0,pending_word1,1);
        end
      end
      ocp_read_csr("DEVCMDSTAT",command);
      reset_is_set = ((command & ocp_get_mask("DEVCMDSTAT","DRES_C")) != 0);
      if (reset_is_set) begin
        progress = (reset_was_set === 1'b0);
        ocp_do_check_reset_indication(command);
        address_shadow = 0;
        configuration_shadow = 0;
        alternate_shadow = 0;
        if (ocp_cfg.ocp_get_epn_profile(device) != null)
          ocp_cfg.epn_enabled[device-1] = 0;
        ocp_write_command(ocp_get_mask("DEVCMDSTAT","DRES_C"));
        ocp_initialize_ep0();
      end
      reset_was_set = reset_is_set;
      ocp_read_csr("INTSTAT",interrupts);
      if ((interrupts & ocp_get_mask("INTSTAT","DEV_INT")) != 0)
        ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","DEV_INT"));
      ep0out = (interrupts & ocp_get_mask("INTSTAT","EP0OUT")) != 0;
      // Arm the vendor-write data stage before the first data-stage OUT, while
      // the selected SETUP is held, so that OUT/DATA1 meets an armed endpoint.
      if (peer_service != null &&
          peer_service.ocp_check_write_prearm_ready((command & ocp_get_mask("DEVCMDSTAT","SETUP")) != 0))
        ocp_configure_write_out_stage();
      if (peer_service != null && peer_service.ocp_hold_enabled() && peer_service.ocp_service_active())
        ep0out = peer_service.ocp_check_hold_dispatch(poll_start_ps,
          (command & ocp_get_mask("DEVCMDSTAT","SETUP")) != 0,ep0out);
      if (ep0out) begin
        ocp_write_csr("INTSTAT",ocp_get_mask("INTSTAT","EP0OUT"));
        ocp_read_csr("DEVCMDSTAT",command);
        if ((command & ocp_get_mask("DEVCMDSTAT","SETUP")) != 0) ocp_service_setup();
      end
      // A serviced software-owned request or a new reset indication is work.
      // Sticky EP0IN/DEV_INT, NAK interrupts, and hardware-owned OCP traffic
      // must not keep an otherwise idle firmware actor at the fast interval.
      if (progress || serviced != serviced_before) poll_interval = ocp_cfg.service_poll;
      // Paired modes poll DEV1 CSRs back-to-back after SET_CONFIGURATION.
      // Fast service is dispatched by the public bits, not by a link wake.
      if (peer_service != null && configuration_shadow === 8'd1 && !peer_service.service_done)
        continue;
      ocp_wait_service_interval(poll_interval,deadline,"OCP_FIRMWARE",
                                "Persistent service exceeded lifecycle bound");
      poll_interval = ocp_get_next_idle_poll(poll_interval);
    end
    if (serviced == 0 || configuration_shadow !== 1)
      `uvm_fatal("OCP_FIRMWARE", "Persistent actor stopped without enumeration")
    completed = 1;
    ocp_cfg.actor_finished[(device == 1) ? 1 : 3] = 1;
    `uvm_info("OCP_FIRMWARE", $sformatf("Device%0d persistent service stopped after enumeration: SETUPs=%0d configuration=%0d",
      device,serviced,configuration_shadow), UVM_LOW)
  endtask
endclass
