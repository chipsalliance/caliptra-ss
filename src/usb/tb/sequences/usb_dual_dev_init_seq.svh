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
// Controller INIT plus the standard endpoint requests a device must support
// (USB 2.0 9.4.5 GetStatus, 9.4.1 ClearFeature, 9.4.9 SetFeature with
// ENDPOINT_HALT). Firmware programs the endpoint-list words as the
// Programmer's Guide 4.2.2/4.2.3 defines them:
//   - SetFeature(ENDPOINT_HALT): S = 1 on both buffer words (Active is 0).
//   - ClearFeature(ENDPOINT_HALT): S = 0 on both buffer words and TR = 1 with
//     TV = 0 on the word hardware reads next, the endpoint-halt-clear toggle
//     reset of Guide section 5 (USB 2.0 9.4.5: the toggle is reset to DATA0).
//   - GetStatus(endpoint): the data stage is armed with TR = 1 and TV = 1 on
//     the EP0 IN word. SETUP already leaves the toggle at one (USB 2.0 8.6.1,
//     Guide 4.2.2), so this only exercises the TR load path; it cannot detect
//     a lost TR. usb_hub_dual_dev_seq TOGGLE_EXPLICIT checks TR/TV on a
//     generic endpoint where the result is observable.
// Other requests keep the inherited usb_init_seq handling.
class usb_dual_dev_init_seq extends usb_init_seq;
  `uvm_object_utils(usb_dual_dev_init_seq)

  localparam byte unsigned ENDPOINT_RECIPIENT_OUT = 8'h02;
  localparam byte unsigned ENDPOINT_RECIPIENT_IN = 8'h82;
  localparam byte unsigned CLEAR_FEATURE_REQUEST = 8'h01;
  localparam byte unsigned SET_FEATURE_REQUEST = 8'h03;
  localparam byte unsigned GET_STATUS_REQUEST = 8'h00;
  localparam logic [15:0] ENDPOINT_HALT_FEATURE = 16'h0000;

  // Firmware view of the Halt feature, keyed by endpoint address byte.
  bit endpoint_halted[byte unsigned];
  int unsigned endpoint_requests_serviced;

  function new(string name = "usb_dual_dev_init_seq");
    super.new(name);
  endfunction

  // Resolve the endpoint named by wIndex (USB 2.0 Figure 9-2).
  function usb_endpoint_cfg request_endpoint(logic [15:0] index);
    if (index[6:4] != 0 || index[15:8] != 0 || index[3:0] == 0) begin
      `uvm_fatal("USB_DUAL_DEV_FW", $sformatf("DEV%0d endpoint request names an unsupported endpoint 0x%04h", device_index, index))
    end
    return get_endpoint(index[3:0], index[7] ? USB_DIRECTION_IN : USB_DIRECTION_OUT);
  endfunction

  // Buffer word hardware reads next: buffer 1 only when the endpoint is
  // double-buffered (EPBUFCFG) and EPINUSE selects it.
  task next_buffer(usb_endpoint_cfg endpoint, output int unsigned buffer_select);
    logic [31:0] buffer_config;
    logic [31:0] in_use;

    ral_read32("EPBUFCFG", p_sequencer.reg_model.combo.dev0_csr.EPBUFCFG, buffer_config);
    ral_read32("EPINUSE", p_sequencer.reg_model.combo.dev0_csr.EPINUSE, in_use);
    buffer_select = ((buffer_config & in_use & endpoint.csr_bit_mask()) != 0) ? 1 : 0;
  endtask

  // Set or clear S on both buffer words while firmware owns them. On clear,
  // request exactly one toggle reset (TR = 1, TV = 0) on the word hardware
  // reads next; toggle state is per endpoint, so a second pending TR on the
  // other buffer would reset the toggle again mid-stream.
  task program_endpoint_halt(usb_endpoint_cfg endpoint, bit halt);
    int unsigned reset_buffer;

    next_buffer(endpoint, reset_buffer);
    for (int unsigned buffer_select = 0; buffer_select < 2; buffer_select++) begin
      usb_ep_entry_t entry;

      read_endpoint_entry(endpoint, entry, buffer_select);
      if (entry.active !== 1'b0) begin
        `uvm_fatal("USB_DUAL_DEV_FW", $sformatf("DEV%0d %s buffer %0d is Active; Guide 4.2.3 forbids changing S: %s",
          device_index, endpoint.short_name(), buffer_select, describe_entry(entry)))
      end
      entry.stall = halt;
      entry.toggle_reset = !halt && buffer_select == reset_buffer;
      entry.toggle_value = 1'b0;
      write_endpoint_entry(endpoint, entry, buffer_select);
    end
  endtask

  // send_ep0_data with TR = 1, TV = 1 on the EP0 IN word (same value SETUP sets).
  task send_ep0_data_data1(byte unsigned data_bytes[$], int unsigned byte_count);
    usb_ep_entry_t entry;
    logic [31:0] word;

    if (byte_count == 0 || byte_count > data_bytes.size() || byte_count > ep0_in_endpoint.max_packet_size) begin
      `uvm_fatal("USB_DUAL_DEV_FW", "Invalid EP0 data response length")
    end
    for (int unsigned byte_index = 0; byte_index < byte_count; byte_index += 4) begin
      word = 0;
      for (int unsigned lane = 0; lane < 4 && byte_index + lane < byte_count; lane++) begin
        word[lane * 8 +: 8] = data_bytes[byte_index + lane];
      end
      write32(device_sram_target(), ep0_in_buffer_offset + byte_index, word);
    end
    entry = endpoint_entry(1'b1, 1'b0, byte_count, ep0_in_buffer_offset);
    entry.toggle_reset = 1'b1;
    entry.toggle_value = 1'b1;
    write_endpoint_entry(ep0_in_endpoint, entry);
  endtask

  virtual task service_setup_request();
    byte unsigned request_type;
    byte unsigned request;
    logic [15:0] value;
    logic [15:0] index;
    logic [15:0] length;
    logic [31:0] ep0in_mask;
    usb_endpoint_cfg endpoint;
    byte unsigned response_bytes[$];
    byte unsigned endpoint_key;

    read_setup_packet(request_type, request, value, index, length);
    if (!((request_type == ENDPOINT_RECIPIENT_IN && request == GET_STATUS_REQUEST) ||
          (request_type == ENDPOINT_RECIPIENT_OUT && request inside {CLEAR_FEATURE_REQUEST, SET_FEATURE_REQUEST}))) begin
      super.service_setup_request();
      return;
    end

    enter_reset_recovery();
    ep0in_mask = ral_field_mask(p_sequencer.reg_model.combo.dev0_csr.INTSTAT.EP0IN);
    ral_write32("INTSTAT.EP0IN", p_sequencer.reg_model.combo.dev0_csr.INTSTAT, ep0in_mask);
    if (current_configuration == 0) begin
      `uvm_fatal("USB_DUAL_DEV_FW", "Endpoint requests are only exercised in the Configured state")
    end
    endpoint = request_endpoint(index);
    endpoint_key = index[7:0];
    if (!endpoint_halted.exists(endpoint_key)) begin
      endpoint_halted[endpoint_key] = 1'b0;
    end
    case (request)
      GET_STATUS_REQUEST: begin
        if (value != 0 || length != 2) begin
          `uvm_fatal("USB_DUAL_DEV_FW", "Unexpected GET_STATUS(endpoint) request")
        end
        response_bytes = '{8'(endpoint_halted[endpoint_key]), 8'h00};
        send_ep0_data_data1(response_bytes, 2);
        arm_ep0_out();
      end
      SET_FEATURE_REQUEST, CLEAR_FEATURE_REQUEST: begin
        if (value != ENDPOINT_HALT_FEATURE || length != 0) begin
          `uvm_fatal("USB_DUAL_DEV_FW", "Unexpected endpoint feature request")
        end
        program_endpoint_halt(endpoint, request == SET_FEATURE_REQUEST);
        endpoint_halted[endpoint_key] = request == SET_FEATURE_REQUEST;
        send_ep0_zlp();
        arm_ep0_out();
      end
      default: begin
        `uvm_fatal("USB_DUAL_DEV_FW", "Unreachable endpoint request")
      end
    endcase
    clear_setup_bit();
    serviced_request_count++;
    endpoint_requests_serviced++;
    reset_recovery_callers--;
    `uvm_info("USB_DUAL_DEV_FW", $sformatf("DEV%0d serviced endpoint request type=0x%02h request=0x%02h endpoint=0x%02h halted=%0b",
      device_index, request_type, request, endpoint_key, endpoint_halted[endpoint_key]), UVM_LOW)
  endtask

  // Service count more SETUP requests after INIT on the same controller.
  task service_more(int unsigned count);
    service_ep0(serviced_request_count + count);
  endtask
endclass
