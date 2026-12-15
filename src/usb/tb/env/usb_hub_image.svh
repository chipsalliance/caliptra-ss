// SPDX-License-Identifier: Apache-2.0
// Copyright (c) Microsoft Corporation. All rights reserved.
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

// Build an independent two-port single-TT image for the current compound hub ABI.
// The Release04 programming guide defines records/selectors/operations; current
// firmware usb.h defines the revised link word and six 64-byte descriptor slots.
class usb_hub_image extends uvm_object;
  `uvm_object_utils(usb_hub_image)

  localparam int unsigned SLOT_BYTES = 64;
  localparam int unsigned DESCRIPTOR_COUNT = 6;
  int unsigned link_offset = 'h38;
  int unsigned setup_offset = 'h180;
  logic [31:0] words[];
  bit programmable[];
  int unsigned descriptor_lengths[DESCRIPTOR_COUNT];
  int unsigned entry_count;
  bit valid;

  // Keep the serializer factory-replaceable for another architectural image ABI.
  function new(string name = "usb_hub_image");
    super.new(name);
  endfunction

  // Export a frozen identity snapshot without exposing descriptor layout to the host checker.
  virtual function usb_hub_image_info fixture_info();
    usb_hub_image_info info;
    if (!valid || words.size() < 3) begin
      `uvm_fatal("USB_HUB_IMAGE", "Fixture metadata requires a validated serialized image")
      return null;
    end
    info = usb_hub_image_info::type_id::create("fixture_info", null, get_full_name());
    info.initialize(words[2][15:0], words[2][31:16], words[1][23:16],
                    $sformatf("compound-v1/words%0d/link%0h/table%0h/records%0d", words.size(), link_offset, setup_offset, entry_count));
    return info;
  endfunction

  // Place one independently defined USB byte stream in its selector's slot.
  protected function bit put_descriptor(int unsigned slot, byte unsigned data[$]);
    int unsigned offset;
    offset = slot * SLOT_BYTES;
    if (slot >= DESCRIPTOR_COUNT || data.size() == 0 || data.size() > SLOT_BYTES ||
        offset + SLOT_BYTES > setup_offset || offset + SLOT_BYTES > words.size() * 4) begin
      `uvm_fatal("USB_HUB_IMAGE", "Descriptor does not fit its independent image slot")
      return 0;
    end
    foreach (data[index]) begin
      int unsigned address;
      address = offset + index;
      if (!programmable[address / 4] || address / 4 == link_offset / 4) begin
        `uvm_fatal("USB_HUB_IMAGE", "Descriptor payload overlaps a CSR or the device-link word")
        return 0;
      end
      words[address / 4][8 * (address % 4) +: 8] = data[index];
    end
    descriptor_lengths[slot] = data.size();
    return 1;
  endfunction

  // Serialize one guide-format request; dynamic requests dispatch fields to their handler.
  protected function bit add_match(byte unsigned request_type, byte unsigned request, bit [15:0] value,
                                   bit [15:0] value_mask, bit [15:0] index, bit [15:0] index_mask,
                                   byte unsigned selector, bit [15:0] length, bit [6:0] operation);
    int unsigned first;
    first = setup_offset / 4 + 4 * entry_count;
    if (first + 4 > words.size() || (value & ~value_mask) != 0 || (index & ~index_mask) != 0) begin
      `uvm_fatal("USB_HUB_IMAGE", "Request entry is out of bounds or cannot match its masks")
      return 0;
    end
    if (selector[7]) begin
      if (selector[6:0] >= DESCRIPTOR_COUNT) begin
        `uvm_fatal("USB_HUB_IMAGE", "Static response selector has no descriptor slot")
        return 0;
      end
      if (length == 0 || length > descriptor_lengths[selector[6:0]]) begin
        `uvm_fatal("USB_HUB_IMAGE", "Static response length exceeds the independently stored descriptor")
        return 0;
      end
    end else if (!(selector inside {8'h00, 8'h40})) begin
      `uvm_fatal("USB_HUB_IMAGE", "Dynamic response must select the standard or class handler")
      return 0;
    end
    for (int unsigned word_index = first; word_index < first + 4; word_index++) begin
      if (!programmable[word_index] || word_index == link_offset / 4) begin
        `uvm_fatal("USB_HUB_IMAGE", "Request table overlaps a CSR or the device-link word")
        return 0;
      end
    end
    words[first] = {value, request, request_type};
    words[first + 1] = {value_mask, selector, 1'b0, operation};
    words[first + 2] = {length, index};
    words[first + 3] = {16'b0, index_mask};
    entry_count++;
    return 1;
  endfunction

  // Validate layout, build USB-spec descriptors and serialize the full request table.
  virtual function bit build(usb_speed_e speed, int unsigned capacity_words, int unsigned csr_offsets[$]);
    byte unsigned device_data[$];
    byte unsigned configuration_data[$];
    byte unsigned qualifier_data[$];
    byte unsigned other_speed_data[$];
    byte unsigned hub_data[$];
    byte unsigned bos_data[$];
    valid = 0;
    entry_count = 0;
    words = new[capacity_words];
    programmable = new[capacity_words];
    foreach (words[index]) begin
      words[index] = '0;
      programmable[index] = 1;
    end
    foreach (descriptor_lengths[index]) descriptor_lengths[index] = 0;
    `uvm_info("USB_HUB_IMAGE", $sformatf("Building independent hub image: speed=%s words=%0d link=0x%0h setup=0x%0h",
      speed.name(), capacity_words, link_offset, setup_offset), UVM_LOW)
    if (!(speed inside {USB_SPEED_FULL, USB_SPEED_HIGH}) || capacity_words == 0 ||
        link_offset % 4 != 0 || setup_offset % 16 != 0 || link_offset + 4 > setup_offset ||
        setup_offset >= capacity_words * 4 || setup_offset < DESCRIPTOR_COUNT * SLOT_BYTES) begin
      `uvm_fatal("USB_HUB_IMAGE", "Invalid hub image layout or operating speed")
      return 0;
    end
    foreach (csr_offsets[index]) begin
      if (csr_offsets[index] % 4 != 0 || csr_offsets[index] / 4 >= capacity_words || csr_offsets[index] == link_offset) begin
        `uvm_fatal("USB_HUB_IMAGE", "CSR exclusion is invalid or overlaps the device-link word")
        return 0;
      end
      programmable[csr_offsets[index] / 4] = 0;
    end
    // USB2 11.23.1 with descriptor errata: HS single TT=1, FS=0; one interface.
    // The VID/PID identify this fixture, not DUT reset contents. Strings are absent.
    device_data = '{18, 1, 8'h10, 2, 9, 0, speed == USB_SPEED_HIGH ? 8'd1 : 8'd0, 64,
                    8'h09, 8'h12, 8'h11, 8'hc5, 0, 1, 0, 0, 0, 1};
    configuration_data = '{9, 2, 25, 0, 1, 1, 0, 8'ha0, 50,
                           9, 4, 0, 0, 1, 9, 0, 0, 0,
                           7, 5, 8'h81, 3, 1, 0, speed == USB_SPEED_HIGH ? 8'd12 : 8'hff};
    qualifier_data = '{10, 6, 8'h10, 2, 9, 0, speed == USB_SPEED_HIGH ? 8'd0 : 8'd1, 64, 1, 0};
    other_speed_data = configuration_data;
    other_speed_data[1] = 7;
    other_speed_data[24] = speed == USB_SPEED_HIGH ? 8'hff : 8'd12;
    // USB2 11.23.2.1/Table 11-13: compound D2=1, two non-removable ports, individual power/OC.
    hub_data = '{9, 8'h29, 2, 8'h0d, 0, 1, 0, 8'h06, 8'hff};
    // LPM ECN section3 and 2011 errata Table3-1: legacy LPM, no BESL claim.
    bos_data = '{5, 15, 12, 0, 1, 7, 16, 2, 2, 0, 0, 0};
    if (!put_descriptor(0, device_data) || !put_descriptor(1, configuration_data) ||
        !put_descriptor(2, hub_data) || !put_descriptor(3, qualifier_data) ||
        !put_descriptor(4, other_speed_data) || !put_descriptor(5, bos_data)) return 0;
    // Standard requests use handler00; static responses select slot80..85.
    if (!add_match('h80, 6, 'h0100, 'hffff, 0, 'hffff, 'h80, 18, 0) ||
        !add_match('h80, 6, 'h0200, 'hffff, 0, 'hffff, 'h81, 25, 0) ||
        !add_match('ha0, 6, 'h2900, 'hffff, 0, 'hffff, 'h82, 9, 0) ||
        !add_match('h80, 6, 'h0600, 'hffff, 0, 'hffff, 'h83, 10, 0) ||
        !add_match('h80, 6, 'h0700, 'hffff, 0, 'hffff, 'h84, 25, 0) ||
        !add_match('h80, 6, 'h0f00, 'hffff, 0, 'hffff, 'h85, 12, 0) ||
        !add_match(0, 5, 0, 'hff80, 0, 'hffff, 0, 0, 1) ||
        !add_match(0, 9, 0, 'hfffe, 0, 'hffff, 0, 0, 2) ||
        !add_match('h80, 8, 0, 'hffff, 0, 'hffff, 0, 1, 5) ||
        !add_match('h81, 10, 0, 'hffff, 0, 'hffff, 0, 1, 6) ||
        !add_match('h80, 0, 0, 'hffff, 0, 'hffff, 0, 2, 7) ||
        !add_match('h81, 0, 0, 'hffff, 0, 'hffff, 0, 2, 8) ||
        // GetStatus(EP 00h/80h): wIndex bit 7 masked so one entry serves both.
        !add_match('h82, 0, 0, 'hffff, 0, 'hff7f, 0, 2, 9) ||
        !add_match('h82, 0, 0, 'hffff, 'h81, 'hffff, 0, 2, 9) ||
        !add_match(0, 3, 1, 'hffff, 0, 'hffff, 0, 0, 3) ||
        !add_match(0, 1, 1, 'hffff, 0, 'hffff, 0, 0, 10) ||
        !add_match(2, 3, 0, 'hffff, 'h81, 'hffff, 0, 0, 4) ||
        !add_match(2, 1, 0, 'hffff, 'h81, 'hffff, 0, 0, 11) ||
        !add_match('ha0, 0, 0, 'hffff, 0, 'hffff, 'h40, 4, 'h42) ||
        !add_match('ha3, 0, 0, 'hffff, 0, 'hff00, 'h40, 4, 'h46) ||
        !add_match('h20, 1, 0, 'hfffe, 0, 'hffff, 'h40, 0, 'h40) ||
        // usb2 #196 decodes port-recipient requests separately: GetPortStatus 46h, ClearPortFeature 44h, SetPortFeature 45h.
        // USB2 11.24.2.2 errata: ClearPortFeature ignores the wIndex[15:8] selector.
        // 11.24.2.13: SetPortFeature accepts PORT_INDICATOR selectors 0-3 (Table 11-25)
        // and PORT_TEST selectors 1-5 (Table 11-24); other selectors are Request Errors.
        !add_match('h23, 1, 0, 'hffe0, 0, 0, 'h40, 0, 'h44) ||
        !add_match('h23, 3, 0, 'hffe0, 0, 'hfc00, 'h40, 0, 'h45) ||
        !add_match('h23, 3, 21, 'hffff, 'h0400, 'hfe00, 'h40, 0, 'h45) ||
        // LPM ECN 4.10.3 SetAndTestPortFeature: the hub decodes the port and selector (Programmer's Guide 3.2.5.1).
        !add_match('ha3, 12, 0, 'hffe0, 0, 0, 'h40, 1, 'h43)) return 0;
    // The current ABI's fixed device-link word stores a word index, not a byte pointer.
    words[link_offset / 4] = setup_offset / 4;
    words[setup_offset / 4 + 4 * (entry_count - 1) + 1][7] = 1'b1;
    foreach (words[index]) begin
      if (programmable[index] && $isunknown(words[index])) begin
        `uvm_fatal("USB_HUB_IMAGE", "Image contains an unknown programmable word")
        return 0;
      end
    end
    valid = 1;
    `uvm_info("USB_HUB_IMAGE", $sformatf("Independent hub image validated: descriptors=%0d entries=%0d used_bytes=%0d capacity_bytes=%0d",
      DESCRIPTOR_COUNT, entry_count, setup_offset + 16 * entry_count, capacity_words * 4), UVM_LOW)
    return valid;
  endfunction
endclass
