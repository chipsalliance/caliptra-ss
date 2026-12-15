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

// Hub image with a 62-byte string descriptor (index 1, LANGID 0409h) in the BOS
// slot and request entry. Programmer's Guide 3.2.1 rule 5: each hub descriptor
// response MUST be 63 bytes or shorter (chipsalliance/usb2#176); 62 bytes is the
// longest string descriptor (2-byte header and UTF-16LE characters) within it.
class usb_hub_image_string62 extends usb_hub_image;
  `uvm_object_utils(usb_hub_image_string62)

  localparam int unsigned BOS_SLOT = 5;
  localparam int unsigned BOS_ENTRY = 5;

  function new(string name = "usb_hub_image_string62");
    super.new(name);
  endfunction

  static function void string_bytes(ref byte unsigned data[$]);
    string text = "Caliptra compound hub string62";
    data.delete();
    data.push_back(62);
    data.push_back(3);
    // 30 UTF-16LE characters.
    for (int unsigned i = 0; i < 30; i++) begin
      data.push_back(text[i]);
      data.push_back(0);
    end
  endfunction

  virtual function bit build(usb_speed_e speed, int unsigned capacity_words, int unsigned csr_offsets[$]);
    byte unsigned data[$];
    int unsigned entries;
    if (!super.build(speed, capacity_words, csr_offsets)) return 0;
    string_bytes(data);
    if (!put_descriptor(BOS_SLOT, data)) return 0;
    entries = entry_count;
    entry_count = BOS_ENTRY;
    if (!add_match('h80, 6, 'h0301, 'hffff, 'h0409, 'hffff, 'h80 | BOS_SLOT, 62, 0)) return 0;
    entry_count = entries;
    `uvm_info("USB_HUB_IMAGE", "62-byte string descriptor (index 1) placed in the BOS slot and entry", UVM_LOW)
    return valid;
  endfunction
endclass

// Hub image with two languages for string 1 (USB 2.0 9.6.7). Records 3-5 and request
// entries 3-5 (qualifier, other-speed, BOS; not used by hub INIT) hold:
//   entry 3: String 0, wIndex 0      -> LANGID table {0409h, 0407h}, 6 bytes
//   entry 4: String 1, wIndex 0407h  -> German string, 10 bytes
//   entry 5: String 1, wIndex 0409h  -> English string, 20 bytes
// Entry 4 differs from entry 5 only in wIndex and is shorter, and it is searched first.
class usb_hub_image_langid extends usb_hub_image;
  `uvm_object_utils(usb_hub_image_langid)

  function new(string name = "usb_hub_image_langid");
    super.new(name);
  endfunction

  static function void string_bytes(string text, ref byte unsigned data[$]);
    data.delete();
    data.push_back(2 + 2 * text.len());
    data.push_back(3);
    for (int unsigned i = 0; i < text.len(); i++) begin
      data.push_back(text[i]);
      data.push_back(0);
    end
  endfunction

  static function void langid_table(ref byte unsigned data[$]);
    data = '{6, 3, 8'h09, 8'h04, 8'h07, 8'h04};
  endfunction

  virtual function bit build(usb_speed_e speed, int unsigned capacity_words, int unsigned csr_offsets[$]);
    byte unsigned data[$];
    int unsigned entries;
    if (!super.build(speed, capacity_words, csr_offsets)) return 0;
    entries = entry_count;
    langid_table(data);
    if (!put_descriptor(3, data)) return 0;
    string_bytes("Nabe", data);
    if (!put_descriptor(4, data)) return 0;
    string_bytes("Hub (USB)", data);
    if (!put_descriptor(5, data)) return 0;
    entry_count = 3;
    if (!add_match('h80, 6, 'h0300, 'hffff, 'h0000, 'hffff, 'h83, 6, 0) ||
        !add_match('h80, 6, 'h0301, 'hffff, 'h0407, 'hffff, 'h84, 10, 0) ||
        !add_match('h80, 6, 'h0301, 'hffff, 'h0409, 'hffff, 'h85, 20, 0)) return 0;
    entry_count = entries;
    `uvm_info("USB_HUB_IMAGE", "LANGID table and German/English string 1 placed in records and entries 3-5", UVM_LOW)
    return valid;
  endfunction
endclass

// USB 2.0 5.5.3, 8.5.3.2, 8.6.4, 9.3.5, 9.4.3 hub EP0 control-read Data stage.
// +usb_hub_string62=1 adds the 62-byte (longest legal hub string) descriptor cases.
// +usb_hub_langid=1 runs the two-language string cases (USB 2.0 9.4.3, 9.6.7).
class usb_hub_control_read_length_test extends usb_hub_init_test;
  `uvm_component_utils(usb_hub_control_read_length_test)

  bit string62;
  bit langid;

  function new(string name = "usb_hub_control_read_length_test", uvm_component parent = null);
    super.new(name, parent);
    test_timeout = 10ms;
  endfunction

  virtual function void build_phase(uvm_phase phase);
    int value;
    if ($value$plusargs("usb_hub_string62=%d", value)) string62 = value != 0;
    if ($value$plusargs("usb_hub_langid=%d", value)) langid = value != 0;
    if (string62 && langid) `uvm_fatal("USB_HUB_CTRL_READ_TEST", "+usb_hub_string62 and +usb_hub_langid use different images")
    if (string62) usb_hub_image::type_id::set_type_override(usb_hub_image_string62::get_type());
    if (langid) usb_hub_image::type_id::set_type_override(usb_hub_image_langid::get_type());
    super.build_phase(phase);
  endfunction

  virtual task run_phase(uvm_phase phase);
    usb_initialize_seq init_sequence;
    usb_hub_control_read_length_host_seq host_sequence;
    scenario_completed = 0;
    phase.raise_objection(this);
    env.wait_for_reset();
    if (env.host_agent == null || env.host_agent.virt_sequencer == null) begin
      `uvm_fatal("USB_HUB_CTRL_READ_TEST", "The hub control-read test requires an active SVT host agent")
    end
    init_sequence = usb_initialize_seq::type_id::create("init_sequence", this);
    init_sequence.requirements = scenario_requirements;
    init_sequence.start(env.virtual_sequencer);
    if (!init_sequence.completed) `uvm_fatal("USB_HUB_CTRL_READ_TEST", "Hub INIT did not complete")
    host_sequence = usb_hub_control_read_length_host_seq::type_id::create("control_read_host");
    host_sequence.topology = env.cfg;
    host_sequence.control_endpoint = env.cfg.ep0_out_cfg;
    host_sequence.string62 = string62;
    if (string62) usb_hub_image_string62::string_bytes(host_sequence.string62_data);
    host_sequence.langid = langid;
    if (langid) begin
      usb_hub_image_langid::langid_table(host_sequence.langid_data);
      usb_hub_image_langid::string_bytes("Nabe", host_sequence.string_de_data);
      usb_hub_image_langid::string_bytes("Hub (USB)", host_sequence.string_en_data);
    end
    host_sequence.start(env.virtual_sequencer.host_sequencer);
    scenario_completed = host_sequence.completed;
    if (!scenario_completed) `uvm_fatal("USB_HUB_CTRL_READ_TEST", "Hub control-read scenario returned incomplete")
    phase.drop_objection(this);
  endtask
endclass
