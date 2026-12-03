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

class usb_ocp_cms_discovery_caliptra_seq extends usb_ocp_base_caliptra_seq;
  `uvm_object_utils(usb_ocp_cms_discovery_caliptra_seq)

  function new(string name = "usb_ocp_cms_discovery_caliptra_seq");
    super.new(name);
  endfunction

  virtual task ocp_do_check_capabilities_initialized();
    int unsigned count;
    logic [31:0] word;
    logic [31:0] actual;
    if (!$value$plusargs("usb_ocp_cms_count=%d",count)) count = 1;
    if (!(count inside {1,17,255}))
      `uvm_fatal("OCP_CMS_GUARD", "Discovery requires a count1/17/255 advertisement")
    // Complete before prepared[2]; MCU cannot connect USB before all actors prepare.
    ocp_read_register("PROT_CAP_3",word);
    if ($isunknown(word))
      `uvm_fatal("OCP_CMS_DISCOVERY", "Unknown firmware CMS advertisement")
    word[(OCP_OFF_PC_CMS_COUNT%4)*8+:8] = 8'(count);
    ocp_write_register("PROT_CAP_3",word);
    ocp_read_register("PROT_CAP_3",actual);
    if (actual !== word)
      `uvm_fatal("OCP_CMS_DISCOVERY", "Firmware CMS count programming/readback failed")
    `uvm_info("OCP_CMS_ADVERTISEMENT", $sformatf(
      "Prepared CMS count=%0d before USB connection; PROT_CAP_3=%08h",count,actual),UVM_NONE)
  endtask
endclass
