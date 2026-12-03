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

class usb_ocp_unsupported_parameter_caliptra_seq extends usb_ocp_base_caliptra_seq;
  `uvm_object_utils(usb_ocp_unsupported_parameter_caliptra_seq)

  function new(string name = "usb_ocp_unsupported_parameter_caliptra_seq");
    super.new(name);
  endfunction

  virtual task ocp_do_check_capabilities_initialized();
    logic [31:0] word;
    logic [31:0] actual;
    logic [31:0] expected[4];
    ocp_read_register("PROT_CAP_2",word);
    if ($isunknown(word))
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Initial capability advertisement is unknown")
    // OCP 1.1 9.2 magic/version and mandatory PUSH=>INDIRECT_CTRL rule.
    // Preserve usable hardware discovery/count, never use it to predict errors.
    expected[0] = {OCP_SPEC_PROT_CAP_MAGIC[3],OCP_SPEC_PROT_CAP_MAGIC[2],
      OCP_SPEC_PROT_CAP_MAGIC[1],OCP_SPEC_PROT_CAP_MAGIC[0]};
    expected[1] = {OCP_SPEC_PROT_CAP_MAGIC[7],OCP_SPEC_PROT_CAP_MAGIC[6],
      OCP_SPEC_PROT_CAP_MAGIC[5],OCP_SPEC_PROT_CAP_MAGIC[4]};
    expected[2] = word | (32'(
      (16'h1 << OCP_CAP_IDENTIFICATION) | (16'h1 << OCP_CAP_DEVICE_STATUS) |
      (16'h1 << OCP_CAP_INDIRECT_CTRL) | (16'h1 << OCP_CAP_PUSH_C_IMAGE) |
      (16'h1 << OCP_CAP_INDIRECT_FIFO)) << ((OCP_OFF_PC_AGENT_CAPS_LO%4)*8));
    expected[2][(OCP_OFF_PC_VERSION_MAJOR%4)*8+:16] =
      {OCP_SPEC_VERSION_MINOR,OCP_SPEC_VERSION_MAJOR};
    ocp_read_register("PROT_CAP_3",expected[3]);
    if ($isunknown(expected[3]) || expected[3][(OCP_OFF_PC_CMS_COUNT%4)*8+:8] == 0)
      `uvm_fatal("OCP_PARAMETER_PREREQ", "Initial advertisement lacks a nonzero CMS count")
    for (int i = 0; i < 4; i++) begin
      // Magic words are read-only in the CPU aperture. Their independent
      // AXI reads, and completed writes for mutable words2/3, prove the
      // complete advertisement without attempting any ROM programming.
      if (i >= 2)
        ocp_write_register($sformatf("PROT_CAP_%0d",i),expected[i]);
      ocp_read_register($sformatf("PROT_CAP_%0d",i),actual);
      if (actual !== expected[i])
        `uvm_fatal("OCP_PARAMETER_PREREQ", "Initial usable PROT_CAP frontdoor programming failed")
    end
    // No RESET register actions are interpreted by this firmware actor.
    // FR0e/0f describe next platform reset; experiments never reset the platform.
  endtask
endclass
