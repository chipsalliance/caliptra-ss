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

class usb_ocp_cms_discovery_host_seq extends usb_ocp_base_host_seq;
  `uvm_object_utils(usb_ocp_cms_discovery_host_seq)
  localparam int unsigned CMS_MAX_SELECTOR = 8'hff;
  bit discovery_complete;
  bit type_fault_applied;
  int unsigned selectors_checked;
  bit selectors_seen[256];
  bit valid_interior_checked;
  bit invalid_interior_checked;

  function new(string name = "usb_ocp_cms_discovery_host_seq");
    super.new(name);
  endfunction

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    int unsigned selectors[$];
    bytes_t response;
    bytes_t expected_control;
    logic [7:0] expected_type;
    logic [7:0] compared_type;
    bit inject_type_fault;
    if (data.size() != OCP_SPEC_LEN_PROT_CAP ||
        $isunknown(data[OCP_OFF_PC_CMS_COUNT]) || cms_count == 0 ||
        cms_count != data[OCP_OFF_PC_CMS_COUNT])
      `uvm_fatal("OCP_CMS_DISCOVERY", "Missing USB-discovered CMS count")
    inject_type_fault = $test$plusargs("usb_ocp_cms_discovery=type_fault");
    // Probe unsupported selectors before the normal recovery FIFO is locked.
    selectors = '{cms_count, CMS_MAX_SELECTOR};
    if (cms_count + 1 < CMS_MAX_SELECTOR)
      selectors.push_back($urandom_range(CMS_MAX_SELECTOR-1,cms_count+1));
    selectors.push_back(cms_count-1);
    selectors.push_back(0);
    if (cms_count > 2)
      selectors.push_back($urandom_range(cms_count-2,1));
    foreach (selectors[i]) begin
      if (selectors_seen[selectors[i]]) continue;
      selectors_seen[selectors[i]] = 1;
      expected_control = '{8'(selectors[i]),0,0,0,0,0};
      ocp_do_check_write(OCP_CMD_INDIRECT_FIFO_CTRL,expected_control);
      ocp_do_check_read(OCP_CMD_INDIRECT_FIFO_CTRL,response);
      if (response !== expected_control)
        `uvm_error("OCP_CMS_CONTROL", $sformatf(
          "CMS=%0d CTRL readback=%p expected=%p",selectors[i],response,expected_control))
      ocp_do_check_read(OCP_CMD_INDIRECT_FIFO_STATUS,response);
      if (response.size() != OCP_SPEC_LEN_INDIRECT_FIFO_STATUS)
        `uvm_fatal("OCP_CMS_DISCOVERY", "Invalid FIFO STATUS response length")
      // OCP 1.1 9.2 encodings; this integration maps all valid CMS to code WO.
      expected_type = (selectors[i] < cms_count) ?
                      OCP_REGION_RECOVERY_CODE_WO : OCP_REGION_UNSUPPORTED;
      compared_type = response[OCP_OFF_IFS_REGION_TYPE];
      if (inject_type_fault && !type_fault_applied) begin
        compared_type ^= 8'h01;
        type_fault_applied = 1;
      end
      `uvm_info("OCP_CMS_DISCOVERY", $sformatf(
        "CMS=%0d count=%0d type=%02h expected=%02h compared=%02h fault=%0b",
        selectors[i],cms_count,response[OCP_OFF_IFS_REGION_TYPE],
        expected_type,compared_type,type_fault_applied && selectors_checked == 0), UVM_NONE)
      if (compared_type !== expected_type)
        `uvm_error("OCP_CMS_TYPE", $sformatf(
          "CMS=%0d count=%0d region type=%02h expected=%02h",
          selectors[i],cms_count,compared_type,expected_type))
      ocp_do_check_read(OCP_CMD_DEVICE_STATUS,response);
      if (response.size() < OCP_SPEC_MIN_LEN_DEVICE_STATUS)
        `uvm_fatal("OCP_CMS_DISCOVERY", "Short DEVICE_STATUS after CMS discovery")
      if (response[OCP_OFF_DS_PROT_ERROR] !== OCP_PROTOCOL_ERROR_NONE)
        `uvm_error("OCP_CMS_PROTOCOL", $sformatf(
          "CMS discovery unexpectedly reported code=%02h",
          response[OCP_OFF_DS_PROT_ERROR]))
      if (selectors[i] > 0 && selectors[i] < cms_count-1)
        valid_interior_checked = 1;
      if (selectors[i] > cms_count && selectors[i] < CMS_MAX_SELECTOR)
        invalid_interior_checked = 1;
      selectors_checked++;
    end
    discovery_complete = 1;
  endtask

  virtual task ocp_do_check_host_completion();
    if (!discovery_complete || selectors_checked < 2 ||
        !selectors_seen[0] || !selectors_seen[cms_count-1] ||
        !selectors_seen[cms_count] || !selectors_seen[CMS_MAX_SELECTOR] ||
        (cms_count > 2 && !valid_interior_checked) ||
        (cms_count+1 < CMS_MAX_SELECTOR && !invalid_interior_checked) ||
        ($test$plusargs("usb_ocp_cms_discovery=type_fault") && !type_fault_applied))
      `uvm_fatal("OCP_CMS_DISCOVERY", "Required CMS discovery checks were not reached")
    `uvm_info("OCP_CMS_DISCOVERY", $sformatf(
      "Completed selectors=%0d count=%0d type_fault=%0b; image recovery finished",
      selectors_checked,cms_count,type_fault_applied), UVM_NONE)
  endtask
endclass
