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
  int unsigned valid_selectors_rechecked;
  bit selectors_seen[CMS_MAX_SELECTOR+1];
  bit valid_interior_checked;
  bit invalid_interior_checked;

  function new(string name = "usb_ocp_cms_discovery_host_seq");
    super.new(name);
  endfunction

  virtual task ocp_do_check_post_capabilities(bytes_t data);
    int unsigned selectors[$];
    bytes_t response;
    bytes_t expected_control;
    bytes_t discovered_status[CMS_MAX_SELECTOR+1];
    logic [7:0] expected_type;
    logic [7:0] compared_type;
    bit inject_type_fault;
    bit synthetic_type_fault;
    if (data.size() != OCP_SPEC_LEN_PROT_CAP ||
        $isunknown(data[OCP_OFF_PC_CMS_COUNT]) || cms_count == 0 ||
        cms_count > CMS_MAX_SELECTOR ||
        cms_count != data[OCP_OFF_PC_CMS_COUNT])
      `uvm_fatal("OCP_CMS_DISCOVERY", "Missing USB-discovered CMS count")
    inject_type_fault = $test$plusargs("usb_ocp_cms_discovery=type_fault");
    if (inject_type_fault)
      `uvm_info("OCP_CMS_TYPE_CANARY",
        "Checker-only compared-value mutation enabled; failure is not native DUT-fault evidence",
        UVM_NONE)
    // Probe unsupported selectors before the normal recovery FIFO is locked.
    selectors = '{cms_count};
    if (cms_count != CMS_MAX_SELECTOR) selectors.push_back(CMS_MAX_SELECTOR);
    if (cms_count + 1 < CMS_MAX_SELECTOR)
      selectors.push_back($urandom_range(CMS_MAX_SELECTOR-1,cms_count+1));
    // OCP 1.1 9.2 PROT_CAP byte 12 counts all CMS types, not only code FIFOs.
    // Classify and enumerate solely from USB discovery, not producer plusargs.
    selectors.push_back(cms_count-1);
    if (cms_count > 1) selectors.push_back(0);
    for (int unsigned selected = 1; selected+1 < cms_count; selected++)
      selectors.push_back(selected);
    for (int pass = 0; pass < 2; pass++) begin
      foreach (selectors[i]) begin
        // Revisit every advertised CMS after the first scan. Unsupported
        // boundary/interior probes need only run before FIFO discovery.
        if (pass != 0 && selectors[i] >= cms_count) continue;
        expected_control = '{8'(selectors[i]),0,0,0,0,0};
        ocp_do_check_write(OCP_CMD_INDIRECT_FIFO_CTRL,expected_control);
        ocp_do_check_read(OCP_CMD_INDIRECT_FIFO_CTRL,response);
        if (response !== expected_control)
          `uvm_error("OCP_CMS_CONTROL", $sformatf(
            "CMS=%0d CTRL readback=%p expected=%p",selectors[i],response,expected_control))
        ocp_do_check_read(OCP_CMD_INDIRECT_FIFO_STATUS,response);
        if (response.size() != OCP_SPEC_LEN_INDIRECT_FIFO_STATUS)
          `uvm_fatal("OCP_CMS_DISCOVERY", "Invalid FIFO STATUS response length")
        // OCP 1.1 8.2.5/9.2: valid CMS may be code, log, vendor, or a
        // memory-window CMS (unsupported through the FIFO access path).
        if (!(response[OCP_OFF_IFS_REGION_TYPE] === OCP_REGION_RECOVERY_CODE_WO ||
              response[OCP_OFF_IFS_REGION_TYPE] === OCP_REGION_DEBUG_LOG_RO ||
              response[OCP_OFF_IFS_REGION_TYPE] === OCP_REGION_VENDOR_WO ||
              response[OCP_OFF_IFS_REGION_TYPE] === OCP_REGION_VENDOR_RO ||
              response[OCP_OFF_IFS_REGION_TYPE] === OCP_REGION_UNSUPPORTED))
          `uvm_error("OCP_CMS_TYPE", $sformatf(
            "CMS=%0d reserved/unknown FIFO region type=%02h",
            selectors[i],response[OCP_OFF_IFS_REGION_TYPE]))
        expected_type = OCP_REGION_UNSUPPORTED;
        if (selectors[i] < cms_count) begin
          if (pass == 0) discovered_status[selectors[i]] = response;
          expected_type = discovered_status[selectors[i]][OCP_OFF_IFS_REGION_TYPE];
          // Compare only per-region metadata, not live FIFO indices/flags.
          // No FIFO DATA or reset is issued during discovery.
          if (pass != 0 && expected_type !== OCP_REGION_UNSUPPORTED)
            for (int offset = OCP_OFF_IFS_FIFO_SIZE_B0;
                 offset <= OCP_OFF_IFS_MAX_TRANSFER_B3; offset++)
              if (response[offset] !== discovered_status[selectors[i]][offset])
                `uvm_error("OCP_CMS_GEOMETRY", $sformatf(
                  "CMS=%0d metadata byte=%0d actual=%02h discovered=%02h",
                  selectors[i],offset,response[offset],discovered_status[selectors[i]][offset]))
        end
        compared_type = response[OCP_OFF_IFS_REGION_TYPE];
        synthetic_type_fault = inject_type_fault && !type_fault_applied;
        if (synthetic_type_fault) begin
          compared_type ^= 8'h01;
          type_fault_applied = 1;
        end
        `uvm_info("OCP_CMS_DISCOVERY", $sformatf(
          "pass=%0d CMS=%0d count=%0d valid=%0b type=%02h expected=%02h compared=%02h synthetic=%0b",
          pass,selectors[i],cms_count,selectors[i] < cms_count,
          response[OCP_OFF_IFS_REGION_TYPE],expected_type,compared_type,synthetic_type_fault),
          UVM_NONE)
        if (response[OCP_OFF_IFS_REGION_TYPE] !== expected_type)
          `uvm_error("OCP_CMS_TYPE", $sformatf(
            "CMS=%0d count=%0d region type=%02h expected=%02h",
            selectors[i],cms_count,response[OCP_OFF_IFS_REGION_TYPE],expected_type))
        if (synthetic_type_fault && compared_type !== expected_type)
          `uvm_error("OCP_CMS_TYPE_CANARY", $sformatf(
            "Synthetic compared-value mutation, not native DUT-fault evidence: CMS=%0d actual=%02h compared=%02h expected=%02h",
            selectors[i],response[OCP_OFF_IFS_REGION_TYPE],compared_type,expected_type))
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
        if (pass == 0) begin
          selectors_seen[selectors[i]] = 1;
          selectors_checked++;
        end else valid_selectors_rechecked++;
      end
    end
    discovery_complete = 1;
  endtask

  virtual task ocp_do_check_host_completion();
    if (!discovery_complete || selectors_checked < 2 ||
        valid_selectors_rechecked != cms_count ||
        !selectors_seen[0] || !selectors_seen[cms_count-1] ||
        !selectors_seen[cms_count] || !selectors_seen[CMS_MAX_SELECTOR] ||
        (cms_count > 2 && !valid_interior_checked) ||
        (cms_count+1 < CMS_MAX_SELECTOR && !invalid_interior_checked) ||
        ($test$plusargs("usb_ocp_cms_discovery=type_fault") && !type_fault_applied))
      `uvm_fatal("OCP_CMS_DISCOVERY", "Required CMS discovery checks were not reached")
    for (int unsigned selected = 0; selected < cms_count; selected++)
      if (!selectors_seen[selected])
        `uvm_fatal("OCP_CMS_DISCOVERY", $sformatf("Advertised CMS=%0d was not checked",selected))
    `uvm_info("OCP_CMS_DISCOVERY", $sformatf(
      "Completed selectors=%0d count=%0d valid_rechecked=%0d synthetic_type_fault=%0b; image recovery finished",
      selectors_checked,cms_count,valid_selectors_rechecked,type_fault_applied), UVM_NONE)
  endtask
endclass
