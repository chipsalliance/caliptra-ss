// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A driver for axi_write_response_if, used when the testbench is acting as an AXI Manager that is
// accepting write responses.
//
// This will normally send an axi_write_response_item as a response to the sequencer. If sending the
// request is interrupted by a reset, this will instead return a axi_status_item with
// m_sending_complete == 0.

class axi_mgr_write_response_driver extends uvm_driver#(axi_response_accept_item,
                                                        uvm_sequence_item);
  `uvm_component_utils(axi_mgr_write_response_driver)

  local virtual axi_write_response_if m_vif;
  local axi_response_router           m_router;

  // True if the interface is currently in reset. Maintained by monitor_reset().
  //
  // At the very start of the simulation, rst_ni might be 'x or 'z. This isn't considered a "proper"
  // reset for m_in_reset (which only asserts on rst_ni === 0 and clears on rst_ni === 1); however,
  // is_req_aborted() also requires m_vif.rst_ni === 1'b1 so reset-edge or unknown-reset transfers
  // abort consistently with the valid-channel drivers.
  local bit m_in_reset;

  extern function new(string name, uvm_component parent);
  extern virtual task run_phase(uvm_phase phase);

  // Set m_vif. This must be called before run_phase.
  extern function void set_vif(virtual axi_write_response_if vif);

  // Set optional response router so queued pre-reset response tokens abort on epoch mismatch.
  extern function void set_response_router(axi_response_router router);

  // Returns true if the current request is aborted by active reset or a stale reset epoch.
  extern local function bit is_req_aborted();

  // Run forever, consuming and driving items from seq_item_port
  extern local task get_and_drive();

  // Run forever, tracking rst_ni and maintaining an in_reset class variable. Clears bready in the
  // clocking block when a reset is seen.
  extern local task monitor_reset();

  // A task that drives the axi_response_accept_item in the req class variable
  //
  // This returns when the response has been accepted, setting rsp to be an axi_write_response_item
  // with its contents. If there is a reset, the task returns early and sets rsp to be an
  // axi_status_item with m_sending_complete == 0.
  extern local task drive_req();
endclass

function axi_mgr_write_response_driver::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void axi_mgr_write_response_driver::set_vif(virtual axi_write_response_if vif);
  if (m_vif != null) begin
    `uvm_fatal(get_full_name(), "Cannot call set_vif: there is already an interface.")
    return;
  end

  if (vif.if_mode != dv_utils_pkg::Host) begin
    `uvm_fatal(get_full_name(),
               $sformatf("Cannot drive this interface: it has mode %0s, not Host.",
                         vif.if_mode.name()))
    return;
  end

  m_vif = vif;
endfunction

function void axi_mgr_write_response_driver::set_response_router(axi_response_router router);
  m_router = router;
endfunction

function bit axi_mgr_write_response_driver::is_req_aborted();
  return m_in_reset || (m_vif.rst_ni !== 1'b1) ||
         (m_router != null && req.m_check_reset_epoch &&
          (m_router.is_in_reset() || (m_router.get_reset_epoch() != req.m_expected_epoch)));
endfunction

task axi_mgr_write_response_driver::run_phase(uvm_phase phase);
  if (m_vif == null) begin
    `uvm_fatal(get_full_name(), "Cannot drive interface: vif is null.")
    return;
  end

  // Clear bready (we only wish to assert that we are ready if we are driving an item)
  m_vif.mgr_cb.bready <= 1'b0;

  fork
    get_and_drive();
    monitor_reset();
  join
endtask

task axi_mgr_write_response_driver::get_and_drive();
  forever begin
    seq_item_port.get_next_item(req);
    drive_req();
    seq_item_port.item_done(rsp);
  end
endtask

task axi_mgr_write_response_driver::monitor_reset();
  wait(!$isunknown(m_vif.rst_ni));
  m_in_reset = !m_vif.rst_ni;
  forever begin
    wait (m_vif.rst_ni);
    m_in_reset = 0;
    wait (!m_vif.rst_ni);
    m_in_reset = 1;
    m_vif.mgr_cb.bready <= 1'b0;
  end
endtask

task axi_mgr_write_response_driver::drive_req();
  // Create a default response, which is an axi_status_item with its default state
  // (m_sending_complete = 0). This will be overridden with an axi_write_response_item if a response
  // is read without an abort race.
  axi_status_item abort_rsp = axi_status_item::type_id::create("rsp");
  abort_rsp.set_id_info(req);
  rsp = abort_rsp;

  // If we are currently in reset or this token belongs to a stale reset epoch, abort immediately
  // without touching bready so short reset pulses cannot steal post-reset responses.
  if (is_req_aborted()) begin
    return;
  end

  fork : isolation_fork begin
    fork
      wait(m_in_reset);
      begin
        if (m_router != null && req.m_check_reset_epoch) begin
          m_router.wait_for_epoch_change(req.m_expected_epoch);
        end else begin
          wait(m_in_reset);
        end
      end
      begin
        axi_write_response_item response;

        @(m_vif.mgr_cb);

        // For the time until bvalid is asserted, obey req.m_ready_without_valid_pct and assert
        // bready for some fraction of the total time.
        while (m_vif.mgr_cb.bvalid !== 1'b1) begin
          m_vif.mgr_cb.bready <= $urandom_range(0, 99) < req.m_ready_without_valid_pct;
          @(m_vif.mgr_cb);
        end

        // At this point, bvalid has been asserted. If bready is true, the transfer has gone
        // through. If not, wait req.m_valid_to_ready_delay cycles before we assert ready.
        //
        // Read bready from the clocking block to see the last value we wrote. Practically speaking,
        // mgr_cb.bready will not be true unless we had at least one cycle in the loop above: we set
        // mgr_cb.bready <= 0 at the end of this task and also when a reset is seen in monitor_reset.
        if (m_vif.bready_internal !== 1'b1) begin
          repeat (req.m_valid_to_ready_delay) @(m_vif.mgr_cb);
          m_vif.mgr_cb.bready <= 1'b1;
          @(m_vif.mgr_cb);
        end

        // When we get here, we have finished accepting a response and we are at the end of a cycle
        // where bvalid and bready were asserted. Fill the response output variable with a sequence
        // item to represent the response that we have seen.
        response = axi_write_response_item::type_id::create("response");
        response.m_id   = m_vif.mgr_cb.bid & m_vif.bid_mask;
        response.m_resp = axi_write_response_item::bresp_e'(m_vif.mgr_cb.bresp & m_vif.bresp_mask);
        response.m_user = m_vif.mgr_cb.buser & m_vif.buser_mask;

        // Set rsp, which will pass the response back to the sequencer.
        if (!is_req_aborted()) begin
          rsp = response;
          rsp.set_id_info(req);
        end

        // Finally, clear bready (for next cycle).
        m_vif.mgr_cb.bready <= 1'b0;
      end
    join_any
    disable fork;
  end join
  if (is_req_aborted()) begin
    rsp = abort_rsp;
    m_vif.mgr_cb.bready <= 1'b0;
  end
endtask
