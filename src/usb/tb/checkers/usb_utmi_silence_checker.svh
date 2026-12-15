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

// Checks DUT transmit silence at the existing public 8-bit UTMI MAC interface.
// TXValid indicates offered transmit data; no packet decoder or TXReady
// qualification is needed. Native expected-timeout setup alone does not
// establish actual DUT silence. Corrupt-PID rejection therefore requires this
// independent scoped checker. The scenario controls its observation window
// independently of native configuration duration.
class usb_utmi_silence_checker extends uvm_object;
  `uvm_object_utils(usb_utmi_silence_checker)

  protected virtual svt_usb_if observed_if;
  protected process watcher;
  protected bit armed;
  protected bit activity_seen;
  protected bit waived;
  protected string interval_label;
  // usb2 functionality that explains activity in this window (for example "chipsalliance/usb2#182").
  // Empty: activity is always a failure. Set: see usb2_known_behavior.
  string usb2_behavior;

  // Create an inactive observer; start_window supplies its public interface and context.
  function new(string name = "usb_utmi_silence_checker");
    super.new(name);
  endfunction

  // Latch/report a failed silence predicate once, without driving the interface.
  protected function void record_activity();
    if (!activity_seen && !waived) begin
      activity_seen = 1'b1;
      if (usb2_behavior != "") begin
        activity_seen = usb2_known_behavior("USB_UTMI_SILENCE", usb2_behavior,
          $sformatf("%s: DUT UTMI TXValid did not remain known zero", interval_label));
        waived = !activity_seen;
      end else begin
        `uvm_error("USB_UTMI_SILENCE", $sformatf("%s: DUT UTMI TXValid did not remain known zero (activity or X/Z)", interval_label))
      end
    end
  endfunction

  // Include already-asserted or unknown TXValid at the window boundaries.
  protected function void check_txvalid();
    if (!(observed_if.utmi_dut_mac_if.TXValid === 1'b0)) record_activity();
  endfunction

  // Start the level-sensitive watcher before arming; return only after it has started.
  virtual task start_window(virtual svt_usb_if vif, string label);
    if (armed || watcher != null || observed_if != null || vif == null) begin
      `uvm_fatal("USB_UTMI_SILENCE", "Silence observer requires an idle checker and a nonnull UTMI interface")
      return;
    end
    observed_if = vif;
    interval_label = label;
    activity_seen = 1'b0;
    waived = 1'b0;
    fork
      begin
        watcher = process::self();
        wait (armed && !(observed_if.utmi_dut_mac_if.TXValid === 1'b0));
        record_activity();
      end
    join_none
    // The blocking wait starts the child and establishes observation before stimulus.
    wait (watcher != null);
    armed = 1'b1;
    check_txvalid();
    `uvm_info("USB_UTMI_SILENCE", $sformatf("Armed %s: watching DUT TXValid continuously, independent of TXReady", interval_label), UVM_LOW)
  endtask

  // Sample the boundary, stop only this watcher, and fail any activity before allowing clean traffic.
  virtual function void finish_window();
    if (!armed || watcher == null) begin
      `uvm_fatal("USB_UTMI_SILENCE", "Cannot finalize a silence interval that was not started")
      return;
    end
    check_txvalid();
    armed = 1'b0;
    watcher.kill();
    watcher = null;
    observed_if = null;
    if (activity_seen) begin
      `uvm_fatal("USB_UTMI_SILENCE", $sformatf("%s failed: DUT UTMI transmit activity or X/Z was observed", interval_label))
      return;
    end
    `uvm_info("USB_UTMI_SILENCE", $sformatf("%s complete: TXValid remained known zero; watcher stopped/disarmed", interval_label), UVM_LOW)
  endfunction
endclass
