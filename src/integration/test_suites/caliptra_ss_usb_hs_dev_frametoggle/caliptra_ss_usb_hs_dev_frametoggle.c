//********************************************************************************
// SPDX-License-Identifier: Apache-2.0
//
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
// Description: USB frame/microframe toggle output test for the Caliptra
//              Subsystem (high speed, USBDC0).
//
//  Purpose:
//  Exercise the cptra_ss_usb_frametoggle_o primary output of caliptra_ss_top.
//  Per docs/CaliptraSSIntegrationSpecification.md that pin is the "USB
//  frame/microframe timing toggle. Toggles every 1 ms at full speed or 125 us
//  at high speed. If SOF is not seen, a timer will force the signal to
//  toggle." It is driven from the u_hub_compound USB_FrameToggle output.
//
//  This firmware is pure stimulus: it brings the USB device controller up
//  behind the compound hub at high speed and then idles long enough for the
//  frame timer to produce several microframe toggles. It cannot check the
//  output itself - the toggle is a pin, not a register, and there is no
//  firmware-visible frame-toggle status bit. The verdict is therefore owned
//  entirely by the testbench:
//    - caliptra_ss_usb_frametoggle_checker.sv proves the pin toggles, that the
//      interval is a 125 us high speed microframe, and that each edge follows
//      an SOF token on the UTMI receive bus. Enabled by
//      +usb_frametoggle_check, which is carried by both
//      caliptra_ss_usb_hs_dev_frametoggle.mk and the plusargs list of
//      caliptra_ss_usb_hs_dev_frametoggle.yml.
//    - caliptra_ss_usb_sva CHK_USB_FRAMETOGGLE_COMPOUND / _UNKNOWN prove the
//      structural path from the pin down to u_hub_compound USB_FrameToggle.
//
//  High speed is required for the 125 us expectation to hold: the UVM test
//  leaves high_speed_capable = 1 so the VIP drives the HS chirp, firmware uses
//  boot_usb_core_hub() (no DEVCMDSTAT.PFSC, so the device participates in the
//  chirp), and the host sequence additionally asserts DEVCMDSTAT.Speed reads
//  HIGH_SPEED at the end of the window. A silent fallback to full speed would
//  otherwise show up only as a confusing 1000 us period failure.
//
//  Boot order: boot MCU -> boot USB device controller behind the hub (hub
//  bring-up phase 1: HUB RAM + HUB_EN, then program USBDC0) ->
//  usb_hub_connect() (phase 2: HUB_CONNECT, now that USBDC0 is programmed) ->
//  bring up Caliptra core -> idle so the frame timer keeps running for the
//  whole of the checker's observation window.

#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lib.h"
#include "usb.h"
#include "stdint.h"
#include "veer-csr.h"

// Number of idle poll iterations to keep the link up while the TB frametoggle
// checker observes the output.
//
// Sizing: the host sequence holds an 800 us observation window (see
// obs_window_us in caliptra_ss_usb_hs_dev_frametoggle_sequence.svh), which is
// about 6 high speed microframes. This loop must outlast that window,
// otherwise firmware halts first, the sequence never triggers the
// observation-window-done event and the checker's completeness guard never
// runs - which would let unevaluated checks pass silently (see
// docs/handover/claude_md/16_usb_silent_fail_verdict_gap.md). The value is
// scaled up from the 4000 iterations the hs_clock test uses for its 60 us
// window, with margin.
#define USB_FRAMETOGGLE_IDLE_ITERS 20000

// Progress log interval for the idle loop, in iterations. 40000 / 2000 gives
// 20 periodic messages, the same interval the nbyte tests use, so the log
// shows the loop advancing without the MCU debug-out traffic becoming a
// significant part of the simulation.
#define USB_FRAMETOGGLE_LOG_INTERVAL 2000

volatile char* stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;

#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif


void main (void) {

    uint32_t reg_data;

    VPRINTF(LOW, "=================\nMCU: USB frame toggle test (HS, dev0)\n=================\n\n");

    // Standard MCU boot sequence.
    boot_mcu();

    // Bring the USB device controller up behind the compound hub at high
    // speed. boot_usb_core_hub() performs hub bring-up phase 1 (HUB RAM
    // programming + HUB_EN) and then programs USBDC0. DEVCMDSTAT.PFSC is NOT
    // set, so the device controller participates in the HS chirp handshake and
    // the link negotiates high speed - which is what makes the expected frame
    // toggle period 125 us rather than 1 ms.
    boot_usb_core_hub();

    // Hub bring-up phase 2: assert HUB_CONNECT now that USBDC0 is fully
    // programmed, so the upstream host can see the hub. Without this the host
    // never sees anything on the bus, no SOF is ever received, and the frame
    // toggle never moves.
    usb_hub_connect();

    // Caliptra core bringup.
    mcu_cptra_advance_brkpoint();
    mcu_cptra_user_init();
    mcu_cptra_poll_mb_ready();

    VPRINTF(LOW, "MCU: Caliptra core ready, USB link up. Idling for frame toggle checker.\n");

    reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
    VPRINTF(LOW, "MCU: USB DEVCMDSTAT = 0x%x\n", reg_data);
    // SPEED is read-only status; log the negotiated speed for diagnostic use.
    // The pass/fail check on this field is done TB-side by the host sequence
    // through usb_data_check_api.check_device_speed("dev0", 2'b10).
    VPRINTF(LOW, "MCU: USB negotiated SPEED field = 0x%x\n",
            (reg_data & DEV0_CSR_DEVCMDSTAT_SPEED_MASK) >> DEV0_CSR_DEVCMDSTAT_SPEED_LOW);
    // CHIP_ID = INFO[31:16] = {MAJREV, MINREV}. Checked here in firmware
    // because VCS cannot cross-module-reference the VHDL generics that drive
    // those bytes (Error-[VHDLXMRE-NS]); a mismatch fails the test.
    usb_check_chip_id(USB_DEV_INFO_CHIP_ID_EXP);

    // Idle loop: keep the device enabled, and the frame timer running, while
    // the TB checker samples cptra_ss_usb_frametoggle_o. Also service any bus
    // reset so the link does not drop out mid-window, which would stop SOF
    // reception and stall the toggle.
    for (uint32_t i = 0; i < USB_FRAMETOGGLE_IDLE_ITERS; i++) {
        usb_handle_bus_reset();

        // Periodic progress log, same shape as the nbyte tests. DEVCMDSTAT is
        // read only on a logging iteration so the loop body stays cheap; it
        // shows at a glance how far the loop has advanced, whether the link is
        // still enabled and at what speed, while the TB checker samples the
        // output.
        if ((i % USB_FRAMETOGGLE_LOG_INTERVAL) == 0 && i > 0) {
            reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
            VPRINTF(LOW, "MCU: [idle %d/%d] DEVCMDSTAT=0x%x SPEED=0x%x\n",
                    i, USB_FRAMETOGGLE_IDLE_ITERS, reg_data,
                    (reg_data & DEV0_CSR_DEVCMDSTAT_SPEED_MASK) >> DEV0_CSR_DEVCMDSTAT_SPEED_LOW);
        }
    }

    reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
    VPRINTF(LOW, "MCU: USB DEVCMDSTAT final = 0x%x\n", reg_data);
    VPRINTF(LOW, "MCU: USB frame toggle test - halting\n");
    csr_write_mpmc_halt();
}

// File contains AI-generated response based on internal company sources
