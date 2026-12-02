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
// Description: USB EP-config upper-word coverage test (Full Speed)
//
//  Programs EP1 descriptors through the UPPER 32-bit word of the 64-bit
//  EP-config DMA word (usb_ep_config_handler, C_DATAWIDTH=64, addr bit 2 = 1):
//    - EP1 OUT upper word (list offset 0x14): active (bit 31), toggle reset
//      (bit 28), nbytes override [22:16].
//    - EP1 IN upper word (list offset 0x1C): same fields, plus the case with
//      active=0 which reloads the non-ISO max packet size (FS/HS table).
//  The entries are written before the hub is connected, then restored to
//  zero. The host runs the plain GetHubDescriptor sequence; the test passes
//  if enumeration is unaffected. Readbacks are logged, not checked, because
//  the read-back encoding of the EP-config table is not a firmware contract.
//
//  Boots the MCU, initializes the USB device controller (EP list, SRAM
//  buffers, DEVCMDSTAT) in Full-Speed mode via boot_usb_core_fs(), then
//  brings up Caliptra core. Polls for SETUP packets from the UVM VIP host and
//  handles control transfers via the USB driver library.
//
//  This is the same event loop as caliptra_ss_usb_init. The protocol
//  exercised by this test (hub-class GET_DESCRIPTOR for the Hub Class
//  Descriptor, bDescriptorType 0x29) is handled inside the shared usb.c
//  control-transfer dispatcher: the hub-composite IP returns the 9-byte Hub
//  Class Descriptor from its ROM. No test-specific firmware logic is needed
//  here beyond the standard poll loop. The Hub Class Descriptor is
//  speed-independent, so the returned bytes are identical to the HS variant.
//
//  Full-Speed difference from caliptra_ss_usb_hs_dev_ep_config_upper_word.c:
//   - Brings up the USB core with boot_usb_core_fs() (sets DEVCMDSTAT.PFSC,
//     bit 21) so the device suppresses the K-chirp and the link negotiates and
//     stays at full speed for the FS-only host VIP (high_speed_capable=0).

#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lib.h"
#include "usb.h"
#include "stdint.h"
#include "veer-csr.h"
// Including mcu_isr.h is what makes the build system compile and link
// mcu_isr.o for this test (see tools/scripts/Makefile).
#include "mcu_isr.h"

#define USB_POLL_TIMEOUT 20000

volatile char* stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;

// Storage for the symbols the ISR library declares extern.
volatile uint32_t intr_count;
volatile mcu_intr_received_s mcu_intr_rcv = {0};


#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif


void main (void) {

    uint32_t reg_data;
    uint32_t poll_count;
    uint32_t transfers_handled = 0;
    uint32_t usb_events;


    VPRINTF(LOW, "=================\nMCU: USB fs ep_config_upper_word test\n=================\n\n");

    // Standard MCU boot sequence
    boot_mcu();

    // Initialize USB device controller BEFORE Caliptra bringup.
    // USB PHY and pull-up need time to settle while Caliptra boots.
    // boot_usb_core_fs() calls usb_hub_init_and_connect() internally, which
    // programs the HUB RAM descriptors and sets HUB_EN only (HUB_CONNECT is
    // deliberately deferred - see the usb_hub_connect() call below). The _fs
    // variant also sets DEVCMDSTAT.PFSC (bit 21) so the device suppresses the
    // K-chirp and the link stays at full speed for the FS-only host VIP.
    boot_usb_core_fs();

    // --- EP-config upper-word writes (64-bit EP-config DMA word, bit 2 = 1) ---
    {
        uint32_t i;
        uint32_t base = USB_DMA_BASE_ADDR + USB_SRAM_EP_LIST_OFFSET;
        uint32_t up_out = base + 0x14u;   // EP1 OUT, upper word
        uint32_t up_in  = base + 0x1Cu;   // EP1 IN,  upper word
        uint32_t act_tr = (1u << 31) | (1u << 28);
        for (i = 0; i < 8; i++) {
            uint32_t nb = (i * 9u) & 0x7Fu;           // nbytes [22:16]
            lsu_write_32(up_out, act_tr | (nb << 16));
            lsu_write_32(up_in,  act_tr | (nb << 16));
            lsu_write_32(up_out, (nb << 16));         // active=0, TR=0
            lsu_write_32(up_in,  (nb << 16));         // IN with active=0 path
            lsu_write_32(up_in,  (1u << 31) | (nb << 16));
        }
        VPRINTF(LOW, "MCU: EP1 OUT upper rb = 0x%x, IN upper rb = 0x%x\n",
                lsu_read_32(up_out), lsu_read_32(up_in));
        lsu_write_32(up_out, 0u);
        lsu_write_32(up_in,  0u);
    }

    // Enable the USB interrupt (PIC vector 3) now that boot_usb_core_fs() has
    // programmed INTEN and cleared any stale INTSTAT bits.
    // Deliberately not init_interrupts(): that routine also writes the MCI
    // and I3C interrupt registers, and this early its I3C write to
    // 0x200040a8 does not complete, stalling the LSU pipeline before
    // mstatus.MIE is set. init_usb_interrupts() touches only vector 3.
    intr_count = 0;
    init_usb_interrupts();

    // Caliptra core bringup

    mcu_cptra_advance_brkpoint();
    mcu_cptra_user_init();
    mcu_cptra_poll_mb_ready();

    // USBDC0's own EP list/DEVCMDSTAT/DCON are now fully programmed (end
    // of boot_usb_core_hub()), so it is safe to connect the hub upstream:
    // usb_hub_connect() sets HUB_CONNECT, per the reference
    // BFM two-phase sequencing. Only after this call
    // will the host see the hub on the bus and begin enumerating its
    // downstream port (where USBDC0 is attached).
    usb_hub_connect();

    VPRINTF(LOW, "MCU: Caliptra core ready, entering USB event loop\n");

    // Read initial USB state
    reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
    VPRINTF(LOW, "MCU: USB DEVCMDSTAT = 0x%x\n", reg_data);
    reg_data = lsu_read_32(USB_DEV_INTSTAT);
    VPRINTF(LOW, "MCU: USB INTSTAT = 0x%x\n", reg_data);


    // --- Main USB event loop: poll for SETUP packets ---
    for (poll_count = 0; poll_count < USB_POLL_TIMEOUT; poll_count++) {

        // Direct DEVCMDSTAT poll for bus reset (fallback - INTSTAT may not report DEV_INT)
        usb_handle_bus_reset();

        // Drain the ISR event vector. service_usb_intr() already read and
        // acknowledged INTSTAT, so the foreground loop must not touch INTSTAT
        // itself. Atomically snapshot and clear the whole event vector.
        usb_events = usb_event_vector_take(&mcu_intr_rcv.usb);

        // Check for device-level interrupts (bus reset, connect change)
        if (usb_events & DEV0_CSR_INTSTAT_DEV_INT_MASK) {

            uint32_t cmd = lsu_read_32(USB_DEV_DEVCMDSTAT);
            VPRINTF(LOW, "MCU: DEV_INT - DEVCMDSTAT = 0x%x\n", cmd);
            if (cmd & DEV0_CSR_DEVCMDSTAT_DRES_C_MASK) {
                usb_handle_bus_reset();
            }
            // No INTSTAT write here: service_usb_intr() already cleared it.
        }

        // Check for EP0 OUT interrupt (SETUP or data)
        if (usb_events & DEV0_CSR_INTSTAT_EP0OUT_MASK) {
            uint32_t cmd = lsu_read_32(USB_DEV_DEVCMDSTAT);

            if (cmd & DEV0_CSR_DEVCMDSTAT_SETUP_MASK) {
                // NOTE: do NOT VPRINTF before usb_handle_control_transfer.
                // Each VPRINTF adds ~1-2us; the host VIP gives up on IN
                // polling ~5us after the SETUP ACK. Logging is done inside
                // the handler AFTER the SETUP bit is cleared.
                usb_handle_control_transfer();
                transfers_handled++;
            } else {
                // Status-stage ZLP OUT for a control-read completed (no
                // SETUP set). HW cleared ACTIVE on the EP0 OUT descriptor;
                // re-arm it so the next SETUP packet is received instead
                // of NAK'd. Matches BFM:
                // dma_write32(EP0_OUT_DESC, 0xa0000000). Without this the
                // hub-composite IP's EP-list SRAM keeps EP0 OUT disarmed
                // after the first status-stage ZLP and every subsequent
                // SETUP is silently dropped (checklist item 9).
                usb_ep0_arm_out();
            }
        }


        // Periodic diagnostic dump
        if (poll_count % 1000 == 0 && poll_count > 0) {
            uint32_t diag_cmd     = lsu_read_32(USB_DEV_DEVCMDSTAT);
            uint32_t diag_int     = lsu_read_32(USB_DEV_INTSTAT);
            uint32_t ep0_out      = lsu_read_32(USB_DEV_DMA_BASE_ADDR + USB_SRAM_EP_LIST_OFFSET + 0x000);
            uint32_t ep0_in_diag  = lsu_read_32(USB_DEV_DMA_BASE_ADDR + USB_SRAM_EP_LIST_OFFSET + 0x008);

            VPRINTF(LOW, "MCU: [poll %d] DEVCMDSTAT=0x%x INTSTAT=0x%x EP0OUT=0x%x EP0IN=0x%x transfers=%d intr_cnt=%d\n",
                    poll_count, diag_cmd, diag_int, ep0_out, ep0_in_diag, transfers_handled, intr_count);
        }

        // No mcu_sleep here: the event vector check is a single DCCM load, so the
        // loop stays tight and USB events are picked up within ~1us of the
        // interrupt being taken.

    }

    // Report final state
    reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
    VPRINTF(LOW, "MCU: USB DEVCMDSTAT final = 0x%x\n", reg_data);
    reg_data = lsu_read_32(USB_DEV_INFO);
    VPRINTF(LOW, "MCU: USB INFO final = 0x%x\n", reg_data);

    VPRINTF(LOW, "MCU: USB fs ep_config_upper_word test - transfers handled: %d\n", transfers_handled);

    VPRINTF(LOW, "MCU: USB fs ep_config_upper_word test - halting\n");
    csr_write_mpmc_halt();
}

// File contains AI-generated response based on internal company sources
