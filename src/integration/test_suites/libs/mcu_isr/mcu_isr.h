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
//
// ---------------------------------------------------------------------
// File: mcu_isr.h
// Description:
//     Provides function declarations for use by external test files, so
//     that the ISR functionality may behave like a library.
//
//     This header file includes inline function definitions for event and
//     test-specific interrupt service behavior, so it may be copied and
//     modified for each test if non-default behavior is required.
// ---------------------------------------------------------------------

#ifndef MCU_ISR_H
    #define MCU_ISR_H

#define EN_ISR_PRINTS 1

#include "caliptra_ss_defines.h"
#include "caliptra_ss_lib.h"
#include "riscv_hw_if.h"
#include "veer-csr.h"
#include <stdint.h>
#include "printf.h"
// usb.h supplies the USB_DEV_* register aliases used by service_usb_intr().
// Those aliases resolve to USBDC0 or USBDC1 according to the compile time
// USB_DEV_SEL switch, so the handler follows whichever device the test builds
// for. usb is a COMP_LIB, so this header is always present in the build dir.
#include "usb.h"


/* --------------- symbols/typedefs --------------- */
typedef struct {
    uint32_t mci_error0;
    uint32_t mci_error1;
    uint32_t mci_notif0;
    uint32_t mci_notif1;
    uint32_t i3c; // FIXME sub-banks of vectors
    uint32_t usb; // Sticky OR of the USBDC0 (device0) INTSTAT bits observed by the ISR
#ifdef USB_HUB_COMPOUND_DEV1_IRQ
    uint32_t usb_dev1; // Sticky OR of the USBDC1 (device1) INTSTAT bits observed by the ISR
#endif
    uint32_t bfm0;

    uint32_t bfm1;
    uint32_t bfm2;
    uint32_t bfm3;
    uint32_t bfm4;
    uint32_t bfm5;
    uint32_t bfm6;
    uint32_t bfm7;
} mcu_intr_received_s;
extern volatile mcu_intr_received_s mcu_intr_rcv;

//////////////////////////////////////////////////////////////////////////////
// Function Declarations
//

// Performs all the CSR setup to configure and enable vectored external interrupts
void init_interrupts(void);

// Minimal variant for USB only tests. Configures the core CSRs and the PIC and
// enables PIC vector 3 (USB) alone. Unlike init_interrupts() it does not write
// any MCI or I3C register, so it is safe in a testbench where those blocks are
// held in reset or are otherwise unreachable on the bus.
void init_usb_interrupts(void);

// These inline functions are used to insert event-specific functionality into the
// otherwise generic ISR that gets laid down by the parameterized macro "nonstd_veer_isr"
inline void service_mci_intr() {
    uint32_t sts_err, sts_ntf;
    uint32_t which = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR_GLOBAL_INTR_R);
    switch (which) {
        case MCI_REG_INTR_BLOCK_RF_ERROR_GLOBAL_INTR_R_AGG_STS0_MASK:
            sts_err = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR0_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR0_INTERNAL_INTR_R, sts_err);
            mcu_intr_rcv.mci_error0 |= sts_err;
            break;
        case MCI_REG_INTR_BLOCK_RF_ERROR_GLOBAL_INTR_R_AGG_STS1_MASK:
            sts_err = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR1_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR1_INTERNAL_INTR_R, sts_err);
            mcu_intr_rcv.mci_error1 |= sts_err;
            break;
        case MCI_REG_INTR_BLOCK_RF_ERROR_GLOBAL_INTR_R_AGG_STS1_MASK | MCI_REG_INTR_BLOCK_RF_ERROR_GLOBAL_INTR_R_AGG_STS0_MASK:
            sts_err = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR1_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR1_INTERNAL_INTR_R, sts_err);
            mcu_intr_rcv.mci_error1 |= sts_err;
            sts_err = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR0_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_ERROR0_INTERNAL_INTR_R, sts_err);
            mcu_intr_rcv.mci_error0 |= sts_err;
            break;
        default:
            VPRINTF(HIGH, "MCU: MCI error intr: 0x%x\n", which);
            break;
    }
    which = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF_GLOBAL_INTR_R);
    switch (which) {
        case MCI_REG_INTR_BLOCK_RF_NOTIF_GLOBAL_INTR_R_AGG_STS0_MASK:
            sts_ntf = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF0_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF0_INTERNAL_INTR_R, sts_ntf);
            mcu_intr_rcv.mci_notif0 |= sts_ntf;
            break;
        case MCI_REG_INTR_BLOCK_RF_NOTIF_GLOBAL_INTR_R_AGG_STS1_MASK:
            sts_ntf = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF1_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF1_INTERNAL_INTR_R, sts_ntf);
            mcu_intr_rcv.mci_notif1 |= sts_ntf;
            break;
        case MCI_REG_INTR_BLOCK_RF_NOTIF_GLOBAL_INTR_R_AGG_STS1_MASK | MCI_REG_INTR_BLOCK_RF_NOTIF_GLOBAL_INTR_R_AGG_STS0_MASK:
            sts_ntf = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF1_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF1_INTERNAL_INTR_R, sts_ntf);
            mcu_intr_rcv.mci_notif1 |= sts_ntf;
            sts_ntf = lsu_read_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF0_INTERNAL_INTR_R);
            /* Write 1 to Clear the pending interrupt */
            // TODO should handle on a per-intr basis
            lsu_write_32(SOC_MCI_TOP_MCI_REG_INTR_BLOCK_RF_NOTIF0_INTERNAL_INTR_R, sts_ntf);
            mcu_intr_rcv.mci_notif0 |= sts_ntf;
            break;
        default:
            VPRINTF(HIGH, "MCU: MCI notif intr: 0x%x\n", which);
            break;
    }
    if (!sts_err && !sts_ntf) {
        VPRINTF(ERROR,"bad mci_intr sts:%x %x\n", sts_err, sts_ntf);
        SEND_STDOUT_CTRL(0x1);
        while(1);
    }
}

inline void service_i3c_intr() {
    // TODO this ISR needs more logic for I3C interrupts
    uint32_t sts = lsu_read_32(SOC_I3CCSR_I3CBASE_INTR_STATUS) |
                   lsu_read_32(SOC_I3CCSR_PIOCONTROL_PIO_INTR_STATUS) |
                   lsu_read_32(SOC_I3CCSR_I3C_EC_STDBYCTRLMODE_STBY_CR_INTR_STATUS) |
                   lsu_read_32(SOC_I3CCSR_I3C_EC_TTI_INTERRUPT_STATUS);
    /* Write 1 to Clear the pending interrupt */
    // TODO

    // Status check
    if (sts == 0) {
        VPRINTF(ERROR,"bad i3c_intr sts:%x\n", sts);
        SEND_STDOUT_CTRL(0x1);
        while(1);
    }
}

inline void service_usb_intr() {
    // USB device controller interrupt, PIC vector 3.
    //
    // INTSTAT and INTEN share the same bit positions: EP0OUT is bit 0, EP0IN
    // bit 1, EP1OUT..EP5IN bits 2..11, FRAME_INT bit 30, DEV_INT bit 31. The
    // hardware IRQ line asserts only where status and enable are both set, so
    // "act" is exactly the set of bits currently driving the interrupt.
    //
    // USB_DEV_INTSTAT / USB_DEV_INTEN are the USB_DEV_SEL selected aliases, so
    // this handler tracks whichever device controller the test was built for.
    // Note that only USBDC0's IRQ is wired to ext_int[3] in caliptra_ss_top.sv
    // today; dev1_usb_irq is still unconnected, so a USB_DEV_SEL=1 build will
    // configure the vector but never receive one.
    uint32_t sts = lsu_read_32(USB_DEV_INTSTAT);
    uint32_t en  = lsu_read_32(USB_DEV_INTEN);
    uint32_t act = sts & en;

    // Publish to the foreground loop before acknowledging, so a re-entry
    // cannot observe a cleared source with the flag not yet set.
    mcu_intr_rcv.usb |= act;

    // Write 1 to Clear only the bits being acknowledged. Masked-but-pending
    // bits are left alone for firmware that polls them directly. The PIC
    // gateway for this vector is active-high level, so the source must be
    // cleared here or the interrupt refires immediately on return.
    lsu_write_32(USB_DEV_INTSTAT, act);

    // No enabled source pending means the vector fired spuriously, which
    // points at the PIC wiring or the gateway configuration rather than USB.
    if (act == 0) {
        VPRINTF(ERROR, "bad usb_intr sts:%x en:%x\n", sts, en);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }
}

#ifdef USB_HUB_COMPOUND_DEV1_IRQ
inline void service_usb_dev1_intr() {
    // USBDC1 (device1) interrupt, PIC vector 6 (CSS_MCU0_VEER_INTR_VEC_USB_DEV1).
    //
    // This is the usb_hib_compound dual device path. dev1_usb_irq is not wired
    // to the PIC in caliptra_ss_top.sv; the testbench loops the top level
    // output cptra_ss_usb_dev1_irq_o back onto cptra_ss_mcu_ext_int[6]. Device0
    // keeps its own vector 3 (service_usb_intr), so the two controllers are
    // serviced independently.
    //
    // Unlike service_usb_intr(), this handler must NOT use the USB_DEV_*
    // aliases: those resolve to a single controller chosen at compile time by
    // USB_DEV_SEL. A dual device image addresses BOTH apertures, so device1 is
    // read at its fixed base SOC_USB_DEV1_CSR_BASE_ADDR regardless of
    // USB_DEV_SEL. INTSTAT is at offset 0x20 and INTEN at 0x24 for both
    // controllers (same register map).
    const uintptr_t dev1_intstat = (uintptr_t)SOC_USB_DEV1_CSR_BASE_ADDR + 0x20u;
    const uintptr_t dev1_inten   = (uintptr_t)SOC_USB_DEV1_CSR_BASE_ADDR + 0x24u;

    uint32_t sts = lsu_read_32(dev1_intstat);
    uint32_t en  = lsu_read_32(dev1_inten);
    uint32_t act = sts & en;

    // Publish before acknowledging, same ordering rationale as device0.
    mcu_intr_rcv.usb_dev1 |= act;

    // Write 1 to Clear the acknowledged bits. The vector 6 gateway is active
    // high level, so the source must be cleared here or it refires on return.
    lsu_write_32(dev1_intstat, act);

    if (act == 0) {
        VPRINTF(ERROR, "bad usb_dev1_intr sts:%x en:%x\n", sts, en);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }
}
#endif // USB_HUB_COMPOUND_DEV1_IRQ

inline void service_bfm_intr() {
    uint32_t vec;

    __asm__ volatile ("csrr    %0, %1"
                      : "=r" (vec)  /* output : register */
                      : "i" (VEER_CSR_MEIHAP) /* input : immediate */
                      : /* clobbers: none */);
    vec >>= 2;
    vec &= 0xff;
    if (vec < 32) {
        mcu_intr_rcv.bfm0 |= 1 << vec;
    } else if (vec < 64) {
        mcu_intr_rcv.bfm1 |= 1 << (vec-32);
    } else if (vec < 96) {
        mcu_intr_rcv.bfm2 |= 1 << (vec-64);
    } else if (vec < 128) {
        mcu_intr_rcv.bfm3 |= 1 << (vec-96);
    } else if (vec < 160) {
        mcu_intr_rcv.bfm4 |= 1 << (vec-128);
    } else if (vec < 192) {
        mcu_intr_rcv.bfm5 |= 1 << (vec-160);
    } else if (vec < 224) {
        mcu_intr_rcv.bfm6 |= 1 << (vec-192);
    } else if (vec < 256) {
        mcu_intr_rcv.bfm7 |= 1 << (vec-224);
    }
    lsu_write_32(SOC_MCI_TOP_MCI_REG_DEBUG_OUT, (vec << 8) | TB_CMD_TOGGLE_EXT_INT);
}

#endif //MCU_ISR_H

// File contains AI-generated response based on internal company sources
