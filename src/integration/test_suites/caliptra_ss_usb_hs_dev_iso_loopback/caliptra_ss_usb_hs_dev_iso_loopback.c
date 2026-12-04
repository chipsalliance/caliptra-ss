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
// Description: USB HS device isochronous loopback with a build-time transfer
//              size. Single iteration: EP2 ISO OUT of ISO_XFER_BYTES, check,
//              then EP2 ISO IN of the same number of bytes (inverted data).
//
// The size is passed at build time (see the suite yml):
//   BUILD_CFLAGS="-DISO_XFER_BYTES=<0..3072>"
// and must always be changed together with the testbench plusarg
//   +usb_iso_size=<same value>
//
// One shared SRAM buffer is used for both directions (OUT writes it, firmware
// checks and inverts it in place, IN reads it), because separate OUT and IN
// buffers of 3072 bytes do not fit in the 4 KB USB SRAM.
//
// Transaction splitting (up to 3 x 1024 bytes per microframe) is done by the
// device logic from NBYTES[11:10] of the EP command/status entry; the
// firmware only programs the total NBYTES.
//
// NXP IP_3511HS EP command/status entry bit fields (Integration Guide 4.2.3):
//   [31] A   = Active
//   [26] T   = 1 for periodic (isochronous/interrupt) on OUT entries
//   [27] RF  = 0 for isochronous (when T=1)
//   [25:11]  = NBytes
//   [10:0]   = AddrOffset (buffer byte address >> 6)
//   NOTE: bit 26 on IN entries is the data Toggle bit, NOT the Type bit.

#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lib.h"
#include "usb.h"
#include "stdint.h"
#include "veer-csr.h"

#ifndef ISO_XFER_BYTES
#define ISO_XFER_BYTES                1024u
#endif

#if (ISO_XFER_BYTES > 3072u)
#error "ISO_XFER_BYTES must be in the range 0..3072"
#endif

#define USB_POLL_TIMEOUT              200000

// Shared OUT/IN buffer: 0x400..0xFFF (3072 bytes).
#define USB_SRAM_ISO_BUF_OFFSET       0x400u

// EP command/status list offsets for EP2.
//   EP(n) OUT Buffer 0 at 0x10 * (2*n)
//   EP(n) IN  Buffer 0 at 0x10 * (2*n) + 8
#define USB_EP_LIST_EP2_OUT_OFFSET      0x020u
#define USB_EP_LIST_EP2_IN_BUF0_OFFSET  0x028u

// Number of poll iterations the firmware keeps serving after arming IN so
// that the VIP can read all IN packets (about 157 ns per iteration).
#define IN_SERVE_WINDOW_ITERS         20000u

volatile char* stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;

#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

static void usb_ep2_out_arm(void) {
    uint32_t ep2_out = USB_EP_ENTRY_ACTIVE
                     | USB_EP_ENTRY_TYPE_PERIODIC
                     | USB_EP_ENTRY_RF_ISO
                     | USB_EP_ENTRY_NBYTES(ISO_XFER_BYTES)
                     | USB_EP_ENTRY_ABS_ADDR(USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET);
    lsu_write_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_OUT_OFFSET, ep2_out);

    uint32_t inten = lsu_read_32(SOC_USB_COMBO_DEV0_CSR_INTEN);
    lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTEN, inten | DEV0_CSR_INTSTAT_EP2OUT_MASK);
    VPRINTF(LOW, "MCU: EP2 OUT (ISO) armed for %d bytes\n", ISO_XFER_BYTES);
}

// Arm EP2 IN from the shared buffer, single entry carrying the whole size.
// No Type bit on IN entries (bit 26 is the toggle). ISO IN has no host ACK, so
// the hardware does not set INTSTAT EP2IN nor clear Active: do not wait on them.
static void usb_ep2_in_arm(void) {
    uint32_t ep2_in = USB_EP_ENTRY_ACTIVE
                    | USB_EP_ENTRY_NBYTES(ISO_XFER_BYTES)
                    | USB_EP_ENTRY_ABS_ADDR(USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET);
    lsu_write_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_IN_BUF0_OFFSET, ep2_in);
    VPRINTF(LOW, "MCU: EP2 IN (ISO) armed for %d bytes\n", ISO_XFER_BYTES);
}

// Pattern sent by the host: byte[i] = i % 256. Returns the error count and
// inverts the buffer in place (255 - x == ~x) so it becomes the IN payload.
static uint32_t usb_check_and_invert(void) {
    uint32_t errors = 0;
    for (uint32_t i = 0; i < ISO_XFER_BYTES; i += 4) {
        uint32_t addr = USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET + i;
        uint32_t w    = lsu_read_32(addr);
        for (uint32_t b = 0; b < 4u && (i + b) < ISO_XFER_BYTES; b++) {
            uint8_t actual   = (uint8_t)((w >> (8u * b)) & 0xFFu);
            uint8_t expected = (uint8_t)((i + b) % 256u);
            if (actual != expected) {
                if (errors < 8)
                    VPRINTF(LOW, "MCU: OUT MISMATCH byte[%d]: got 0x%02x exp 0x%02x\n",
                            i + b, actual, expected);
                errors++;
            }
        }
        lsu_write_32(addr, ~w);
    }
    return errors;
}

void main(void) {
    uint32_t reg_data;
    uint32_t poll_count;
    bool     ep2_out_armed = false;
    bool     out_done      = false;
    bool     all_done      = false;
    uint32_t wait_start    = 0;

    VPRINTF(LOW,
        "=================\nMCU: USB HS device ISO loopback test (%d bytes)\n=================\n\n",
        ISO_XFER_BYTES);

    boot_mcu();
    boot_usb_core_hub();
    usb_hub_connect();
    mcu_cptra_advance_brkpoint();
    mcu_cptra_user_init();
    mcu_cptra_poll_mb_ready();

    VPRINTF(LOW, "MCU: Caliptra ready, entering USB event loop\n");

    for (poll_count = 0; poll_count < USB_POLL_TIMEOUT && !all_done; poll_count++) {

        usb_handle_bus_reset();
        reg_data = lsu_read_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT);

        if (reg_data & DEV0_CSR_INTSTAT_DEV_INT_MASK) {
            uint32_t cmd = lsu_read_32(SOC_USB_COMBO_DEV0_CSR_DEVCMDSTAT);
            if (cmd & DEV0_CSR_DEVCMDSTAT_DRES_C_MASK) {
                usb_handle_bus_reset();
                ep2_out_armed = false;
            }
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_DEV_INT_MASK);
        }

        if (reg_data & DEV0_CSR_INTSTAT_EP0OUT_MASK) {
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_EP0OUT_MASK);
            uint32_t cmd = lsu_read_32(SOC_USB_COMBO_DEV0_CSR_DEVCMDSTAT);
            if (cmd & DEV0_CSR_DEVCMDSTAT_SETUP_MASK) {
                usb_handle_control_transfer();
                if (!ep2_out_armed && !out_done) {
                    usb_ep2_out_arm();
                    ep2_out_armed = true;
                }
            }
        }

        if (reg_data & DEV0_CSR_INTSTAT_EP0IN_MASK) {
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_EP0IN_MASK);
        }

        if (ep2_out_armed && (reg_data & DEV0_CSR_INTSTAT_EP2OUT_MASK)) {
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_EP2OUT_MASK);

            uint32_t entry    = lsu_read_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_OUT_OFFSET);
            uint32_t residual = (entry >> 11) & 0x7FFFu;
            uint32_t received = ISO_XFER_BYTES - residual;
            VPRINTF(LOW, "MCU: EP2 ISO OUT done - received %d of %d bytes (residual=%d)\n",
                    received, ISO_XFER_BYTES, residual);

            uint32_t errors = usb_check_and_invert();
            if (errors == 0 && received == ISO_XFER_BYTES)
                VPRINTF(LOW, "MCU: ISO OUT data check PASSED (%d bytes)\n", ISO_XFER_BYTES);
            else
                VPRINTF(LOW, "MCU: ISO OUT data check FAILED (%d errors, received %d/%d)\n",
                        errors, received, ISO_XFER_BYTES);

            ep2_out_armed = false;
            out_done      = true;
            usb_ep2_in_arm();
            wait_start = poll_count;
        }

        if (out_done && (poll_count - wait_start) >= IN_SERVE_WINDOW_ITERS) {
            all_done = true;
        }
    }

    if (out_done)
        VPRINTF(LOW, "MCU: USB HS dev ISO loopback (%d bytes) - OUT verified, IN data served\n",
                ISO_XFER_BYTES);
    else
        VPRINTF(LOW, "MCU: USB HS dev ISO loopback (%d bytes) - TIMEOUT waiting for EP2 OUT\n",
                ISO_XFER_BYTES);

    VPRINTF(LOW, "MCU: USB HS device ISO loopback test - halting\n");
    csr_write_mpmc_halt();
}
