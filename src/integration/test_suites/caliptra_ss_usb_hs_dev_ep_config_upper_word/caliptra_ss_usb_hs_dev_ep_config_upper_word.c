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
// EP config handler upper-word coverage test.
//
// The usb_ep_config_handler is written by the USB-side DMA (descriptor
// write-back after a transfer), not by MCU stores to the EP list. The RAM
// is 64 bits wide, so the write-back of a buf0 descriptor (list offset
// 0x10/0x18) uses the lower word and the write-back of a buf1 descriptor
// (list offset 0x14/0x1C, addr bit 2 = 1) uses the upper word.
//
// To reach the upper-word branch EP1 OUT and EP1 IN are put in double-buffer
// mode (EPBUFCFG bits 2 and 3 = physical EP1 OUT/IN). The host then sends two
// 64-byte bulk OUT packets (buf0, then buf1) and reads two 64-byte bulk IN
// packets back (buf0, then buf1).
#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lib.h"
#include "usb.h"
#include "stdint.h"
#include "veer-csr.h"

#define USB_POLL_TIMEOUT 60000

/* EP list slots (EP1): OUT buf0/buf1, IN buf0/buf1 */
#define EP1_OUT_BUF0   0x10u
#define EP1_OUT_BUF1   0x14u
#define EP1_IN_BUF0    0x18u
#define EP1_IN_BUF1    0x1Cu

/* Data buffers inside the DMA region */
#define RX0_OFF        0x200u
#define RX1_OFF        0x240u
#define TX0_OFF        0x300u
#define TX1_OFF        0x340u

/* EPBUFCFG: bit index equals the physical endpoint (EP1 OUT = 2, EP1 IN = 3) */
#define EPBUFCFG_EP1_OUT  (1u << 2)
#define EPBUFCFG_EP1_IN   (1u << 3)

volatile char* stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;
#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

static void arm_out(uint32_t dma_base)
{
    lsu_write_32(dma_base + EP1_OUT_BUF0,
                 USB_EP_ENTRY_ACTIVE | USB_EP_ENTRY_NBYTES(64)
                 | USB_EP_ENTRY_ABS_ADDR(USB_DEV_DMA_BASE_ADDR + RX0_OFF));
    lsu_write_32(dma_base + EP1_OUT_BUF1,
                 USB_EP_ENTRY_ACTIVE | USB_EP_ENTRY_NBYTES(64)
                 | USB_EP_ENTRY_ABS_ADDR(USB_DEV_DMA_BASE_ADDR + RX1_OFF));
}

void main(void) {
    uint32_t reg_data;
    uint32_t poll_count;
    uint32_t intstat;
    uint32_t i;
    uint32_t dma_base;
    int      rx_done;
    int      in_armed;

    boot_mcu();
    boot_usb_core_hub();
    usb_hub_connect();
    mcu_cptra_advance_brkpoint();
    mcu_cptra_user_init();
    mcu_cptra_poll_mb_ready();

    dma_base = USB_DEV_DMA_BASE_ADDR;
    rx_done  = 0;
    in_armed = 0;

    /* Double-buffer EP1 OUT and EP1 IN so buf1 (upper word) gets used */
    lsu_write_32(USB_DEV_EPBUFCFG,
                 lsu_read_32(USB_DEV_EPBUFCFG) | EPBUFCFG_EP1_OUT | EPBUFCFG_EP1_IN);
    arm_out(dma_base);

    for (poll_count = 0; poll_count < USB_POLL_TIMEOUT; poll_count++) {
        uint32_t prev_dres = lsu_read_32(USB_DEV_DEVCMDSTAT)
                             & DEV0_CSR_DEVCMDSTAT_DRES_C_MASK;
        usb_handle_bus_reset();
        if (prev_dres) {
            /* Hardware clears Active on all EPs at bus reset */
            lsu_write_32(USB_DEV_EPBUFCFG,
                         lsu_read_32(USB_DEV_EPBUFCFG) | EPBUFCFG_EP1_OUT | EPBUFCFG_EP1_IN);
            arm_out(dma_base);
        }

        reg_data = lsu_read_32(USB_DEV_DEVCMDSTAT);
        intstat  = lsu_read_32(USB_DEV_INTSTAT);

        if (intstat & DEV0_CSR_INTSTAT_EP0OUT_MASK) {
            lsu_write_32(USB_DEV_INTSTAT, DEV0_CSR_INTSTAT_EP0OUT_MASK);
            if (reg_data & DEV0_CSR_DEVCMDSTAT_SETUP_MASK)
                usb_handle_control_transfer();
        }
        if (intstat & DEV0_CSR_INTSTAT_EP0IN_MASK)
            lsu_write_32(USB_DEV_INTSTAT, DEV0_CSR_INTSTAT_EP0IN_MASK);
        if (intstat & DEV0_CSR_INTSTAT_EP1OUT_MASK)
            lsu_write_32(USB_DEV_INTSTAT, DEV0_CSR_INTSTAT_EP1OUT_MASK);
        if (intstat & DEV0_CSR_INTSTAT_EP1IN_MASK)
            lsu_write_32(USB_DEV_INTSTAT, DEV0_CSR_INTSTAT_EP1IN_MASK);

        /* Both OUT buffers retired by the DMA write-back -> loop data back */
        if (!rx_done
            && !(lsu_read_32(dma_base + EP1_OUT_BUF0) & USB_EP_ENTRY_ACTIVE)
            && !(lsu_read_32(dma_base + EP1_OUT_BUF1) & USB_EP_ENTRY_ACTIVE)
            && poll_count > 100) {
            rx_done = 1;
            VPRINTF(LOW, "EP1 OUT desc after rx: buf0=0x%x buf1=0x%x\n",
                    lsu_read_32(dma_base + EP1_OUT_BUF0),
                    lsu_read_32(dma_base + EP1_OUT_BUF1));
            for (i = 0; i < 64; i += 4) {
                lsu_write_32(dma_base + TX0_OFF + i, lsu_read_32(dma_base + RX0_OFF + i));
                lsu_write_32(dma_base + TX1_OFF + i, lsu_read_32(dma_base + RX1_OFF + i));
            }
            lsu_write_32(dma_base + EP1_IN_BUF0,
                         USB_EP_ENTRY_ACTIVE | USB_EP_ENTRY_NBYTES(64)
                         | USB_EP_ENTRY_ABS_ADDR(USB_DEV_DMA_BASE_ADDR + TX0_OFF));
            lsu_write_32(dma_base + EP1_IN_BUF1,
                         USB_EP_ENTRY_ACTIVE | USB_EP_ENTRY_NBYTES(64)
                         | USB_EP_ENTRY_ABS_ADDR(USB_DEV_DMA_BASE_ADDR + TX1_OFF));
            in_armed = 1;
        }

        if (in_armed
            && !(lsu_read_32(dma_base + EP1_IN_BUF0) & USB_EP_ENTRY_ACTIVE)
            && !(lsu_read_32(dma_base + EP1_IN_BUF1) & USB_EP_ENTRY_ACTIVE)) {
            VPRINTF(LOW, "EP1 IN desc after tx: buf0=0x%x buf1=0x%x\n",
                    lsu_read_32(dma_base + EP1_IN_BUF0),
                    lsu_read_32(dma_base + EP1_IN_BUF1));
            VPRINTF(LOW, "USB ep_config_upper_word dual-buffer loopback PASSED\n");
            break;
        }
    }

    if (poll_count >= USB_POLL_TIMEOUT)
        VPRINTF(LOW, "ERROR: ep_config_upper_word timed out (rx_done=%d in_armed=%d)\n",
                rx_done, in_armed);

    VPRINTF(LOW, "MCU: USB ep_config_upper_word test - halting\n");
    csr_write_mpmc_halt();
}
