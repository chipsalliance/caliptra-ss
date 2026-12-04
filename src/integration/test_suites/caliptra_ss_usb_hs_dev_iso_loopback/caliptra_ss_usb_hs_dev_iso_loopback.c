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
// Description: USB HS device isochronous loopback with a runtime transfer
//              size. Single iteration: EP2 ISO OUT of N bytes, check, then
//              EP2 ISO IN of the same number of bytes (inverted data).
//
// The size N (0..3072) is given by the testbench plusarg +usb_iso_size. The
// UVM sequence sends it to this firmware over the MCI generic-wire command
// channel, the same channel used by the MCU STOP handshake:
//   GENERIC_INPUT_WIRES_1  = magic[31:24] | opcode[23:20] | delta[19:16] |
//                            generation[15:0]
//   GENERIC_OUTPUT_WIRES_1 = ack magic in place of magic, rest echoed
// Here opcode = USB_ISO_CMD_SET_SIZE and generation[15:0] carries N. The
// firmware latches N, acknowledges, and arms EP2 OUT only once N is known.
// There is therefore no compile-time size and nothing to keep in sync.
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
//   [26] T   = 1 for periodic (isochronous/interrupt); needed on BOTH the OUT
//              and the IN entry of a multi-packet ISO endpoint (see below)
//   [27] RF  = 0 for isochronous (when T=1)
//   [25:11]  = NBytes
//   [10:0]   = AddrOffset (buffer byte address >> 6)
//   NOTE: the data Toggle also lives in bit 26 on IN entries, but the RTL
//   (usb_dma.m.vhdl CHECK_EPINFO) takes the endpoint max packet size from
//   epinfo_periodic / epinfo_rf_tv: T=1,RF=0 gives 3072 (HBW ISO), otherwise
//   512 (bulk). An IN entry without T=1 therefore never exceeds 512 bytes per
//   transfer. Single-packet IN tests (<= 512 bytes) do not notice.

#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lib.h"
#include "usb.h"
#include "stdint.h"
#include "veer-csr.h"

// Largest supported transfer: three 1024-byte transactions per microframe.
#define ISO_MAX_BYTES                 3072u

// Opcode of the "set ISO size" command. Must match ISO_SET_SIZE_OPCODE in
// caliptra_ss_usb_hs_dev_iso_loopback_sequence.svh. 0x1..0x9 are used by the
// legacy EP0 command set (see usb.h), 0xA is free.
#define USB_ISO_CMD_SET_SIZE          0xAu

#define USB_POLL_TIMEOUT              400000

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

// Transfer size in bytes, set by the SET_SIZE command.
static uint32_t iso_size = 0u;

// Poll GENERIC_INPUT_WIRES_1 for the SET_SIZE command. On a match, latch the
// size and acknowledge by echoing the command with the ack magic. The host
// keeps the command asserted until it sees the ack, so polling cannot miss it.
static bool usb_iso_size_cmd_seen(void) {
    uint32_t command = lsu_read_32(SOC_MCI_TOP_MCI_REG_GENERIC_INPUT_WIRES_1);

    if ((command >> USB_LEGACY_EP0_COMMAND_MAGIC_SHIFT) !=
            USB_LEGACY_EP0_COMMAND_MAGIC)
        return false;
    if (((command >> USB_LEGACY_EP0_COMMAND_OPCODE_SHIFT) &
            USB_LEGACY_EP0_COMMAND_NIBBLE_MASK) != USB_ISO_CMD_SET_SIZE)
        return false;

    iso_size = command & USB_LEGACY_EP0_COMMAND_GENERATION_MASK;
    if (iso_size > ISO_MAX_BYTES) {
        VPRINTF(LOW, "MCU: ERROR - requested ISO size %d exceeds %d, clamping\n",
                iso_size, ISO_MAX_BYTES);
        iso_size = ISO_MAX_BYTES;
    }

    lsu_write_32(SOC_MCI_TOP_MCI_REG_GENERIC_OUTPUT_WIRES_1,
        ((uint32_t)USB_LEGACY_EP0_COMMAND_ACK_MAGIC <<
         USB_LEGACY_EP0_COMMAND_MAGIC_SHIFT) | (command & 0x00FFFFFFu));
    VPRINTF(LOW, "MCU: ISO transfer size set to %d bytes\n", iso_size);
    return true;
}

// Has the host told us it is finished? Same MCI generic-wire command channel
// and decode as the other USB tests (opcode USB_LEGACY_EP0_COMMAND_STOP). The
// ack goes back on GENERIC_OUTPUT_WIRES_1. The host holds the command asserted
// until it sees the ack, so this poll cannot miss it.
static bool usb_host_stop_seen(void) {
    uint32_t command = lsu_read_32(SOC_MCI_TOP_MCI_REG_GENERIC_INPUT_WIRES_1);

    if ((command >> USB_LEGACY_EP0_COMMAND_MAGIC_SHIFT) !=
            USB_LEGACY_EP0_COMMAND_MAGIC)
        return false;
    if (((command >> USB_LEGACY_EP0_COMMAND_OPCODE_SHIFT) &
            USB_LEGACY_EP0_COMMAND_NIBBLE_MASK) != USB_LEGACY_EP0_COMMAND_STOP)
        return false;

    lsu_write_32(SOC_MCI_TOP_MCI_REG_GENERIC_OUTPUT_WIRES_1,
        ((uint32_t)USB_LEGACY_EP0_COMMAND_ACK_MAGIC <<
         USB_LEGACY_EP0_COMMAND_MAGIC_SHIFT) | (command & 0x00FFFFFFu));
    return true;
}

static void usb_ep2_out_arm(void) {
    uint32_t ep2_out = USB_EP_ENTRY_ACTIVE
                     | USB_EP_ENTRY_TYPE_PERIODIC
                     | USB_EP_ENTRY_RF_ISO
                     | USB_EP_ENTRY_NBYTES(iso_size)
                     | USB_EP_ENTRY_ABS_ADDR(USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET);
    lsu_write_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_OUT_OFFSET, ep2_out);

    uint32_t inten = lsu_read_32(SOC_USB_COMBO_DEV0_CSR_INTEN);
    lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTEN, inten | DEV0_CSR_INTSTAT_EP2OUT_MASK);
    VPRINTF(LOW, "MCU: EP2 OUT (ISO) armed for %d bytes\n", iso_size);
}

// Arm EP2 IN from the shared buffer, single entry carrying the whole size.
// The Type bit MUST be set (T=1, RF=0) even on an IN entry: usb_dma.m.vhdl
// selects the endpoint max packet size from epinfo_periodic, so without it the
// IN endpoint behaves as bulk (max packet 512, DATA0) and a transfer larger
// than 512 bytes is cut to a 512 byte packet instead of 1 to 3 ISO packets
// (MDATA/MDATA/DATA2). The other HBW ISO IN tests set it the same way. ISO IN
// has no host ACK, so do not wait on INTSTAT EP2IN.
static void usb_ep2_in_arm(void) {
    uint32_t ep2_in = USB_EP_ENTRY_ACTIVE
                    | USB_EP_ENTRY_TYPE_PERIODIC
                    | USB_EP_ENTRY_RF_ISO
                    | USB_EP_ENTRY_NBYTES(iso_size)
                    | USB_EP_ENTRY_ABS_ADDR(USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET);
    lsu_write_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_IN_BUF0_OFFSET, ep2_in);
    VPRINTF(LOW, "MCU: EP2 IN (ISO) armed for %d bytes\n", iso_size);
}

// Pattern sent by the host: byte[i] = i % 256. Returns the error count and
// inverts the buffer in place (255 - x == ~x) so it becomes the IN payload.
static uint32_t usb_check_and_invert(void) {
    uint32_t errors = 0;
    for (uint32_t i = 0; i < iso_size; i += 4) {
        uint32_t addr = USB_DMA_BASE_ADDR + USB_SRAM_ISO_BUF_OFFSET + i;
        uint32_t w    = lsu_read_32(addr);
        for (uint32_t b = 0; b < 4u && (i + b) < iso_size; b++) {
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
    bool     size_known    = false;
    bool     setup_seen    = false;
    bool     ep2_out_armed = false;
    bool     out_done      = false;
    bool     all_done      = false;
    uint32_t wait_start    = 0;
    bool     host_stop_seen = false;

    VPRINTF(LOW,
        "=================\nMCU: USB HS device ISO loopback test (size from testbench)\n=================\n\n");

    boot_mcu();
    boot_usb_core_hub();
    usb_hub_connect();
    mcu_cptra_advance_brkpoint();
    mcu_cptra_user_init();
    mcu_cptra_poll_mb_ready();

    VPRINTF(LOW, "MCU: Caliptra ready, entering USB event loop\n");

    for (poll_count = 0; poll_count < USB_POLL_TIMEOUT && !all_done; poll_count++) {

        usb_handle_bus_reset();

        // Pick up the transfer size from the testbench.
        if (!size_known)
            size_known = usb_iso_size_cmd_seen();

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
                setup_seen = true;
            }
        }

        if (reg_data & DEV0_CSR_INTSTAT_EP0IN_MASK) {
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_EP0IN_MASK);
        }

        // Arm EP2 OUT once enumeration has started and the size is known.
        if (size_known && setup_seen && !ep2_out_armed && !out_done) {
            usb_ep2_out_arm();
            ep2_out_armed = true;
        }

        if (ep2_out_armed && (reg_data & DEV0_CSR_INTSTAT_EP2OUT_MASK)) {
            lsu_write_32(SOC_USB_COMBO_DEV0_CSR_INTSTAT, DEV0_CSR_INTSTAT_EP2OUT_MASK);

            uint32_t entry    = lsu_read_32(USB_DMA_BASE_ADDR + USB_EP_LIST_EP2_OUT_OFFSET);
            uint32_t residual = (entry >> 11) & 0x7FFFu;
            uint32_t received = iso_size - residual;
            VPRINTF(LOW, "MCU: EP2 ISO OUT done - received %d of %d bytes (residual=%d)\n",
                    received, iso_size, residual);

            uint32_t errors = usb_check_and_invert();
            if (errors == 0 && received == iso_size)
                VPRINTF(LOW, "MCU: ISO OUT data check PASSED (%d bytes)\n", iso_size);
            else
                VPRINTF(LOW, "MCU: ISO OUT data check FAILED (%d errors, received %d/%d)\n",
                        errors, received, iso_size);

            ep2_out_armed = false;
            out_done      = true;
            usb_ep2_in_arm();
            wait_start = poll_count;
        }

        // Normal exit: the host finished the ISO IN and sent STOP.
        if (out_done && usb_host_stop_seen()) {
            host_stop_seen = true;
            all_done       = true;
        }

        // Fallback exit if STOP never arrives.
        if (out_done && (poll_count - wait_start) >= IN_SERVE_WINDOW_ITERS) {
            all_done = true;
        }
    }

    if (host_stop_seen)
        VPRINTF(LOW, "MCU: host STOP received after %d poll iterations; halting\n",
                poll_count);
    else if (out_done)
        VPRINTF(LOW, "MCU: USB HS dev ISO loopback (%d bytes) - OUT verified, no host STOP, serve window expired\n",
                iso_size);
    else if (!size_known)
        VPRINTF(LOW, "MCU: USB HS dev ISO loopback - TIMEOUT, size command never received\n");
    else
        VPRINTF(LOW, "MCU: USB HS dev ISO loopback (%d bytes) - TIMEOUT waiting for EP2 OUT\n",
                iso_size);

    VPRINTF(LOW, "MCU: USB HS device ISO loopback test - halting\n");
    csr_write_mpmc_halt();
}
