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

// ==========================================================================
// cptra_usb_ocp_recovery_activation_access_semantics: Caliptra core firmware
//
// The USB Recovery Agent writes the activation code (OCP Recovery v1.1
// Sec 9.2). Firmware can clear individual bits through AXI but cannot set
// them. The architectural indication is high only for the exact code 0x0F.
//
// Firmware/UVM synchronization state encoding:
//   0x01 READY                   - firmware ready
//   0x21 FW_PRE_RA_ONES          - AXI ones did not create an activation
//   0x22 FW_PRE_RA_ZERO          - AXI zero left the empty request unchanged
//   0x23 RA_ACTIVATE_PENDING     - RA has set ACTIVATE=0x0F; held until host
//                                  acknowledges its pending-value checks
//   0x24 FW_ZERO_PRESERVED       - AXI zero left the RA request pending
//   0x25 FW_CLEAR_ARMED          - firmware observed the RA protocol-error
//                                  trigger and waits for the RA clear
//   0x26 FW_ACTIVATE_CLEARED     - partial and final AXI W1C checks passed
// ==========================================================================

#include <stdint.h>

#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_address_map.h"
#include "soc_ifc.h"
#include "usb_ocp_recovery_cptra.h"

volatile char *stdout = (char *)STDOUT;
volatile uint32_t intr_count = 0;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};

#ifdef CPT_VERBOSITY
enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
enum printf_verbosity verbosity_g = LOW;
#endif

// Firmware/UVM synchronization state codes.
#define RA_FW_STATE_READY                 0x01u
#define RA_FW_STATE_FW_PRE_RA_ONES        0x21u
#define RA_FW_STATE_FW_PRE_RA_ZERO        0x22u
#define RA_FW_STATE_RA_ACTIVATE_PENDING   0x23u
#define RA_FW_STATE_FW_ZERO_PRESERVED     0x24u
#define RA_FW_STATE_FW_CLEAR_ARMED        0x25u
#define RA_FW_STATE_FW_ACTIVATE_CLEARED   0x26u
#define RA_ACTIVATION_ACK_GENERATION      1u

// OCP Recovery v1.1 Sec 9.2 RECOVERY_CTRL ACTIVATE code.
#define RA_RC_ACTIVATE_CODE 0x0Fu
#define RA_RC_CLEAR_ONE_BIT 0x01u

// RECOVERY_CTRL word layout:
//   [7:0]  CMS
//   [15:8] REC_IMG_SEL
//   [23:16] ACTIVATE_REC_IMG
#define RA_RC_RW_MASK (RECOVERY_RECOVERY_CTRL_CMS_MASK | \
                       RECOVERY_RECOVERY_CTRL_REC_IMG_SEL_MASK)
#define RA_PROT_ERROR_MASK 0x0000FF00u

// Maximum polling iterations.
#define RA_POLL_LIMIT 200000u
#define RA_STATE_HOLD_CYCLES 10000u
#define RA_IMAGE_ACTIVATED_MASK AXI_DMA_REG_STATUS0_IMAGE_ACTIVATED_MASK

static void ra_state_hold(void)
{
    for (uint32_t i = 0u; i < RA_STATE_HOLD_CYCLES; ++i) {
        __asm__ volatile ("nop");
    }
}

static uint8_t ra_wait_activation_ack(void)
{
    uint32_t expected = (RA_ACTIVATION_ACK_GENERATION << 16) |
        (CPTRA_USB_OCP_FW_COMMAND_FLOW_ADVANCE << 8);
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        uint32_t command_word;
        uint32_t command_magic;
        cptra_usb_ocp_recovery_read_fw_command(
            &command_word, &command_magic);
        if ((command_magic == CPTRA_USB_OCP_FW_COMMAND_MAGIC) &&
            (command_word == expected)) {
            return 0u;
        }
    }
    return 1u;
}

static uint8_t ra_activation_byte(uint32_t word)
{
    return (uint8_t)(word >> RECOVERY_RECOVERY_CTRL_ACTIVATE_REC_IMG_LOW);
}

static uint8_t ra_poll_activate_value(uint8_t target)
{
    uint32_t rc_word = 0u;
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        if (cptra_usb_ocp_recovery_read_recovery_ctrl(&rc_word) != 0u) {
            continue;
        }
        if (ra_activation_byte(rc_word) == target) {
            return 0u;
        }
    }
    return 1u;
}

// Poll INDIRECT_FIFO_CTRL_1 (image size) until nonzero.
static uint8_t ra_poll_image_size_nonzero(void)
{
    uint32_t size_word = 0u;
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        if (cptra_usb_ocp_recovery_read_dword_retry(
                SOC_USB_COMBO_RECOVERY_INDIRECT_FIFO_CTRL_1,
                &size_word) != 0u) {
            continue;
        }
        if (size_word != 0u) {
            return 0u;
        }
    }
    return 1u;
}

// Poll INDIRECT_FIFO_STATUS_0 until nonempty (EMPTY flag clear).
static uint8_t ra_poll_fifo_nonempty(void)
{
    uint32_t status_word = 0u;
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        if (cptra_usb_ocp_recovery_read_dword_retry(
                SOC_USB_COMBO_RECOVERY_INDIRECT_FIFO_STATUS_0,
                &status_word) != 0u) {
            continue;
        }
        if (!(status_word & 0x00000001u)) {
            return 0u;
        }
    }
    return 1u;
}

static uint8_t ra_poll_protocol_error(uint8_t expect_set)
{
    uint32_t status_word = 0u;
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        if (cptra_usb_ocp_recovery_read_device_status_word(
                &status_word) != 0u) {
            continue;
        }
        if (((status_word & RA_PROT_ERROR_MASK) != 0u) == (expect_set != 0u)) {
            return 0u;
        }
    }
    return 1u;
}

static uint8_t ra_poll_image_activated(uint8_t expect_set)
{
    for (uint32_t i = 0u; i < RA_POLL_LIMIT; ++i) {
        uint32_t status = lsu_read_32(CLP_AXI_DMA_REG_STATUS0);
        if (((status & RA_IMAGE_ACTIVATED_MASK) != 0u) ==
                (expect_set != 0u)) {
            return 0u;
        }
    }
    return 1u;
}

static void ra_check_activation_write(uint8_t clear_bits,
                                      uint8_t expected_before,
                                      uint8_t expected_after)
{
    uint32_t before = 0u;
    uint32_t after = 0u;
    if (cptra_usb_ocp_recovery_read_recovery_ctrl(&before) != 0u ||
        ra_activation_byte(before) != expected_before ||
        cptra_usb_ocp_recovery_write_activation_w1c(clear_bits) != 0u ||
        cptra_usb_ocp_recovery_read_recovery_ctrl(&after) != 0u ||
        ra_activation_byte(after) != expected_after ||
        ((after ^ before) & RA_RC_RW_MASK) != 0u ||
        ra_poll_image_activated(expected_after == RA_RC_ACTIVATE_CODE) != 0u) {
        VPRINTF(ERROR, "CPTRA: ACTIVATE W1C=0x%02x before=0x%08x after=0x%08x expected byte 0x%02x -> 0x%02x\n",
                clear_bits, before, after, expected_before, expected_after);
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }
}

void main(void)
{
    uint32_t fifo_data = 0u;

    VPRINTF(LOW, "CPTRA: recovery-activation access-semantics firmware start\n");

    soc_ifc_set_flow_status_field(
        SOC_IFC_REG_CPTRA_FLOW_STATUS_READY_FOR_MB_PROCESSING_MASK);

    while ((lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE) &
            MBOX_CSR_MBOX_EXECUTE_EXECUTE_MASK) == 0u) {
    }
    lsu_write_32(CLP_MBOX_CSR_MBOX_STATUS, (uint32_t)CMD_COMPLETE);

    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_READY, 0u);

    // IMAGE_SIZE is the protocol-visible release from READY. This keeps the
    // pre-RA firmware states stable until USB enumeration has completed and
    // the Recovery Agent is ready to observe them.
    if (ra_poll_image_size_nonzero() != 0u) {
        VPRINTF(ERROR, "CPTRA: IMAGE_SIZE start trigger not observed\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    ra_check_activation_write(RA_RC_ACTIVATE_CODE, 0u, 0u);
    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_FW_PRE_RA_ONES, 0u);
    ra_state_hold();

    ra_check_activation_write(0u, 0u, 0u);
    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_FW_PRE_RA_ZERO, 0u);

    // -----------------------------------------------------------------
    // Wait for RA to program image size and make FIFO data available.
    // Consume one DWORD and optionally verify deterministic 0xC0DE0000.
    // -----------------------------------------------------------------

    if (ra_poll_fifo_nonempty() != 0u) {
        VPRINTF(ERROR, "CPTRA: FIFO did not become nonempty for activation test\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    fifo_data = 0u;
    if (cptra_usb_ocp_recovery_read_dword_retry(
            SOC_USB_COMBO_RECOVERY_INDIRECT_FIFO_DATA,
            &fifo_data) != 0u) {
        VPRINTF(ERROR, "CPTRA: DMA read FIFO data failed\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    if (fifo_data != 0xC0DE0000u) {
        VPRINTF(ERROR,
                "CPTRA: FIFO data 0x%08x expected 0xC0DE0000\n",
                fifo_data);
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    // -----------------------------------------------------------------
    // Wait for RA USB write RECOVERY_CTRL ACTIVATE=0x0F.
    // Confirm ACTIVATE is 0x0F and remains so across repeated reads.
    // -----------------------------------------------------------------

    if (ra_poll_activate_value(RA_RC_ACTIVATE_CODE) != 0u) {
        VPRINTF(ERROR,
                "CPTRA: RECOVERY_CTRL ACTIVATE did not reach 0x%02x from RA\n",
                RA_RC_ACTIVATE_CODE);
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }
    if (ra_poll_image_activated(1u) != 0u) {
        VPRINTF(ERROR,
                "CPTRA: RA activation did not reach combined AXI-DMA status\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    VPRINTF(LOW, "CPTRA: RA ACTIVATE=0x0F is pending\n");
    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_RA_ACTIVATE_PENDING, 0u);
    if (ra_wait_activation_ack() != 0u) {
        VPRINTF(ERROR, "CPTRA: host activation acknowledgment timed out\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    ra_check_activation_write(0u, RA_RC_ACTIVATE_CODE, RA_RC_ACTIVATE_CODE);
    cptra_usb_ocp_recovery_signal_state_generation(
        RA_FW_STATE_FW_ZERO_PRESERVED, 0u, RA_ACTIVATION_ACK_GENERATION);

    if (ra_poll_protocol_error(1u) != 0u) {
        VPRINTF(ERROR, "CPTRA: pre-clear protocol-error trigger not observed\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }
    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_FW_CLEAR_ARMED, 0u);

    if (ra_poll_protocol_error(0u) != 0u) {
        VPRINTF(ERROR, "CPTRA: pre-clear protocol-error clear not observed\n");
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }

    // Clearing just one bit must deassert the decoded 0x0F level without
    // destroying the other pending bits. No USB write intervenes.
    ra_check_activation_write(RA_RC_CLEAR_ONE_BIT, RA_RC_ACTIVATE_CODE,
                              RA_RC_ACTIVATE_CODE & ~RA_RC_CLEAR_ONE_BIT);
    ra_check_activation_write(RA_RC_ACTIVATE_CODE,
                              RA_RC_ACTIVATE_CODE & ~RA_RC_CLEAR_ONE_BIT, 0u);

    VPRINTF(LOW,
            "CPTRA: RECOVERY_CTRL ACTIVATE cleared by firmware; level deasserted\n");
    cptra_usb_ocp_recovery_signal_state(RA_FW_STATE_FW_ACTIVATE_CLEARED, 0u);

    VPRINTF(LOW,
            "CPTRA: recovery-activation access-semantics firmware complete\n");
    cptra_usb_ocp_recovery_publish_completion();

    // UVM sequence owns completion. Firmware remains alive.
    while (1) {}
}
