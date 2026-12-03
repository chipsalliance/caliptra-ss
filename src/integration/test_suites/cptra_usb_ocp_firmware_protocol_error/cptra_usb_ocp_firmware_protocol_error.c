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

// Validation-only Caliptra core firmware for firmware-originated protocol errors.
// Check GENERAL first without abort history, then after a FIFO batch abort.
// EXT reads must preserve the error until the USB Recovery Agent clears it.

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

#define FW_PROTOCOL_ERROR_STATE_READY               0x51u
#define FW_PROTOCOL_ERROR_STATE_BATCH_ABORTED_SEEN  0x52u
#define FW_PROTOCOL_ERROR_STATE_GENERAL_REQ_SENT    0x53u
#define FW_PROTOCOL_ERROR_STATE_PROT_ERROR_STABLE   0x54u
#define FW_PROTOCOL_ERROR_STATE_DONE                0x55u
#define FW_PROTOCOL_ERROR_STATE_NO_ABORT_DONE       0x56u
#define FW_PROTOCOL_ERROR_STATE_NO_ABORT_READY      0x57u
#define FW_PROTOCOL_ERROR_COMMAND_NO_ABORT          0x56u

#define FW_ERROR_MAILBOX_POLL_LIMIT 1000000u
#define FW_ERROR_POLL_LIMIT 200000u

static void fw_error_fail_and_halt(const char *message)
{
    VPRINTF(ERROR, "%s\n", message);
    SEND_STDOUT_CTRL(0x1);
    while (1) {
    }
}

static void fw_error_wait_for_mailbox_release(void)
{
    for (uint32_t poll = 0u; poll < FW_ERROR_MAILBOX_POLL_LIMIT; ++poll) {
        if (lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE) &
            MBOX_CSR_MBOX_EXECUTE_EXECUTE_MASK) {
            lsu_write_32(CLP_MBOX_CSR_MBOX_STATUS, (uint32_t)CMD_COMPLETE);
            return;
        }
    }
    fw_error_fail_and_halt("CPTRA: mailbox release timed out");
}

static void fw_error_wait_for_batch_aborted(void)
{
    uint8_t batch_aborted = 0u;

    for (uint32_t poll = 0u; poll < FW_ERROR_POLL_LIMIT; ++poll) {
        if ((cptra_usb_ocp_recovery_read_batch_aborted(&batch_aborted) == 0u) &&
            (batch_aborted != 0u)) {
            return;
        }
    }
    fw_error_fail_and_halt("CPTRA: CALIPTRA_STATUS.BATCH_ABORTED not observed");
}

static uint8_t fw_error_read_path_disable_state(void)
{
    uint8_t disabled = 0u;

    if (cptra_usb_ocp_recovery_read_path_disable(&disabled) != 0u) {
        fw_error_fail_and_halt("CPTRA: CALIPTRA_CTRL.OCP_PATH_DISABLE read failed");
    }
    return disabled;
}

static void fw_error_wait_for_general_request_clear(uint8_t expected_path_disable)
{
    uint32_t ctrl_word = 0u;
    uint32_t expected_path_disable_mask =
        expected_path_disable != 0u ?
        RECOVERY_CALIPTRA_CTRL_OCP_PATH_DISABLE_MASK : 0u;

    for (uint32_t poll = 0u; poll < FW_ERROR_POLL_LIMIT; ++poll) {
        if (cptra_usb_ocp_recovery_read_caliptra_ctrl(&ctrl_word) != 0u) {
            continue;
        }
        if ((ctrl_word &
             RECOVERY_CALIPTRA_CTRL_OCP_PATH_DISABLE_MASK) !=
            expected_path_disable_mask) {
            fw_error_fail_and_halt(
                "CPTRA: OCP_PATH_DISABLE changed during general-error request");
        }
        if ((ctrl_word &
             RECOVERY_CALIPTRA_CTRL_OCP_PROTOCOL_ERROR_GENERAL_MASK)
            == 0u) {
            return;
        }
    }
    fw_error_fail_and_halt(
        "CPTRA: OCP_PROTOCOL_ERROR_GENERAL request did not self-clear");
}

static uint8_t fw_error_wait_for_general_protocol_error(void)
{
    uint8_t prot_error = 0u;

    for (uint32_t poll = 0u; poll < FW_ERROR_POLL_LIMIT; ++poll) {
        if (cptra_usb_ocp_recovery_read_device_status_prot_error(
                &prot_error) != 0u) {
            continue;
        }
        if (prot_error == CPTRA_USB_OCP_RECOVERY_PROTOCOL_ERROR_GENERAL) {
            return prot_error;
        }
    }
    fw_error_fail_and_halt(
        "CPTRA: DEVICE_STATUS.PROT_ERROR did not reach GENERAL");
    return 0u;
}

static uint8_t fw_error_request_and_check_general(void)
{
    uint8_t path_disable = fw_error_read_path_disable_state();
    uint8_t prot_error = 0u;
    uint8_t result = 0u;

    result = cptra_usb_ocp_recovery_request_general_protocol_error();
    if (result == 1u) {
        fw_error_fail_and_halt(
            "CPTRA: general protocol-error request register access failed");
    }
    if (result == 3u) {
        fw_error_fail_and_halt(
            "CPTRA: OCP_CLAIM_ABORT still observed during general-error request");
    }
    cptra_usb_ocp_recovery_signal_state(
        FW_PROTOCOL_ERROR_STATE_GENERAL_REQ_SENT, path_disable);

    fw_error_wait_for_general_request_clear(path_disable);

    prot_error = fw_error_wait_for_general_protocol_error();
    result = cptra_usb_ocp_recovery_verify_device_status_prot_error_stable(
        &prot_error);
    if (result == 1u) {
        fw_error_fail_and_halt(
            "CPTRA: DEVICE_STATUS.PROT_ERROR stability reads failed");
    }
    if (result == 2u) {
        fw_error_fail_and_halt(
            "CPTRA: DEVICE_STATUS.PROT_ERROR changed across EXT reads");
    }
    if (prot_error != CPTRA_USB_OCP_RECOVERY_PROTOCOL_ERROR_GENERAL) {
        fw_error_fail_and_halt(
            "CPTRA: DEVICE_STATUS.PROT_ERROR unexpected after stable reads");
    }
    cptra_usb_ocp_recovery_signal_state(
        FW_PROTOCOL_ERROR_STATE_PROT_ERROR_STABLE, prot_error);
    return prot_error;
}

void main(void)
{
    uint8_t prot_error = 0u;
    uint8_t batch_aborted = 0u;
    uint32_t command = 0u;
    uint32_t magic = 0u;
    uint32_t poll;

    VPRINTF(LOW, "CPTRA: Firmware protocol-error validation firmware start\n");
    soc_ifc_set_flow_status_field(
        SOC_IFC_REG_CPTRA_FLOW_STATUS_READY_FOR_MB_PROCESSING_MASK);
    fw_error_wait_for_mailbox_release();
    cptra_usb_ocp_recovery_signal_state_generation(
        CPTRA_USB_OCP_FW_STATE_PATH_READY, 0u, 0u);
    cptra_usb_ocp_recovery_signal_state(FW_PROTOCOL_ERROR_STATE_NO_ABORT_READY, 0u);

    // The testbench releases this phase only after enumeration/status discovery.
    for (poll = 0u; poll < FW_ERROR_MAILBOX_POLL_LIMIT; ++poll) {
        cptra_usb_ocp_recovery_read_fw_command(&command, &magic);
        if ((magic == CPTRA_USB_OCP_FW_COMMAND_MAGIC) &&
            (command == ((1u << 16) | (FW_PROTOCOL_ERROR_COMMAND_NO_ABORT << 8)))) {
            break;
        }
    }
    if (poll == FW_ERROR_MAILBOX_POLL_LIMIT) {
        fw_error_fail_and_halt("CPTRA: no-abort phase release timed out");
    }
    if ((cptra_usb_ocp_recovery_read_batch_aborted(&batch_aborted) != 0u) ||
        (batch_aborted != 0u)) {
        fw_error_fail_and_halt("CPTRA: no-abort phase requires BATCH_ABORTED=0");
    }
    prot_error = fw_error_request_and_check_general();
    if ((cptra_usb_ocp_recovery_read_batch_aborted(&batch_aborted) != 0u) ||
        (batch_aborted != 0u)) {
        fw_error_fail_and_halt("CPTRA: GENERAL unexpectedly changed BATCH_ABORTED");
    }
    VPRINTF(LOW, "CPTRA: GENERAL without abort history verified; BATCH_ABORTED=0\n");
    cptra_usb_ocp_recovery_signal_state(FW_PROTOCOL_ERROR_STATE_NO_ABORT_DONE, prot_error);
    for (poll = 0u; poll < FW_ERROR_POLL_LIMIT; ++poll) {
        if ((cptra_usb_ocp_recovery_read_device_status_prot_error(&prot_error) == 0u) &&
            (prot_error == 0u)) {
            break;
        }
    }
    if (poll == FW_ERROR_POLL_LIMIT) {
        fw_error_fail_and_halt("CPTRA: USB did not clear the no-abort GENERAL");
    }
    cptra_usb_ocp_recovery_signal_state(FW_PROTOCOL_ERROR_STATE_READY, 0u);
    fw_error_wait_for_batch_aborted();
    cptra_usb_ocp_recovery_signal_state(
        FW_PROTOCOL_ERROR_STATE_BATCH_ABORTED_SEEN, fw_error_read_path_disable_state());
    prot_error = fw_error_request_and_check_general();

    VPRINTF(LOW,
            "CPTRA: Firmware protocol-error validation observed PROT_ERROR=0x%02x\n",
            prot_error);
    cptra_usb_ocp_recovery_signal_state(FW_PROTOCOL_ERROR_STATE_DONE, prot_error);

    while (1) {
    }
}
