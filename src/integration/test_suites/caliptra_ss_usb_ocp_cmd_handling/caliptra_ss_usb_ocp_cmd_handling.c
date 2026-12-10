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

#include <stdint.h>

#include "caliptra_ss_lib.h"
#include "printf.h"
#include "soc_address_map.h"
#include "soc_ifc.h"
#define USB_EVENT_LOOP_DIAG_PERIOD 1000u
#include "usb.h"
#include "usb_ocp_recovery.h"

#define USB_OCP_CMD_EVENT_LOOP_SLICE 256u

// Test-local, one-byte VENDOR mailbox (OCP Recovery v1.1 Sec 9.2).
// Bn/Cn/Dn submit the low/middle/high heartbeat nibbles. Corresponding
// 6n/7n/8n acknowledgments cannot alias the A3/A4/A5 capability tokens.
#define USB_OCP_CMD_HEARTBEAT_LOW_TOKEN 0xB0u
#define USB_OCP_CMD_HEARTBEAT_MID_TOKEN 0xC0u
#define USB_OCP_CMD_HEARTBEAT_HIGH_TOKEN 0xD0u
#define USB_OCP_CMD_HEARTBEAT_LOW_ACK 0x60u
#define USB_OCP_CMD_HEARTBEAT_MID_ACK 0x70u
#define USB_OCP_CMD_HEARTBEAT_HIGH_ACK 0x80u
#define USB_OCP_CMD_HEARTBEAT_TAG_MASK 0xF0u
#define USB_OCP_CMD_HEARTBEAT_NIBBLE_MASK 0x0Fu
#define USB_OCP_CMD_HEARTBEAT_SW_SAMPLES 8u

volatile char *stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;

#ifdef CPT_VERBOSITY
enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
enum printf_verbosity verbosity_g = LOW;
#endif

static void usb_ocp_cmd_service_heartbeat(void)
{
    static uint32_t next_piece = 0u;
    static uint32_t heartbeat = 0u;
    static uint32_t writes_completed = 0u;
    const uint32_t request = lsu_read_32(SOC_USB_COMBO_RECOVERY_VENDOR) &
                             RECOVERY_VENDOR_VENDOR_DATA_MASK;
    const uint32_t nibble = request & USB_OCP_CMD_HEARTBEAT_NIBBLE_MASK;
    uint32_t acknowledgment;

    if (request == USB_OCP_RECOVERY_VENDOR_DISABLE_TOKEN) {
        if ((writes_completed != USB_OCP_CMD_HEARTBEAT_SW_SAMPLES) ||
            (next_piece != 0u)) {
            handle_error("MCU: OCP heartbeat checks incomplete before VENDOR disable\n");
        }
        VPRINTF(LOW,
            "MCU: OCP_CMD_HEARTBEAT_SW_RW_COMPLETED writes=%u\n",
            writes_completed);
        return;
    }

    switch (request & USB_OCP_CMD_HEARTBEAT_TAG_MASK) {
    case USB_OCP_CMD_HEARTBEAT_LOW_TOKEN:
        if ((next_piece != 0u) ||
            (writes_completed >= USB_OCP_CMD_HEARTBEAT_SW_SAMPLES)) {
            handle_error("MCU: OCP heartbeat low nibble out of order\n");
        }
        if (writes_completed == 0u) {
            VPRINTF(LOW, "MCU: OCP_CMD_HEARTBEAT_SW_RW_REACHED\n");
        }
        heartbeat = nibble;
        next_piece = 1u;
        acknowledgment = USB_OCP_CMD_HEARTBEAT_LOW_ACK | nibble;
        break;
    case USB_OCP_CMD_HEARTBEAT_MID_TOKEN:
        if (next_piece != 1u) {
            handle_error("MCU: OCP heartbeat middle nibble out of order\n");
        }
        heartbeat |= nibble << 4;
        next_piece = 2u;
        acknowledgment = USB_OCP_CMD_HEARTBEAT_MID_ACK | nibble;
        break;
    case USB_OCP_CMD_HEARTBEAT_HIGH_TOKEN: {
        if (next_piece != 2u) {
            handle_error("MCU: OCP heartbeat high nibble out of order\n");
        }
        heartbeat |= nibble << 8;
        // Sec 9.2 limits heartbeat to 0..4095. Only heartbeat is changed:
        // preserve the upper vendor fields and independently check STATUS_0.
        const uint32_t status_0 =
            lsu_read_32(SOC_USB_COMBO_RECOVERY_DEVICE_STATUS_0);
        const uint32_t status_1 =
            lsu_read_32(SOC_USB_COMBO_RECOVERY_DEVICE_STATUS_1);
        const uint32_t expected_status_1 =
            (status_1 & ~RECOVERY_DEVICE_STATUS_1_HEARTBEAT_MASK) |
            (heartbeat << RECOVERY_DEVICE_STATUS_1_HEARTBEAT_LOW);
        lsu_write_32(
            SOC_USB_COMBO_RECOVERY_DEVICE_STATUS_1, expected_status_1);
        if ((lsu_read_32(SOC_USB_COMBO_RECOVERY_DEVICE_STATUS_1) !=
                expected_status_1) ||
            (lsu_read_32(SOC_USB_COMBO_RECOVERY_DEVICE_STATUS_0) != status_0)) {
            handle_error("MCU: OCP heartbeat software readback/preservation failed\n");
        }
        writes_completed++;
        next_piece = 0u;
        VPRINTF(LOW,
            "MCU: OCP_CMD_HEARTBEAT_SW_RW_WRITE_COMPLETED sample=%u heartbeat=%u\n",
            writes_completed, heartbeat);
        acknowledgment = USB_OCP_CMD_HEARTBEAT_HIGH_ACK | nibble;
        break;
    }
    default:
        return;
    }

    // ACK is the final mailbox operation, after all software checks. The host
    // waits for this exact byte before submitting another piece or USB read.
    lsu_write_32(SOC_USB_COMBO_RECOVERY_VENDOR, acknowledgment);
}

uint8_t main(void)
{
    VPRINTF(LOW, "MCU: USB OCP command-handling test\n");

    if (!usb_ocp_recovery_program_device_id()) {
        handle_error("MCU: Failed to program USB Recovery DEVICE_ID\n");
    }
    if (!usb_ocp_recovery_apply_capability_policy()) {
        handle_error("MCU: Failed to apply USB Recovery capability policy\n");
    }
    mcu_cptra_init_d(
        .cfg_cptra_fuse=true,
        .cfg_cptra_wdt=true,
        .cptra_wdt_cfg_0=1u,
        .cfg_boot_usb_core=true);
    mcu_cptra_user_init();

    // Keep the USB control pipe serviced while the Caliptra core reaches its
    // quiescent ready state. OCP Recovery v1.1 Sec 8.5 requires the Device to
    // respond to Recovery Agent commands after USB reaches Configured state.
    while (!mcu_cptra_mb_ready_nb() || !usb_is_configured()) {
        usb_event_loop(USB_OCP_CMD_EVENT_LOOP_SLICE, 0u);
    }

    // The UVM Recovery Agent owns test completion. Stop capability-policy
    // polling after the directed VENDOR-disable request has been consumed.
    while (1) {
        usb_event_loop(USB_OCP_CMD_EVENT_LOOP_SLICE, 0u);
        usb_ocp_cmd_service_heartbeat();
        if (usb_ocp_recovery_service_capability_policy()) {
            const uint32_t prot_cap_2 =
                lsu_read_32(SOC_USB_COMBO_RECOVERY_PROT_CAP_2);
            if ((prot_cap_2 &
                 RECOVERY_PROT_CAP_2_AGENT_CAPS_VENDOR_COMMAND_MASK) == 0u) {
                break;
            }
        }
    }

    VPRINTF(LOW, "MCU: USB OCP command-handling capability polling quiesced\n");
    usb_ocp_recovery_wait_for_stop_and_halt(0u);
}
