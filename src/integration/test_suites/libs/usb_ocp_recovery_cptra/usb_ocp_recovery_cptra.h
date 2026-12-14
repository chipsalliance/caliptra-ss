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

#ifndef USB_OCP_RECOVERY_CPTRA_H
#define USB_OCP_RECOVERY_CPTRA_H

#include <stdint.h>

#define CPTRA_USB_OCP_RECOVERY_DMA_RETRIES 3u
#define CPTRA_USB_OCP_RECOVERY_RETRY_DELAY 16u
#define CPTRA_USB_OCP_RECOVERY_DMA_IDLE_POLLS 1000000u
#define CPTRA_USB_OCP_RECOVERY_PROTOCOL_ERROR_GENERAL 0xFFu
// Host activation code (OCP Recovery v1.1 Sec 9.2); also its AXI W1C acknowledgment mask.
#define CPTRA_USB_OCP_RECOVERY_ACTIVATE_CODE 0x0Fu

#define CPTRA_USB_OCP_FW_COMMAND_MAGIC 0x4F435041u
#define CPTRA_USB_OCP_FW_COMMAND_SET_PATH_DISABLE 0x01u
#define CPTRA_USB_OCP_FW_COMMAND_CLEAR_PATH_DISABLE 0x02u
#define CPTRA_USB_OCP_FW_COMMAND_FLOW_ADVANCE 0x03u
#define CPTRA_USB_OCP_FW_COMMAND_FLOW_COMPLETE 0x04u

#define CPTRA_USB_OCP_FW_STATE_COMMAND_BUSY 0x1Fu
#define CPTRA_USB_OCP_FW_STATE_PATH_READY 0x20u
#define CPTRA_USB_OCP_FW_STATE_PATH_DISABLED 0x21u
#define CPTRA_USB_OCP_FW_STATE_PATH_ENABLED 0x22u
#define CPTRA_USB_OCP_FW_STATE_COMMAND_ERROR 0x2Fu
#define CPTRA_USB_OCP_FW_STATE_RECOVERY_PENDING 0x30u
#define CPTRA_USB_OCP_FW_STATE_FLOW_BOOTING_READY 0x32u
#define CPTRA_USB_OCP_FW_STATE_FLOW_SUCCESS_READY 0x33u
#define CPTRA_USB_OCP_FW_STATE_FLOW_COMPLETE 0x34u

typedef struct {
    uint32_t initial_delay_cycles;
    uint32_t words_per_service;
    uint32_t inter_service_delay_cycles;
} cptra_usb_ocp_recovery_drain_config_t;

uint64_t cptra_usb_ocp_recovery_get_base(void);

uint8_t cptra_usb_ocp_recovery_read_dword(uint64_t address,
                                          uint32_t *value);

uint8_t cptra_usb_ocp_recovery_read_dword_retry(uint64_t address,
                                                uint32_t *value);

uint8_t cptra_usb_ocp_recovery_write_dword(uint64_t address,
                                           uint32_t value);

// Pack AXI write data: CMS and REC_IMG_SEL are new values; the activation
// byte selects bits to clear, not a new value for ACTIVATE_REC_IMG.
uint32_t cptra_usb_ocp_recovery_pack_ctrl(uint8_t cms,
                                          uint8_t image_selection,
                                          uint8_t activate_w1c);

uint8_t cptra_usb_ocp_recovery_read_device_status(uint8_t *device_status);
uint8_t cptra_usb_ocp_recovery_write_device_status(uint8_t device_status,
                                                    uint16_t reason_code);
uint8_t cptra_usb_ocp_recovery_write_recovery_status(
    uint8_t recovery_status, uint8_t image_index, uint8_t vendor_status);
uint8_t cptra_usb_ocp_recovery_read_recovery_status(uint32_t *word);
uint8_t cptra_usb_ocp_recovery_read_hw_status(uint32_t *word);
uint8_t cptra_usb_ocp_recovery_write_hw_status(uint32_t word);
uint8_t cptra_usb_ocp_recovery_wait_payload_available(uint32_t poll_iterations);
uint8_t cptra_usb_ocp_recovery_wait_image_activated(uint32_t poll_iterations);

uint8_t cptra_usb_ocp_recovery_stream_fifo_to_axi(
    uint64_t destination,
    uint32_t byte_count,
    uint16_t block_size);

uint8_t cptra_usb_ocp_recovery_read_axi_payload(
    uint64_t source,
    uint32_t *destination,
    uint32_t byte_count);

uint8_t cptra_usb_ocp_recovery_poll_device_status(
    uint8_t target_status,
    uint32_t poll_iterations,
    uint32_t consecutive_dma_error_limit,
    uint8_t *last_status);

uint32_t cptra_usb_ocp_recovery_read_image_size_words(void);

uint8_t cptra_usb_ocp_recovery_read_fifo_status(uint8_t *fifo_status,
                                                uint32_t *write_index,
                                                uint32_t *read_index,
                                                uint32_t *fifo_size);

uint8_t cptra_usb_ocp_recovery_drain_fifo(uint32_t image_size_words,
                                          uint32_t *destination,
                                          uint32_t destination_words);

uint8_t cptra_usb_ocp_recovery_drain_fifo_configured(
    uint32_t image_size_words,
    uint32_t *destination,
    uint32_t destination_words,
    const cptra_usb_ocp_recovery_drain_config_t *config);

// -------------------------------------------------------------------------
// Access-semantics CPUif and firmware-synchronization helpers.
//
// cptra_usb_ocp_recovery_signal_state
//   Writes a firmware state code and optional data byte into
//   SS_GENERIC_FW_EXEC_CTRL_0[10:3] and [18:11] respectively.
//   The SS top exports these bits at fw_exec_ctrl_o[7:0] and [15:8].
//   Bits [2:0] are left zero; they are not exported by the SS top.
//   May be called from any test that needs to publish a handshake state.
//
// cptra_usb_ocp_recovery_read_device_status_word
//   Reads the full 32-bit DEVICE_STATUS_0 word via DMA (with retry).
//   PROT_ERROR occupies bits [15:8] of the returned word.
//   This read is non-destructive with respect to source-qualified clear:
//   only Recovery Agent USB reads clear PROT_ERROR per OCP Recovery v1.1
//   Sec 9.1.
//
// cptra_usb_ocp_recovery_read_device_reset / write_device_reset
//   Raw DMA word access. RESET_CTRL is W1C on AXI; FORCED_RECOVERY and
//   IF_CTRL are RW. A zero RESET_CTRL byte preserves a pending request.
//
// cptra_usb_ocp_recovery_read_recovery_ctrl / write_recovery_ctrl
//   Raw DMA word access. ACTIVATE_REC_IMG is W1C on AXI; CMS and REC_IMG_SEL
//   are RW. USB Recovery Agent writes use the command encodings in Sec 9.2.
//
// cptra_usb_ocp_recovery_write_activation_w1c
//   Write only the requested clear bits, preserving the current CMS and
//   REC_IMG_SEL. The RA must keep those fields stable and wait until
//   ACTIVATE_REC_IMG has been cleared before submitting another activation,
//   even for the same CMS and image selection.
//
// cptra_usb_ocp_recovery_read_indirect_fifo_ctrl / write_indirect_fifo_ctrl
//   Read/write the INDIRECT_FIFO_CTRL_0 register word via DMA (with retry).
//
// cptra_usb_ocp_recovery_read_caliptra_status
//   Read the CALIPTRA_STATUS register word via DMA (with retry).
//
// cptra_usb_ocp_recovery_read_caliptra_ctrl
//   Read the CALIPTRA_CTRL register word via DMA (with retry).
//
// cptra_usb_ocp_recovery_read_batch_aborted
//   Read CALIPTRA_STATUS.BATCH_ABORTED through the Caliptra CPUif.
//
// cptra_usb_ocp_recovery_set_path_disable
//   Writes CALIPTRA_CTRL.OCP_PATH_DISABLE through the Caliptra CPUif and
//   verifies the requested state by readback.
//
// cptra_usb_ocp_recovery_request_general_protocol_error
//   Issues the firmware-only CALIPTRA_CTRL.OCP_PROTOCOL_ERROR_GENERAL request
//   independently of CALIPTRA_STATUS.BATCH_ABORTED. The write preserves
//   OCP_PATH_DISABLE and refuses access if OCP_CLAIM_ABORT is still set (3).
//   Access failure returns 1; success returns 0, not proof of hardware admission.
//   Hardware drops requests during a FIFO reservation without deferred replay.
//
// cptra_usb_ocp_recovery_read_fw_command
//   Reads the two Caliptra generic-input words used by the UVM-to-firmware
//   command channel.
//
// cptra_usb_ocp_recovery_signal_state_generation
//   Publishes state, data, and a generation number in disjoint fields of the
//   SS_GENERIC_FW_EXEC_CTRL registers.
// -------------------------------------------------------------------------

void cptra_usb_ocp_recovery_signal_state(uint8_t state, uint8_t data);

// Publish firmware completion through FW_EXEC_CTRL_0[2] without changing the
// last state, data, or generation. Call only after all firmware work finishes.
// This releases the MCU's GO wait; UVM, not firmware, owns simulation success.
void cptra_usb_ocp_recovery_publish_completion(void);

uint8_t cptra_usb_ocp_recovery_read_device_status_word(uint32_t *word);

uint8_t cptra_usb_ocp_recovery_read_device_reset(uint32_t *val);
uint8_t cptra_usb_ocp_recovery_write_device_reset(uint32_t val);

uint8_t cptra_usb_ocp_recovery_read_recovery_ctrl(uint32_t *val);
uint8_t cptra_usb_ocp_recovery_write_recovery_ctrl(uint32_t val);
uint8_t cptra_usb_ocp_recovery_write_activation_w1c(uint8_t clear_bits);

uint8_t cptra_usb_ocp_recovery_read_indirect_fifo_ctrl(uint32_t *val);
uint8_t cptra_usb_ocp_recovery_write_indirect_fifo_ctrl(uint32_t val);

uint8_t cptra_usb_ocp_recovery_read_caliptra_ctrl(uint32_t *val);
uint8_t cptra_usb_ocp_recovery_read_caliptra_status(uint32_t *val);
uint8_t cptra_usb_ocp_recovery_read_batch_aborted(uint8_t *aborted);

uint8_t cptra_usb_ocp_recovery_read_device_status_prot_error(
    uint8_t *prot_error);
uint8_t cptra_usb_ocp_recovery_verify_device_status_prot_error_stable(
    uint8_t *prot_error);
uint8_t cptra_usb_ocp_recovery_read_path_disable(uint8_t *disabled);
uint8_t cptra_usb_ocp_recovery_set_path_disable(uint8_t disabled);
uint8_t cptra_usb_ocp_recovery_request_general_protocol_error(void);

void cptra_usb_ocp_recovery_read_fw_command(uint32_t *command_word,
                                            uint32_t *command_magic);

void cptra_usb_ocp_recovery_signal_state_generation(uint8_t state,
                                                    uint8_t data,
                                                    uint16_t generation);

#endif // USB_OCP_RECOVERY_CPTRA_H
