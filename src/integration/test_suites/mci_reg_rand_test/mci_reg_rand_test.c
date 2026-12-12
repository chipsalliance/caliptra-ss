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

#include "mci.h"
#include "soc_address_map.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include "soc_ifc.h"
#include "caliptra_ss_lc_ctrl_address_map.h"
#include "caliptra_ss_lib.h"
#include "fuse_ctrl.h"
#include "lc_ctrl.h"
#include "veer-csr.h"

volatile char* stdout = (char *)SOC_MCI_TOP_MCI_REG_DEBUG_OUT;
volatile int error_count = 0;
volatile int rst_count  = 0;

#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

static void reset_control_predictions(reset_type_t reset_type) {
    mci_register_group_t groups[] = {
        REG_GROUP_CAPABILITIES, REG_GROUP_SS,
        REG_GROUP_MCI_MBOX0, REG_GROUP_MCI_MBOX0_RW1S,
        REG_GROUP_MCI_MBOX1, REG_GROUP_MCI_MBOX1_RW1S
    };

    reset_exp_reg_data(&g_expected_data_dict, reset_type, groups,
                      sizeof(groups) / sizeof(groups[0]));
    error_count += read_register_group_and_verify(REG_GROUP_SS, &g_expected_data_dict, false, reset_type);
    error_count += read_register_group_and_verify(REG_GROUP_MCI_MBOX0_RW1S, &g_expected_data_dict, false, reset_type);
    error_count += read_register_group_and_verify(REG_GROUP_MCI_MBOX1_RW1S, &g_expected_data_dict, false, reset_type);
    error_count += read_register_group_and_verify(REG_GROUP_MCI_MBOX0, &g_expected_data_dict, false, reset_type);
    error_count += read_register_group_and_verify(REG_GROUP_MCI_MBOX1, &g_expected_data_dict, false, reset_type);
    VPRINTF(LOW, "MCI lock reset predictions checked: reset=%d\n", reset_type);
}

static void write_and_predict(uint32_t address, uint32_t value) {
    if (set_reg_exp_data(&g_expected_data_dict, address, value, get_register_mask(address), true)) {
        handle_error("Cannot predict MCI register 0x%08x\n", address);
    }
    mci_reg_write(address, value);
}

static void exercise_mailbox_locks(bool lock_all) {
    const mci_register_group_t user_groups[] = { REG_GROUP_MCI_MBOX0, REG_GROUP_MCI_MBOX1 };
    const mci_register_group_t lock_groups[] = { REG_GROUP_MCI_MBOX0_RW1S, REG_GROUP_MCI_MBOX1_RW1S };

    for (int mbox = 0; mbox < 2; mbox++) {
        int count = get_register_count(lock_groups[mbox]);
        uint32_t lock_mask = (1u << count) - 1;
        if (!lock_all) {
            // Keep both permissions reachable; vary slots and combinations across seeds.
            lock_mask = 1 + xorshift32() % (lock_mask - 1);
        }
        for (int slot = 0; slot < count; slot++) {
            const mci_register_info_t *lock = get_register_info(lock_groups[mbox], slot);
            uint32_t locked = (lock_mask >> slot) & 1u;
            write_and_predict(lock->address, (xorshift32() & ~1u) | locked);
        }
        error_count += read_register_group_and_verify(lock_groups[mbox], &g_expected_data_dict, false, COLD_RESET);

        write_to_register_group_and_track(lock_groups[mbox], 0, &g_expected_data_dict);
        error_count += read_register_group_and_verify(lock_groups[mbox], &g_expected_data_dict, false, COLD_RESET);

        for (int slot = 0; slot < count; slot++) {
            const mci_register_info_t *user = get_register_info(user_groups[mbox], slot);
            uint32_t expected;
            if (get_reg_exp_data(&g_expected_data_dict, user->address, &expected)) {
                handle_error("Missing expected mailbox user at 0x%08x\n", user->address);
            }
            write_and_predict(user->address, ~expected);
        }
        error_count += read_register_group_and_verify(user_groups[mbox], &g_expected_data_dict, false, COLD_RESET);
        VPRINTF(LOW, "MCI mailbox lock checks: reset_count=%d mbox=%d locked_slots=0x%x lock_all=%d\n",
                rst_count, mbox, lock_mask, lock_all);
    }
}

void main(void) {

    rst_count++;
    VPRINTF(LOW, "----------------\nrst count = %d\n----------------\n", rst_count);


    VPRINTF(LOW, "==================\nMCI Registers Test\n==================\n\n");

    mci_register_group_t mci_reg_groups[] = {
        REG_GROUP_CAPABILITIES,
        REG_GROUP_STATUS,
        REG_GROUP_WATCHDOG,
        REG_GROUP_MCU,
        REG_GROUP_CONTROL,
        REG_GROUP_MCI_MBOX0,
        REG_GROUP_MCI_MBOX1,
        REG_GROUP_DFT,
        REG_GROUP_DEBUG,
        REG_GROUP_GENERIC_WIRES
    };

    const int num_groups =  sizeof(mci_reg_groups) / sizeof(mci_reg_groups[0]);

    if (rst_count == 1) {

        mci_init();
        reset_control_predictions(COLD_RESET);

        // Exclude registers from writing during group write
        exclude_register(SOC_MCI_TOP_MCI_REG_MCI_BOOTFSM_GO);
        exclude_register(SOC_MCI_TOP_MCI_REG_CPTRA_BOOT_GO);
        
        // Loop through all RW register groups
        for (int i = 0; i < num_groups; i++) {
            mci_register_group_t group = mci_reg_groups[i];
                
            // Write random values to all registers in this group
            write_random_to_register_group_and_track(group, &g_expected_data_dict);  
                
            // Read registers and verify data matches
            error_count += read_register_group_and_verify(group, &g_expected_data_dict, false, COLD_RESET);
        }

        exercise_mailbox_locks(false);

        // Lock registers with SS_CONFIG_DONE_STICKY and SS_CONFIG_DONE registers by writing 0x1 to them
        write_to_register_group_and_track(REG_GROUP_SS, 0x1, &g_expected_data_dict); 

        error_count += read_register_group_and_verify(REG_GROUP_SS, &g_expected_data_dict, false, COLD_RESET);
        write_to_register_group_and_track(REG_GROUP_SS, 0, &g_expected_data_dict);
        error_count += read_register_group_and_verify(REG_GROUP_SS, &g_expected_data_dict, false, COLD_RESET);

        // Loop through all RW register groups -- sticky registers should not be updated
        for (int i = 0; i < num_groups; i++) {
            mci_register_group_t group = mci_reg_groups[i];

            // Write random values to all registers in this group
            write_random_to_register_group_and_track(group, &g_expected_data_dict);  
                
            // Read registers and verify data matches
            error_count += read_register_group_and_verify(group, &g_expected_data_dict, false, COLD_RESET);   
        }

        // Previously unlocked slots must remain lockable after SS_CONFIG_DONE.
        exercise_mailbox_locks(true);

        // Issue warm reset
        SEND_STDOUT_CTRL(TB_CMD_WARM_RESET);

        // Halt the MCU
        csr_write_mpmc_halt();

    } else if (rst_count == 2) {

        reset_control_predictions(WARM_RESET);

        // Read all registers, expect register values to be retained fr sticky registers
        for (int i = 0; i < num_groups; i++) {
            mci_register_group_t group = mci_reg_groups[i];

            // Read registers and verify data matches
            error_count += read_register_group_and_verify(group, &g_expected_data_dict, true, WARM_RESET);

            // Write random values to all registers in this group
            write_random_to_register_group_and_track(group, &g_expected_data_dict);  
                            
            // Read registers and verify data matches
            error_count += read_register_group_and_verify(group, &g_expected_data_dict, false, WARM_RESET);     
        }

        exercise_mailbox_locks(false);

        // Issue cold reset
        SEND_STDOUT_CTRL(TB_CMD_COLD_RESET);

        // Halt the MCU
        csr_write_mpmc_halt();

    } else if (rst_count == 3) {

        reset_control_predictions(COLD_RESET);

        // Read all registers, expect register values to be reset
        for (int i = 0; i < num_groups; i++) {
            mci_register_group_t group = mci_reg_groups[i];

            // Read registers and verify data matches
            error_count += read_register_group_and_verify(group, &g_expected_data_dict, true, COLD_RESET);
        }

        exercise_mailbox_locks(false);
    }

    VPRINTF(LOW, "\nMCI Register Access Tests Completed\n");

    for (uint8_t ii = 0; ii < 160; ii++) {
        __asm__ volatile ("nop"); // Sleep loop as "nop"
    }

    if (error_count == 0 ) {
        SEND_STDOUT_CTRL(TB_CMD_TEST_PASS);
    } else {
        SEND_STDOUT_CTRL(TB_CMD_TEST_FAIL);
    }
}
