//********************************************************************************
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
//********************************************************************************
//
// cptra_smoke_test_mcu_trace_buffer_cptra_core (Caliptra core side)
//
// GENERIC_INPUT_WIRES_0[0] requests main (0) or shadow (1) trace.
// After programming and reading back the selector, acknowledge source + 1 in
// GENERIC_OUTPUT_WIRES_1. Keep retiring instructions throughout buffer capture.
//
#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "riscv-csr.h"
#include "soc_ifc.h"
#include "soc_ifc_ss.h"
#include "riscv_hw_if.h"
#include <string.h>
#include <stdint.h>
#include "printf.h"

volatile uint32_t* stdout           = (uint32_t *)STDOUT;
#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

volatile uint32_t  intr_count;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};

void main(void) {
    uint32_t trace_source = UINT32_MAX;
    volatile uint32_t counter = 0;

    while (1) {
        uint32_t requested_source =
            lsu_read_32(CLP_SOC_IFC_REG_CPTRA_GENERIC_INPUT_WIRES_0) &
            SOC_IFC_REG_INTERNAL_TRACE_CTRL_TRACE_SHADOW_CORE_SEL_MASK;

        if (requested_source != trace_source) {
            lsu_write_32(CLP_SOC_IFC_REG_INTERNAL_TRACE_CTRL, requested_source);
            if ((lsu_read_32(CLP_SOC_IFC_REG_INTERNAL_TRACE_CTRL) &
                 SOC_IFC_REG_INTERNAL_TRACE_CTRL_TRACE_SHADOW_CORE_SEL_MASK) !=
                requested_source) {
                VPRINTF(ERROR, "Trace source selector readback mismatch\n");
                SEND_STDOUT_CTRL(0x01);
                while (1);
            }
            trace_source = requested_source;
            lsu_write_32(CLP_SOC_IFC_REG_CPTRA_GENERIC_OUTPUT_WIRES_1,
                         trace_source + 1);
            VPRINTF(LOW, "Caliptra trace source %u selected\n", trace_source);
        }
        counter++;
    }
}
