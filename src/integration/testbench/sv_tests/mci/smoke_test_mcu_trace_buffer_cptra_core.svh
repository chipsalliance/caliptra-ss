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
// smoke_test_mcu_trace_buffer_cptra_core
//
// Check main and shadow Caliptra trace through both mux levels and buffer readback.
// Generic input bit 0 requests the source; companion firmware acknowledges
// source + 1 in generic output word 1 after programming its internal selector.

task smoke_test_mcu_trace_buffer_cptra_core();
    localparam int TIMEOUT_CYCLES = 40000;
    logic [31:0] wr_ptr_start;
    logic [103:0] main_trace, shadow_trace, actual_trace, expected_trace;
    bit ptr_moved;
    int cycles;

    $display("[%t] Starting smoke test for MCU Trace Buffer - Caliptra core source", $time);

    force `CPTRA_SS_TOP_PATH.cptra_ss_cptra_core_generic_input_wires_i[0] = 1'b0;
    wait_debug_unlock();

    bfm_axi_write_single(`SOC_MCI_TOP_MCU_TRACE_BUFFER_CSR_CTRL, $urandom(),
                         `MCU_TRACE_BUFFER_CSR_CTRL_CPTRA_CORE_SEL_MASK);
    bfm_axi_read_check(`SOC_MCI_TOP_MCU_TRACE_BUFFER_CSR_CTRL, $urandom(),
                       `MCU_TRACE_BUFFER_CSR_CTRL_CPTRA_CORE_SEL_MASK);

    halt_mcu_core(TIMEOUT_CYCLES);

    for (int source = 0; source < 2; source++) begin
        if (source == 1) begin
            force `CPTRA_SS_TOP_PATH.cptra_ss_cptra_core_generic_input_wires_i[0] = 1'b1;
        end

        for (cycles = 0; cycles < TIMEOUT_CYCLES; cycles++) begin
            @(negedge `MCI_PATH.i_mci_mcu_trace_buffer.clk);
            if (`CPTRA_SS_TOP_PATH.cptra_ss_cptra_core_generic_output_wires_o[63:32] ===
                32'(source + 1)) begin
                break;
            end
        end
        if (cycles == TIMEOUT_CYCLES) begin
            $fatal(1, "Timed out waiting for Caliptra trace source %0d acknowledgement", source);
        end
        if (`CPTRA_SS_TOP_PATH.caliptra_top_dut.trace_shadow_core_sel !== (source != 0)) begin
            $fatal(1, "Caliptra trace source %0d selector mismatch", source);
        end

        wr_ptr_start = mcu_trace_buffer_wr_ptr;
        ptr_moved = 0;
        for (cycles = 0; cycles < TIMEOUT_CYCLES; cycles++) begin
            @(negedge `MCI_PATH.i_mci_mcu_trace_buffer.clk);
            main_trace = {
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_valid_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_insn_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_address_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_exception_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_ecause_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_interrupt_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.main_trace_rv_i_tval_ip
            };
            shadow_trace = {
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_valid_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_insn_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_address_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_exception_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_ecause_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_interrupt_ip,
                `CPTRA_SS_TOP_PATH.caliptra_top_dut.shadow_trace_rv_i_tval_ip
            };
            actual_trace = {
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_valid_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_insn_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_address_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_exception_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_ecause_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_interrupt_ip,
                `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_tval_ip
            };
            expected_trace = source ? shadow_trace : main_trace;
            if (actual_trace !== expected_trace) begin
                $fatal(1, "Caliptra trace source %0d mux mismatch: expected %h, got %h",
                       source, expected_trace, actual_trace);
            end
            if (mcu_trace_buffer_wr_ptr !== wr_ptr_start) begin
                ptr_moved = 1;
            end
            if (ptr_moved && (mcu_trace_buffer_wr_ptr === wr_ptr_start)) begin
                break;
            end
        end
        if (cycles == TIMEOUT_CYCLES) begin
            $fatal(1, "Timed out filling trace buffer from Caliptra source %0d", source);
        end
        // Capture and monitor updates have settled at this falling edge.
        force `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_valid_ip = '0;

        bfm_axi_read_check(`SOC_MCI_TOP_MCU_TRACE_BUFFER_CSR_STATUS, $urandom(),
                           (`MCU_TRACE_BUFFER_CSR_STATUS_VALID_DATA_MASK |
                            `MCU_TRACE_BUFFER_CSR_STATUS_WRAPPED_MASK));
        bfm_axi_read_check(`SOC_MCI_TOP_MCU_TRACE_BUFFER_CSR_WRITE_PTR, $urandom(),
                           mcu_trace_buffer_wr_ptr);
        check_mcu_trace_buffer();
        $display("[%t] Caliptra trace source %0d buffer matched", $time, source);

        @(negedge `MCI_PATH.i_mci_mcu_trace_buffer.clk);
        release `CPTRA_SS_TOP_PATH.cptra_trace_rv_i_valid_ip;
    end
    release `CPTRA_SS_TOP_PATH.cptra_ss_cptra_core_generic_input_wires_i[0];
    end_test_successful_req();

endtask
