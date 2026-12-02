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

// Records every USB SRAM write while a legacy EP0 checking window is active.
// Firmware snapshots travel over MCI generic wires so the observation
// mechanism never writes the USB SRAM it is checking.
interface caliptra_ss_usb_legacy_ep0_observer_if (
    input  logic        clk,
    input  logic        utmi_clk,
    input  logic [1:0]  utmi_line_state,
    input  logic        utmi_rxactive,
    input  logic        utmi_rxvalid,
    input  logic        utmi_rxerror,
    input  logic [7:0]  utmi_rxdata,
    input  logic        mem_cs,
    input  logic        mem_web_out,
    input  logic [8:0]  mem_word_addr,
    input  logic [63:0] mem_write_data,
    input  logic [63:0] mem_byte_select,
    input  logic [31:0] fw_snapshot_data,
    input  logic [31:0] fw_snapshot_header,
    input  logic        mcu_axi_awvalid,
    input  logic        mcu_axi_awready,
    input  logic        mcu_axi_bvalid,
    input  logic        mcu_axi_bready,
    input  logic        mcu_axi_arvalid,
    input  logic        mcu_axi_arready,
    input  logic        mcu_axi_rvalid,
    input  logic        mcu_axi_rready,
    input  logic        mcu_axi_rlast,
    output logic [31:0] host_snapshot_ack,
    output logic [31:0] host_mcu_command,
    output logic        host_mcu_command_active
);

    timeunit 1ps;
    timeprecision 1ps;

    localparam int unsigned SNAPSHOT_FIELD_COUNT = 18;
    localparam logic [31:0] SNAPSHOT_VERSION = 32'd1;
    localparam int unsigned CLOCK_PHASE_QUARTERS = 4;
    // USB 2.0 8.3.1, 8.4.1 and 8.5.3: PID + token/CRC5 or
    // PID + eight SETUP bytes + CRC16, as presented by the 8-bit UTMI.
    localparam logic [7:0] USB_PID_SETUP = 8'h2D,
                           USB_PID_DATA0 = 8'hC3,
                           USB_PID_SOF = 8'hA5;
    localparam int unsigned USB_TOKEN_BYTES = 3,
                           USB_SETUP_BYTES = 8,
                           USB_SETUP_PACKET_BYTES = 11;

    localparam int unsigned SNAPSHOT_FIELD_PUBLISH_SEQUENCE = 0;
    localparam int unsigned SNAPSHOT_FIELD_SETUP_WORD0      = 1;
    localparam int unsigned SNAPSHOT_FIELD_SETUP_WORD1      = 2;
    localparam int unsigned SNAPSHOT_FIELD_EP0_OUT_DESC     = 3;
    localparam int unsigned SNAPSHOT_FIELD_EP0_SETUP_DESC   = 4;
    localparam int unsigned SNAPSHOT_FIELD_EP0_IN_DESC      = 5;
    localparam int unsigned SNAPSHOT_FIELD_EP0_RSVD_DESC    = 6;
    localparam int unsigned SNAPSHOT_FIELD_DEVCMDSTAT       = 7;
    localparam int unsigned SNAPSHOT_FIELD_INTSTAT          = 8;
    localparam int unsigned SNAPSHOT_FIELD_INTEN            = 9;
    localparam int unsigned SNAPSHOT_FIELD_CONFIGURATION    = 10;
    localparam int unsigned SNAPSHOT_FIELD_TRANSFERS        = 11;
    localparam int unsigned SNAPSHOT_FIELD_BUS_RESET_COUNT  = 12;
    localparam int unsigned SNAPSHOT_FIELD_EP0_IRQ_COUNT    = 13;
    localparam int unsigned SNAPSHOT_FIELD_EP0_OUT_COUNT    = 14;
    localparam int unsigned SNAPSHOT_FIELD_EP0_IN_COUNT     = 15;
    localparam int unsigned SNAPSHOT_FIELD_DISPATCH_COUNT   = 16;
    localparam int unsigned SNAPSHOT_FIELD_VERSION          = 17;

    localparam logic [7:0] SNAPSHOT_DATA_MAGIC  = 8'hA5;
    localparam logic [7:0] SNAPSHOT_READY_MAGIC = 8'h5A;
    localparam logic [7:0] SNAPSHOT_ACK_MAGIC   = 8'hC3;
    localparam logic [7:0] MCU_COMMAND_MAGIC    = 8'hB7;
    localparam logic [7:0] MCU_COMMAND_ACK_MAGIC = 8'hD6;
    localparam logic [3:0] MCU_COMMAND_PUBLISH_BASELINE = 4'h1;
    localparam logic [3:0] MCU_COMMAND_PUBLISH_POST = 4'h2;
    localparam logic [3:0] MCU_COMMAND_RELEASE_CALIPTRA = 4'h3;
    localparam logic [3:0] MCU_COMMAND_PUBLISH_RESET_POST = 4'h4;
    localparam logic [3:0] MCU_COMMAND_CLEAR_DCON = 4'h5;
    localparam logic [3:0] MCU_COMMAND_SET_DCON = 4'h6;
    localparam logic [3:0] MCU_COMMAND_STOP = 4'h7;
    localparam logic [3:0] MCU_COMMAND_COLLISION_START = 4'h8;
    localparam logic [3:0] MCU_COMMAND_COLLISION_STOP = 4'h9;

    logic [15:0] last_mcu_command_generation = '0;

    localparam logic [1:0] SNAPSHOT_STATE_BASELINE = 2'h1;
    localparam logic [1:0] SNAPSHOT_STATE_POST     = 2'h2;
    localparam logic [4:0] SNAPSHOT_READY_FIELD    = 5'h1F;

    typedef struct {
        logic [15:0] generation;
        logic [8:0]  word_address;
        logic [63:0] data;
        logic [7:0]  byte_enable;
    } usb_sram_write_t;

    usb_sram_write_t observed_writes[$];
    logic [31:0] snapshot_fields[0:SNAPSHOT_FIELD_COUNT-1];
    bit          observation_active;
    bit          snapshot_valid;
    logic [15:0] active_generation;
    logic [15:0] snapshot_generation;
    logic [1:0]  snapshot_state;
    int unsigned mcu_axi_writes_outstanding;
    int unsigned mcu_axi_reads_outstanding;
    realtime core_clock_edge;
    bit core_clock_seen;
    realtime utmi_clock_edge;
    realtime utmi_clock_period;
    bit utmi_clock_seen;
    bit setup_phase_active;
    bit setup_phase_pending;
    bit setup_phase_valid;
    bit setup_phase_error;
    logic [15:0] setup_phase_generation;
    logic [6:0] setup_phase_address;
    logic [63:0] setup_phase_expected_data;
    int unsigned setup_phase_count;
    realtime setup_completion_time;
    realtime setup_core_phase;
    realtime setup_core_period;
    realtime setup_utmi_period;
    int unsigned setup_core_quarter;
    bit rx_packet_active;
    bit rx_packet_error;
    bit rx_setup_token;
    int unsigned rx_packet_bytes;
    logic [7:0] rx_packet[USB_SETUP_PACKET_BYTES];
    realtime se0_start_time;

    clocking phase_rx_cb @(posedge utmi_clk);
        default input #1step;
        input utmi_rxactive, utmi_rxvalid, utmi_rxerror, utmi_rxdata;
    endclocking

    function automatic logic [31:0] make_header(
        input logic [7:0]  magic,
        input logic [1:0]  state,
        input logic [4:0]  field_index,
        input logic [15:0] generation);
        return {
            magic,
            state,
            field_index,
            1'b0,
            generation
        };
    endfunction

    function automatic logic [7:0] byte_enable_mask(
        input logic [63:0] byte_select);
        logic [7:0] result;
        for (int unsigned byte_index = 0; byte_index < 8; byte_index++) begin
            result[byte_index] =
                |byte_select[(byte_index * 8) +: 8];
        end
        return result;
    endfunction

    // The SRAM write-enable is active low.
    always @(posedge clk) begin
        if (setup_phase_pending && core_clock_seen) begin
            // Both edges are observed, not extrapolated from an initial period.
            // A coincident event belongs to phase zero regardless of process order.
            setup_phase_valid = measure_clock_phase(
                setup_completion_time, core_clock_edge, $realtime,
                setup_core_phase, setup_core_period, setup_core_quarter);
            setup_phase_pending = 1'b0;
        end
        core_clock_edge = $realtime;
        core_clock_seen = 1'b1;

        if (observation_active && mem_cs && !mem_web_out) begin
            usb_sram_write_t write_item;
            write_item.generation = active_generation;
            write_item.word_address = mem_word_addr;
            write_item.data = mem_write_data;
            write_item.byte_enable =
                byte_enable_mask(mem_byte_select);
            observed_writes.push_back(write_item);
        end

        case ({
            mcu_axi_awvalid && mcu_axi_awready,
            mcu_axi_bvalid && mcu_axi_bready
        })
            2'b10: mcu_axi_writes_outstanding++;
            2'b01: begin
                if (mcu_axi_writes_outstanding != 0) begin
                    mcu_axi_writes_outstanding--;
                end
            end
            default: ;
        endcase

        case ({
            mcu_axi_arvalid && mcu_axi_arready,
            mcu_axi_rvalid && mcu_axi_rready && mcu_axi_rlast
        })
            2'b10: mcu_axi_reads_outstanding++;
            2'b01: begin
                if (mcu_axi_reads_outstanding != 0) begin
                    mcu_axi_reads_outstanding--;
                end
            end
            default: ;
        endcase
    end

    always @(phase_rx_cb) begin
        if (utmi_clock_seen)
            utmi_clock_period = $realtime - utmi_clock_edge;
        utmi_clock_edge = $realtime;
        utmi_clock_seen = 1'b1;

        if (setup_phase_active) begin
            if (phase_rx_cb.utmi_rxactive === 1'b1) begin
                if (!rx_packet_active) begin
                    rx_packet_bytes = 0;
                    rx_packet_error = 1'b0;
                end
                rx_packet_active = 1'b1;
                if (phase_rx_cb.utmi_rxerror !== 1'b0)
                    rx_packet_error = 1'b1;
                if (phase_rx_cb.utmi_rxvalid === 1'b1) begin
                    if (rx_packet_bytes < USB_SETUP_PACKET_BYTES)
                        rx_packet[rx_packet_bytes] = phase_rx_cb.utmi_rxdata;
                    if (rx_packet_bytes <= USB_SETUP_PACKET_BYTES)
                        rx_packet_bytes++;
                end else if (phase_rx_cb.utmi_rxvalid !== 1'b0) begin
                    rx_packet_error = 1'b1;
                end
            end else if (phase_rx_cb.utmi_rxactive === 1'b0) begin
                if (rx_packet_active) begin
                    logic [63:0] setup_data;
                    rx_packet_error |= (phase_rx_cb.utmi_rxerror !== 1'b0);
                    if (!rx_packet_error && rx_setup_token &&
                        (rx_packet_bytes == USB_SETUP_PACKET_BYTES) &&
                        (rx_packet[0] === USB_PID_DATA0)) begin
                        setup_phase_count++;
                        setup_data = '0;
                        for (int unsigned i = 0; i < USB_SETUP_BYTES; i++)
                            setup_data[i * 8 +: 8] = rx_packet[i + 1];
                        if (setup_data !== setup_phase_expected_data)
                            setup_phase_error = 1'b1;
                        if (setup_phase_count == 1) begin
                            // Public receive boundary: the first UTMI rising
                            // sample with RXActive low after the SETUP DATA0.
                            setup_completion_time = $realtime;
                            setup_utmi_period = utmi_clock_period;
                            setup_phase_pending = 1'b1;
                        end
                    end
                    if (!rx_packet_error &&
                        (rx_packet_bytes == USB_TOKEN_BYTES) &&
                        (rx_packet[0] === USB_PID_SETUP)) begin
                        rx_setup_token =
                            (rx_packet[1][6:0] === setup_phase_address) &&
                            ({rx_packet[2][2:0], rx_packet[1][7]} === 4'd0);
                    end else if ((rx_packet_bytes == 0) ||
                                 (rx_packet[0] !== USB_PID_SOF)) begin
                        rx_setup_token = 1'b0;
                    end
                    rx_packet_active = 1'b0;
                end
            end else begin
                setup_phase_error = 1'b1;
                rx_setup_token = 1'b0;
                rx_packet_active = 1'b0;
            end
        end
    end

    initial begin
        observation_active = 1'b0;
        snapshot_valid = 1'b0;
        active_generation = '0;
        snapshot_generation = '0;
        snapshot_state = '0;
        mcu_axi_writes_outstanding = 0;
        mcu_axi_reads_outstanding = 0;
        core_clock_edge = 0.0;
        core_clock_seen = 1'b0;
        utmi_clock_edge = 0.0;
        utmi_clock_period = 0.0;
        utmi_clock_seen = 1'b0;
        setup_phase_active = 1'b0;
        setup_phase_pending = 1'b0;
        setup_phase_valid = 1'b0;
        setup_phase_error = 1'b0;
        rx_packet_active = 1'b0;
        rx_setup_token = 1'b0;
        se0_start_time = 0.0;
        host_snapshot_ack = '0;
        host_mcu_command = '0;
        host_mcu_command_active = 1'b0;
        observed_writes.delete();
        for (int unsigned field_index = 0;
             field_index < SNAPSHOT_FIELD_COUNT;
             field_index++) begin
            snapshot_fields[field_index] = '0;
        end
    end

    // Receives one complete firmware snapshot. Every field is acknowledged
    // before firmware advances, and the final READY header is published only
    // after firmware has returned to the active EP0 service loop.
    task automatic receive_snapshot(
        input  logic [1:0]  state,
        input  logic [15:0] generation,
        input  time         timeout,
        output bit          found);

        found = 1'b0;
        snapshot_valid = 1'b0;
        host_snapshot_ack = '0;

        fork : receive_snapshot_timeout
            begin
                for (int unsigned field_index = 0;
                     field_index < SNAPSHOT_FIELD_COUNT;
                     field_index++) begin
                    logic [31:0] expected_header;
                    expected_header = make_header(
                        SNAPSHOT_DATA_MAGIC,
                        state,
                        field_index[4:0],
                        generation);
                    wait (fw_snapshot_header == expected_header);
                    snapshot_fields[field_index] =
                        fw_snapshot_data;
                    host_snapshot_ack = make_header(
                        SNAPSHOT_ACK_MAGIC,
                        state,
                        field_index[4:0],
                        generation);
                    wait (fw_snapshot_header != expected_header);
                    host_snapshot_ack = '0;
                end

                wait (fw_snapshot_header == make_header(
                    SNAPSHOT_READY_MAGIC,
                    state,
                    SNAPSHOT_READY_FIELD,
                    generation));
                // The MCI register output changes when write data is accepted,
                // before the AXI write response returns. Drain the MCU LSU
                // write channel so ending a test cannot strand the final
                // READY-header response.
                wait (mcu_axi_writes_outstanding == 0);
                snapshot_state = state;
                snapshot_generation = generation;
                snapshot_valid = 1'b1;
                found = 1'b1;
            end
            begin
                #(timeout);
            end
        join_any
        disable receive_snapshot_timeout;
        host_snapshot_ack = '0;
    endtask

    function automatic logic [31:0] make_mcu_command(
        input logic [3:0]  opcode,
        input logic [15:0] generation,
        input logic [3:0]  expected_legacy_dispatch_delta);
        return {
            MCU_COMMAND_MAGIC,
            opcode,
            expected_legacy_dispatch_delta,
            generation
        };
    endfunction

    function automatic logic [31:0] make_mcu_command_ack(
        input logic [3:0]  opcode,
        input logic [15:0] generation,
        input logic [3:0]  expected_legacy_dispatch_delta);
        return {
            MCU_COMMAND_ACK_MAGIC,
            opcode,
            expected_legacy_dispatch_delta,
            generation
        };
    endfunction

    // Firmware acknowledges command sampling before performing the requested
    // publication. Holding the command until that acknowledgement prevents a
    // generic-wire pulse from being missed by polling firmware.
    task automatic issue_mcu_command_bounded(
        input  logic [3:0]  opcode,
        input  logic [15:0] generation,
        input  logic [3:0]  expected_legacy_dispatch_delta,
        input  time         timeout,
        output bit          acknowledged);

        logic [31:0] expected_ack;

        acknowledged = 1'b0;
        host_mcu_command = make_mcu_command(
            opcode, generation, expected_legacy_dispatch_delta);
        host_mcu_command_active = 1'b1;
        expected_ack = make_mcu_command_ack(
            opcode, generation, expected_legacy_dispatch_delta);

        fork : mcu_command_ack_timeout
            begin
                wait (fw_snapshot_header === expected_ack);
                acknowledged = 1'b1;
            end
            begin
                #(timeout);
            end
        join_any
        disable mcu_command_ack_timeout;

        if (acknowledged) begin
            last_mcu_command_generation = generation;
        end
        host_mcu_command_active = 1'b0;
        host_mcu_command = '0;
    endtask

    function automatic bit start_window(input logic [15:0] generation);
        if (!snapshot_valid ||
            (snapshot_state != SNAPSHOT_STATE_BASELINE) ||
            (snapshot_generation != generation)) begin
            $error({"USB legacy EP0 observation window requires a matching ",
                    "generation-qualified baseline snapshot."});
            return 1'b0;
        end
        observed_writes.delete();
        active_generation = generation;
        observation_active = 1'b1;
        return 1'b1;
    endfunction

    function automatic void stop_window();
        observation_active = 1'b0;
    endfunction

    function automatic int unsigned write_count();
        return observed_writes.size();
    endfunction

    function automatic usb_sram_write_t get_write(
        input int unsigned index);
        return observed_writes[index];
    endfunction

    function automatic logic [8:0] get_write_word_address(
        input int unsigned index);
        return observed_writes[index].word_address;
    endfunction

    function automatic logic [63:0] get_write_data(
        input int unsigned index);
        return observed_writes[index].data;
    endfunction

    function automatic logic [7:0] get_write_byte_enable(
        input int unsigned index);
        return observed_writes[index].byte_enable;
    endfunction

    function automatic logic [31:0] get_snapshot_field(
        input int unsigned field_index);
        return snapshot_fields[field_index];
    endfunction

    task automatic wait_launch_phase(input int unsigned phase_index);
        case (phase_index)
            0: @(posedge utmi_clk);
            1: @(negedge utmi_clk);
            2: @(posedge clk);
            3: @(negedge clk);
            4: begin @(posedge utmi_clk); #1ps; end
            5: begin @(negedge utmi_clk); #1ps; end
            6: begin @(posedge clk); #1ps; end
            7: begin @(negedge clk); #1ps; end
            default: @(posedge utmi_clk);
        endcase
    endtask

    task automatic wait_for_mcu_axi_idle(
        input time timeout,
        output bit idle);

        localparam int unsigned QUIET_CYCLES = 4;

        idle = 1'b0;
        fork : mcu_axi_idle_timeout
            begin
                while (!idle) begin
                    bit quiet;

                    wait ((mcu_axi_writes_outstanding == 0) &&
                          (mcu_axi_reads_outstanding == 0));
                    quiet = 1'b1;
                    repeat (QUIET_CYCLES) begin
                        @(negedge clk);
                        if ((mcu_axi_writes_outstanding != 0) ||
                            (mcu_axi_reads_outstanding != 0) ||
                            (mcu_axi_awvalid && mcu_axi_awready) ||
                            (mcu_axi_arvalid && mcu_axi_arready)) begin
                            quiet = 1'b0;
                        end
                    end
                    if (quiet) begin
                        idle = 1'b1;
                    end
                end
            end
            begin
                #(timeout);
            end
        join_any
        disable mcu_axi_idle_timeout;
    endtask

    function automatic bit measure_clock_phase(
        input realtime event_time,
        input realtime left_edge,
        input realtime right_edge,
        output realtime phase,
        output realtime period,
        output int unsigned quarter);

        phase = 0.0;
        period = 0.0;
        quarter = 0;
        if ((right_edge <= left_edge) || (event_time < left_edge) ||
            (event_time > right_edge))
            return 1'b0;
        period = right_edge - left_edge;
        phase = (event_time == right_edge) ? 0.0 : event_time - left_edge;
        quarter = int'($floor(CLOCK_PHASE_QUARTERS * phase / period));
        return 1'b1;
    endfunction

    function automatic void arm_setup_phase_observation(
        input logic [15:0] generation,
        input logic [6:0] address,
        input logic [63:0] expected_data);

        setup_phase_generation = generation;
        setup_phase_address = address;
        setup_phase_expected_data = expected_data;
        setup_phase_count = 0;
        setup_phase_pending = 1'b0;
        setup_phase_valid = 1'b0;
        setup_phase_error = 1'b0;
        rx_packet_active = 1'b0;
        rx_setup_token = 1'b0;
        setup_phase_active = 1'b1;
    endfunction

    function automatic bit finish_setup_phase_observation(
        input logic [15:0] generation,
        output realtime completion_time,
        output realtime core_phase,
        output realtime core_period,
        output realtime utmi_period,
        output int unsigned core_quarter,
        output int unsigned completions);

        setup_phase_active = 1'b0;
        completion_time = setup_completion_time;
        core_phase = setup_core_phase;
        core_period = setup_core_period;
        utmi_period = setup_utmi_period;
        core_quarter = setup_core_quarter;
        completions = setup_phase_count;
        return (generation === setup_phase_generation) &&
            (completions == 1) && setup_phase_valid &&
            !setup_phase_pending && !setup_phase_error &&
            (utmi_period > 0.0);
    endfunction

    function automatic void arm_reset_signal_observation();
        se0_start_time =
            (utmi_line_state == 2'b00) ? $realtime : 0.0;
    endfunction

    task automatic wait_for_reset_signal_bounded(
        input time timeout,
        output bit observed,
        output time duration);

        observed = 1'b0;
        duration = 0;
        fork : reset_signal_timeout
            begin
                if (se0_start_time == 0.0) begin
                    wait (utmi_line_state == 2'b00);
                    se0_start_time = $realtime;
                end
                wait (utmi_line_state != 2'b00);
                duration = time'($realtime - se0_start_time);
                observed = 1'b1;
            end
            begin
                #(timeout);
            end
        join_any
        disable reset_signal_timeout;
        se0_start_time = 0.0;
    endtask

endinterface : caliptra_ss_usb_legacy_ep0_observer_if
