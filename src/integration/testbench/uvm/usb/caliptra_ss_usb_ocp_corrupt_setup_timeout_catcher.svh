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

`ifndef CALIPTRA_SS_USB_OCP_CORRUPT_SETUP_TIMEOUT_CATCHER_SV
`define CALIPTRA_SS_USB_OCP_CORRUPT_SETUP_TIMEOUT_CATCHER_SV

// USB 2.0 8.7.1/8.7.2: a corrupt SETUP token requires silence, not a handshake.
class caliptra_ss_usb_ocp_corrupt_setup_timeout_catcher extends uvm_report_catcher;
    typedef caliptra_ss_usb_ocp_arbiter_packet_callback cb_t;
    localparam string EXPECTED_ID =
        "register_fail:LINK 20 TIMING CHECKS:COMMON:tend_to_end_delay_check";
    localparam int unsigned SETUP_DATA_BYTES = 8;
    uvm_report_object link_reporter;
    cb_t packet_callback;
    logic [15:0] generation;
    bit [6:0] device_address;
    time response_bound;
    bit armed;
    int unsigned matched_reports;

    function new(string name = "corrupt_setup_timeout_catcher");
        super.new(name);
        matched_reports = 0;
    endfunction

    function bit ocp_stall_check_expected_timeout(
        input uvm_report_object reporter, input uvm_severity severity,
        input string report_id, input realtime reported_at);
        cb_t::packet_record_t record;
        int unsigned packets;
        realtime data_end;
        if (!armed || (matched_reports != 0) || (link_reporter == null) ||
            (reporter != link_reporter) || (severity != UVM_ERROR) ||
            (report_id != EXPECTED_ID) || (packet_callback == null) ||
            (response_bound == 0) || $isunknown(generation) ||
            (generation === '0))
            return 1'b0;
        if (!packet_callback.ocp_check_no_device_response() ||
            (packet_callback.corruption_count() != 1) ||
            (packet_callback.accepted_setup_count() != 0))
            return 1'b0;
        packets = 0;
        data_end = 0;
        for (int unsigned i = 0; i < packet_callback.packet_count(); i++) begin
            record = packet_callback.get_packet(i);
            if (record.pid_name == svt_usb_packet::SOF) continue;
            if ((record.generation !== generation) ||
                (record.direction != cb_t::PACKET_TX) || !record.target_valid ||
                (record.device_address != device_address) ||
                (record.endpoint_number != 0) || record.data_error_detected)
                return 1'b0;
            case (packets)
                0: if ((record.pid_type != svt_usb_packet::TOKEN) ||
                       (record.pid_name != svt_usb_packet::SETUP) ||
                       !record.crc_error_detected)
                       return 1'b0;
                1: begin
                    if ((record.pid_type != svt_usb_packet::DATA) ||
                        (record.pid_name != svt_usb_packet::DATA0) ||
                        (record.data_length != SETUP_DATA_BYTES) ||
                        record.crc_error_detected)
                        return 1'b0;
                    data_end = record.observed_at;
                end
                default: return 1'b0;
            endcase
            packets++;
        end
        return (packets == 2) && (reported_at > data_end) &&
               (reported_at <= data_end + response_bound);
    endfunction

    virtual function action_e catch();
        if (!ocp_stall_check_expected_timeout(
                get_client(), get_severity(), get_id(), $realtime))
            return THROW;
        matched_reports++;
        armed = 1'b0;
        set_message($sformatf(
            "Expected native silence after CRC5-bad SETUP generation %0d.", generation));
        set_id("OCP_STALL_EXPECTED_SILENCE");
        set_severity(UVM_INFO);
        set_verbosity(UVM_NONE);
        set_action(UVM_DISPLAY);
        return THROW;
    endfunction
endclass

`endif
