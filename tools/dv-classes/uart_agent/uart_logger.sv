// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class uart_logger extends uvm_component;
  `uvm_component_utils(uart_logger)

  localparam int unsigned DEFAULT_MAX_LOG_LINE_LEN   = 4096;
  localparam int unsigned HARD_MAX_LOG_LINE_LEN      = 65536;
  localparam int unsigned DEFAULT_MAX_LOG_FILE_BYTES = 16 * 1024 * 1024;
  localparam int unsigned HARD_MAX_LOG_FILE_BYTES    = 64 * 1024 * 1024;
  localparam int unsigned MAX_LOG_BASENAME_PREFIX    = 200;

  int              logs_output_fd         = 0;
  longint unsigned log_file_bytes_written = 0;
  bit              log_file_truncated     = 1'b0;

  uart_agent_cfg cfg;
  uvm_tlm_analysis_fifo #(uart_item)  log_item_fifo;
  uvm_analysis_port #(string)         log_analysis_port;

  `uvm_component_new

  virtual function void build_phase(uvm_phase phase);
    log_item_fifo = new("log_item_fifo", this);
    log_analysis_port = new("log_analysis_port", this);
  endfunction

  protected function int unsigned get_eff_max_line_len();
    if (cfg.max_log_line_len == 0) return DEFAULT_MAX_LOG_LINE_LEN;
    if (cfg.max_log_line_len > HARD_MAX_LOG_LINE_LEN) return HARD_MAX_LOG_LINE_LEN;
    return cfg.max_log_line_len;
  endfunction

  protected function longint unsigned get_eff_max_file_bytes();
    if (cfg.max_log_file_bytes == 0) return 64'(DEFAULT_MAX_LOG_FILE_BYTES);
    if (cfg.max_log_file_bytes > HARD_MAX_LOG_FILE_BYTES) return 64'(HARD_MAX_LOG_FILE_BYTES);
    return 64'(cfg.max_log_file_bytes);
  endfunction

  static function string sanitize_filename(string raw);
    string     out      = "";
    bit        prev_dot = 1'b0;
    bit [63:0] fnv_hash = 64'hcbf2_9ce4_8422_2325;
    for (int i = 0; i < raw.len(); i++) begin
      byte unsigned c = raw.getc(i);
      fnv_hash = (fnv_hash ^ 64'(c)) * 64'h0000_0100_0000_01b3;
      if (32'(out.len()) < MAX_LOG_BASENAME_PREFIX) begin
        bit ok = (c >= "A" && c <= "Z") || (c >= "a" && c <= "z") ||
                 (c >= "0" && c <= "9") || (c == "_") || (c == "-") || (c == ".");
        if (!ok) begin
          out      = {out, "_"};
          prev_dot = 1'b0;
        end else if (c == ".") begin
          // Reject leading dots and collapse consecutive dots to prevent traversal sequences.
          if (out == "" || prev_dot) begin
            out      = {out, "_"};
            prev_dot = 1'b0;
          end else begin
            out      = {out, "."};
            prev_dot = 1'b1;
          end
        end else if (c == "-" && out == "") begin
          // Avoid option-like leading hyphen basenames.
          out      = {out, "_"};
          prev_dot = 1'b0;
        end else begin
          out      = {out, string'(c)};
          prev_dot = 1'b0;
        end
      end
    end
    if (raw.len() > 0) begin
      out = {out, $sformatf("_%016x", fnv_hash)};
    end
    return out;
  endfunction

  static function string sanitize_byte(byte unsigned c);
    if (c == 8'h5c) begin
      return "\\\\";
    end
    if ((c >= 8'h20 && c <= 8'h7e) || c == 8'h09) begin
      return string'(c);
    end
    return $sformatf("\\x%02x", c);
  endfunction

  static function string sanitize_log(string s);
    string out = "";
    for (int i = 0; i < s.len(); i++) begin
      out = {out, sanitize_byte(s.getc(i))};
    end
    return out;
  endfunction

  static function string format_bytes(const ref byte unsigned raw_q[$]);
    string out = "";
    foreach (raw_q[i]) begin
      out = {out, sanitize_byte(raw_q[i])};
    end
    return out;
  endfunction

  // Precondition when cfg.write_logs_to_file == 1: this reusable agent compiles strictly DPI-free,
  // and pure SystemVerilog $fopen(..., "w") cannot atomically pass O_NOFOLLOW/O_EXCL or mode 0600
  // (a pre-check via $fopen(..., "r") is racy and misses dangling symlinks). Fail closed unless the
  // build explicitly defines UART_LOGGER_TRUST_PRIVATE_CWD to attest that callers run inside a
  // private, caller-owned 0700 working directory.
  virtual task run_phase(uvm_phase phase);
    `DV_CHECK_FATAL(cfg != null, "uart_logger requires a non-null uart_agent_cfg")
    if (cfg.write_logs_to_file) begin
`ifdef UART_LOGGER_TRUST_PRIVATE_CWD
      string base = sanitize_filename(`gfn);
      string fname;
      `DV_CHECK_FATAL(base.len() > 0, "Refusing to open uart_logger file with empty basename")
      fname = {base, ".log"};
      logs_output_fd = $fopen(fname, "w");
      `DV_CHECK_FATAL((logs_output_fd != 0), $sformatf("Failed to open %s for writing", fname))
`else
      `uvm_fatal(`gfn, {"cfg.write_logs_to_file is enabled in a DPI-free build where $fopen ",
                        "cannot enforce O_NOFOLLOW/O_EXCL/0600; compile with ",
                        "+define+UART_LOGGER_TRUST_PRIVATE_CWD only inside a private 0700 CWD"})
`endif
    end
    capture_logs();
  endtask

  virtual function void final_phase(uvm_phase phase);
    if (logs_output_fd != 0) begin
      $fclose(logs_output_fd);
      logs_output_fd = 0;
    end
  endfunction

  // Captures raw bytes received from UART TX/RX port (preserving NUL / 8'h00 bytes before string
  // conversion) and constructs bounded sanitized log lines for printing and publication.
  virtual task capture_logs();
    uart_item     item;
    byte unsigned raw_q[$];
    bit           in_truncated_line          = 1'b0;
    bit           line_escalation_suppressed = 1'b0;
    byte unsigned lf = 8'ha;   // \n
    byte unsigned cr = 8'hd;   // \r

    if (cfg.in_reset) begin
      log_item_fifo.flush();
    end

    fork
      forever begin
        byte unsigned raw_byte;
        int unsigned  eff_max_len;
        log_item_fifo.get(item);
        if (cfg.in_reset) begin
          raw_q.delete();
          in_truncated_line          = 1'b0;
          line_escalation_suppressed = 1'b0;
          continue;
        end
        line_escalation_suppressed |= item.escalation_suppressed |
                                      cfg.suppress_log_severity_escalation;
        eff_max_len = get_eff_max_line_len();
        raw_byte = 8'(item.data);
        `uvm_info(`gfn, $sformatf("received char: %0s", sanitize_byte(raw_byte)), UVM_DEBUG)
        // Accumulate raw bytes until lf/cr or eff_max_len (counting 8'h00 bytes accurately).
        if (raw_byte inside {lf, cr}) begin
          if (raw_q.size() > 0) begin
            string line = format_bytes(raw_q);
            emit_sanitized_log(line, !in_truncated_line, !line_escalation_suppressed);
            log_analysis_port.write(line);
            raw_q.delete();
          end
          in_truncated_line          = 1'b0;
          line_escalation_suppressed = 1'b0;
        end else begin
          raw_q.push_back(raw_byte);
          if (raw_q.size() >= eff_max_len) begin
            string line = format_bytes(raw_q);
            emit_sanitized_log({line, " [truncated]"}, !in_truncated_line,
                               !line_escalation_suppressed);
            log_analysis_port.write(line);
            raw_q.delete();
            in_truncated_line = 1'b1;
          end
        end
      end
      forever begin
        // reset thread - discard queued TLM items, buffered raw bytes, truncation, and taint state.
        @(cfg.in_reset);
        if (cfg.in_reset) begin
          log_item_fifo.flush();
          raw_q.delete();
          in_truncated_line          = 1'b0;
          line_escalation_suppressed = 1'b0;
        end
      end
    join
  endtask

  static function bit starts_with(string s, string pfx);
    return (s.len() >= pfx.len()) && (s.substr(0, pfx.len() - 1) == pfx);
  endfunction

  protected function void write_line_to_file(string safe_log);
    if (logs_output_fd != 0 && !log_file_truncated) begin
      string           formatted  = $sformatf("[%15t]: %0s\n", $time, safe_log);
      longint unsigned line_bytes = 64'(formatted.len());
      longint unsigned max_bytes  = get_eff_max_file_bytes();
      if (log_file_bytes_written + line_bytes > max_bytes) begin
        $fwrite(logs_output_fd, "[%15t]: [log file truncated at %0d byte limit]\n", $time, max_bytes);
        $fclose(logs_output_fd);
        logs_output_fd     = 0;
        log_file_truncated = 1'b1;
      end else begin
        $fwrite(logs_output_fd, "%0s", formatted);
        log_file_bytes_written += line_bytes;
      end
    end
  endfunction

  // Emit an already-sanitized log line (avoiding double-escaping backslashes from capture_logs()).
  // Writes (within the cumulative byte cap) to logs_output_fd before UVM severity dispatch and
  // flushes prior to uvm_fatal. WARNING/ERROR/FATAL promotion requires opt-in
  // cfg.en_log_severity_escalation, is disabled on RX and while cfg.suppress_log_severity_escalation
  // is asserted (e.g., line loopback CTRL.LLPBK=1), and is suppressed on truncation continuations.
  protected virtual function void emit_sanitized_log(string safe_log,
                                                     bit    allow_prefix     = 1'b1,
                                                     bit    allow_escalation = 1'b1);
    string info         = "INFO: ";
    string warn         = "WARNING: ";
    string error        = "ERROR: ";
    string fatal        = "FATAL: ";
    bit    can_escalate = allow_prefix && allow_escalation && cfg.en_log_severity_escalation &&
                          !cfg.use_rx_for_logger && !cfg.suppress_log_severity_escalation;

    if (safe_log == "") return;
    write_line_to_file(safe_log);
    if (allow_prefix && starts_with(safe_log, info)) begin
      `uvm_info(`gfn, (safe_log.len() > info.len()) ?
                safe_log.substr(info.len(), safe_log.len() - 1) : "", UVM_LOW)
    end else if (can_escalate && starts_with(safe_log, warn)) begin
      // verilog_lint: waive forbidden-macro
      `uvm_warning(`gfn, (safe_log.len() > warn.len()) ?
                   safe_log.substr(warn.len(), safe_log.len() - 1) : "")
    end else if (can_escalate && starts_with(safe_log, error)) begin
      `uvm_error(`gfn, (safe_log.len() > error.len()) ?
                 safe_log.substr(error.len(), safe_log.len() - 1) : "")
    end else if (can_escalate && starts_with(safe_log, fatal)) begin
      if (logs_output_fd != 0) $fflush(logs_output_fd);
      `uvm_fatal(`gfn, (safe_log.len() > fatal.len()) ?
                 safe_log.substr(fatal.len(), safe_log.len() - 1) : "")
    end else begin
      `uvm_info(`gfn, safe_log, UVM_LOW)
    end
  endfunction

  // Sanitize, bound to effective max_log_line_len, and print a caller-supplied log line.
  // WARNING/ERROR/FATAL promotion requires opt-in cfg.en_log_severity_escalation and is disabled on
  // RX or when cfg.suppress_log_severity_escalation is asserted.
  virtual function void print_log(string log);
    int unsigned eff_max_len;
    if (log == "") return;
    `DV_CHECK_FATAL(cfg != null, "uart_logger requires a non-null uart_agent_cfg")
    eff_max_len = get_eff_max_line_len();
    if (32'(log.len()) > eff_max_len) begin
      emit_sanitized_log({sanitize_log(log.substr(0, int'(eff_max_len) - 1)), " [truncated]"}, 1'b1);
    end else begin
      emit_sanitized_log(sanitize_log(log), 1'b1);
    end
  endfunction

endclass
