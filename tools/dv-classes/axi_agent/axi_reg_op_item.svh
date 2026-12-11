// Copyright 2026 Google LLC (chipsalliance project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A simple uvm_sequence_item that holds a uvm_reg_bus_op and can be passed to the sequencer in
// axi_mgr_register_layer_vseq.

class axi_reg_op_item extends uvm_sequence_item;
  `uvm_object_utils(axi_reg_op_item)

  // The wrapped uvm_reg_bus_op
  uvm_reg_bus_op m_rw;

  // Set when a sequence/extension explicitly overrides byte_en (allowing bus-lane widening beyond
  // the register's architectural byte width when requested at aligned offsets).
  bit m_override_byte_en = 1'b0;

  // Architectural byte width of the accessed register (0 means derive from m_rw.n_bits).
  int unsigned m_reg_n_bytes = 0;

  // Explicit lane-alignment contract for unaligned addresses: 0 (default, standard UVM RAL) means
  // m_rw.data and m_rw.byte_en are right-aligned and shifted left by byte_offset; 1 means pre-shifted.
  bit m_pre_shifted = 1'b0;

  extern function new(string name = "");
  extern function void do_print(uvm_printer printer);
  extern function void do_copy(uvm_object rhs);
  extern function bit do_compare(uvm_object rhs, uvm_comparer comparer);
endclass

function axi_reg_op_item::new(string name="");
  super.new(name);
endfunction

function void axi_reg_op_item::do_print(uvm_printer printer);
  super.do_print(printer);
  printer.print_string("m_rw.kind", m_rw.kind.name());
  printer.print_field("m_rw.addr", m_rw.addr, `UVM_REG_ADDR_WIDTH, UVM_HEX);
  printer.print_field("m_rw.data", m_rw.data, `UVM_REG_DATA_WIDTH, UVM_HEX);
  printer.print_field_int("m_rw.n_bits", m_rw.n_bits, 32, UVM_DEC);
  printer.print_field("m_rw.byte_en", m_rw.byte_en, `UVM_REG_BYTENABLE_WIDTH, UVM_HEX);
  printer.print_field_int("m_override_byte_en", m_override_byte_en, 1, UVM_BIN);
  printer.print_field_int("m_reg_n_bytes", m_reg_n_bytes, 32, UVM_DEC);
  printer.print_field_int("m_pre_shifted", m_pre_shifted, 1, UVM_BIN);
  printer.print_string("m_rw.status", m_rw.status.name());
endfunction

function void axi_reg_op_item::do_copy(uvm_object rhs);
  axi_reg_op_item rhs_;

  if (rhs == null) `uvm_fatal("do_copy", "Cannot copy from RHS: it is null.")
  if (!$cast(rhs_, rhs)) `uvm_fatal("do_copy", "Cannot cast RHS: wrong type?")

  super.do_copy(rhs);
  m_rw               = rhs_.m_rw;
  m_override_byte_en = rhs_.m_override_byte_en;
  m_reg_n_bytes      = rhs_.m_reg_n_bytes;
  m_pre_shifted      = rhs_.m_pre_shifted;
endfunction

function bit axi_reg_op_item::do_compare(uvm_object rhs, uvm_comparer comparer);
  axi_reg_op_item rhs_;

  // These items are only equivalent if rhs is actually an axi_reg_op_item.
  if (rhs == null || !$cast(rhs_, rhs)) begin
    comparer.print_msg("RHS is null or is not an axi_reg_op_item.");
    return 0;
  end

  return (super.do_compare(rhs, comparer) &
          comparer.compare_field_int("m_rw.kind", m_rw.kind, rhs_.m_rw.kind,
                                     $bits(m_rw.kind), UVM_HEX) &
          comparer.compare_field("m_rw.addr", m_rw.addr, rhs_.m_rw.addr,
                                 `UVM_REG_ADDR_WIDTH, UVM_HEX) &
          comparer.compare_field("m_rw.data", m_rw.data, rhs_.m_rw.data,
                                 `UVM_REG_DATA_WIDTH, UVM_HEX) &
          comparer.compare_field_int("m_rw.n_bits", m_rw.n_bits, rhs_.m_rw.n_bits, 32, UVM_DEC) &
          comparer.compare_field("m_rw.byte_en", m_rw.byte_en, rhs_.m_rw.byte_en,
                                 `UVM_REG_BYTENABLE_WIDTH, UVM_HEX) &
          comparer.compare_field_int("m_override_byte_en", m_override_byte_en,
                                     rhs_.m_override_byte_en, 1, UVM_BIN) &
          comparer.compare_field_int("m_reg_n_bytes", m_reg_n_bytes,
                                     rhs_.m_reg_n_bytes, 32, UVM_DEC) &
          comparer.compare_field_int("m_pre_shifted", m_pre_shifted,
                                     rhs_.m_pre_shifted, 1, UVM_BIN) &
          comparer.compare_field_int("m_rw.status", m_rw.status, rhs_.m_rw.status,
                                     $bits(m_rw.status), UVM_HEX));
endfunction
