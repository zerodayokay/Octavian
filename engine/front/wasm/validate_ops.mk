// Validation helpers for WebAssembly Core 2.0 scalar memory, numeric, and `0xFC` prefixed instructions.

// Reads a `memarg` immediate and checks natural alignment and memory existence.
ReadMemArgAndCheck(
    r: mut BinaryReader,
    m: &WasmModule,
    opts: ValidateOptions,
    max_align_log2: u32,
): WasmError!void {
    align_off := r.Offset()
    align_raw := try r.ReadU32()
    var align := align_raw
    var mem_idx: u32 = 0
    if opts.multi_memory && (align_raw & 0x40) != 0 {
        align = align_raw & ~u32(0x40)
        mem_idx = try r.ReadU32()
    }
    _ = try r.ReadU32()
    if align > max_align_log2 {
        fail WasmValidateError(offset: align_off, message: "alignment must not be larger than natural")
    }
    if mem_idx >= m.TotalMemories() {
        fail WasmValidateError(offset: align_off, message: "unknown memory")
    }
}

// Reads a memory index immediate (`0x00` byte in Core 2.0, or LEB128 u32 when `multi_memory` is enabled).
ReadMemIdxImmediate(r: mut BinaryReader, m: &WasmModule, opts: ValidateOptions): WasmError!u32 {
    off := r.Offset()
    var mem_idx: u32 = 0
    if opts.multi_memory {
        mem_idx = try r.ReadU32()
    } else {
        b := try r.ReadByte()
        if b != 0x00 {
            fail WasmDecodeError(offset: off, message: "zero byte expected")
        }
    }
    if mem_idx >= m.TotalMemories() {
        fail WasmValidateError(offset: off, message: "unknown memory")
    }
    return mem_idx
}

// Validates all `0xFC` prefixed instructions (saturating trunc 0..7, bulk memory 8..11, table ops 12..17).
ValidateFcOp(
    r: mut BinaryReader,
    vs: mut ValStack,
    m: &WasmModule,
    opts: ValidateOptions,
    op_off: u32,
): WasmError!void {
    sub := try r.ReadU32()
    if sub <= FcI64TruncSatF64U {
        in_t := match sub {
            0 { ValType.F32 }
            1 { ValType.F32 }
            2 { ValType.F64 }
            3 { ValType.F64 }
            4 { ValType.F32 }
            5 { ValType.F32 }
            _ { ValType.F64 }
        }
        out_t := if sub <= FcI32TruncSatF64U { ValType.I32 } else { ValType.I64 }
        try vs.PopValExpect(in_t, op_off)
        try vs.PushValType(out_t, op_off)
        return
    }
    if sub == FcMemoryInit {
        data_idx := try r.ReadU32()
        _ = try ReadMemIdxImmediate(r, m, opts)
        dc := m.data_count else {
            fail WasmValidateError(offset: op_off, message: "data count section required")
        }
        if data_idx >= dc {
            fail WasmValidateError(offset: op_off, message: "unknown data segment")
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    if sub == FcDataDrop {
        data_idx := try r.ReadU32()
        dc := m.data_count else {
            fail WasmValidateError(offset: op_off, message: "data count section required")
        }
        if data_idx >= dc {
            fail WasmValidateError(offset: op_off, message: "unknown data segment")
        }
        return
    }
    if sub == FcMemoryCopy {
        _ = try ReadMemIdxImmediate(r, m, opts)
        _ = try ReadMemIdxImmediate(r, m, opts)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    if sub == FcMemoryFill {
        _ = try ReadMemIdxImmediate(r, m, opts)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    if sub == FcTableInit {
        // Spec 5.4.5: elemidx first, tableidx second.
        elem_idx := try r.ReadU32()
        table_idx := try r.ReadU32()
        if Cast[u64](elem_idx) >= Cast[u64](m.elements.Len()) {
            fail WasmValidateError(offset: op_off, message: "unknown elem segment")
        }
        tt := m.TableTypeOf(table_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        if m.elements[int(elem_idx)].elem_type != tt.elem_type {
            fail WasmValidateError(offset: op_off, message: "type mismatch: table.init element type mismatch")
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    if sub == FcElemDrop {
        elem_idx := try r.ReadU32()
        if Cast[u64](elem_idx) >= Cast[u64](m.elements.Len()) {
            fail WasmValidateError(offset: op_off, message: "unknown elem segment")
        }
        return
    }
    if sub == FcTableCopy {
        dst_idx := try r.ReadU32()
        src_idx := try r.ReadU32()
        dst_tt := m.TableTypeOf(dst_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        src_tt := m.TableTypeOf(src_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        if dst_tt.elem_type != src_tt.elem_type {
            fail WasmValidateError(offset: op_off, message: "type mismatch: table.copy element type mismatch")
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    if sub == FcTableGrow {
        table_idx := try r.ReadU32()
        tt := m.TableTypeOf(table_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(tt.elem_type.ToValType(), op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if sub == FcTableSize {
        table_idx := try r.ReadU32()
        _ = m.TableTypeOf(table_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if sub == FcTableFill {
        table_idx := try r.ReadU32()
        tt := m.TableTypeOf(table_idx) else {
            fail WasmValidateError(offset: op_off, message: "unknown table")
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(tt.elem_type.ToValType(), op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        return
    }
    fail WasmDecodeError(offset: op_off, message: "illegal 0xFC opcode")
}

// Validates scalar memory load/store instructions (`0x28..0x3E`).
ValidateScalarMemOp(
    op: u8,
    r: mut BinaryReader,
    vs: mut ValStack,
    m: &WasmModule,
    opts: ValidateOptions,
    op_off: u32,
): WasmError!void {
    max_align := match op {
        OpI32Load8S | OpI32Load8U | OpI64Load8S | OpI64Load8U | OpI32Store8 | OpI64Store8 { u32(0) }
        OpI32Load16S | OpI32Load16U | OpI64Load16S | OpI64Load16U | OpI32Store16 | OpI64Store16 { u32(1) }
        OpI32Load | OpF32Load | OpI64Load32S | OpI64Load32U | OpI32Store | OpF32Store | OpI64Store32 { u32(2) }
        _ { u32(3) }
    }
    try ReadMemArgAndCheck(r, m, opts, max_align)
    if op <= OpI64Load32U {
        res_t := match op {
            OpI32Load | OpI32Load8S | OpI32Load8U | OpI32Load16S | OpI32Load16U { ValType.I32 }
            OpF32Load { ValType.F32 }
            OpF64Load { ValType.F64 }
            _ { ValType.I64 }
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PushValType(res_t, op_off)
        return
    }
    val_t := match op {
        OpI32Store | OpI32Store8 | OpI32Store16 { ValType.I32 }
        OpF32Store { ValType.F32 }
        OpF64Store { ValType.F64 }
        _ { ValType.I64 }
    }
    try vs.PopValExpect(val_t, op_off)
    try vs.PopValExpect(ValType.I32, op_off)
}

// Validates scalar numeric, comparison, conversion, and sign-extension ops (`0x45..0xC4`).
ValidateNumericOp(op: u8, vs: mut ValStack, op_off: u32): WasmError!void {
    if op == OpI32Eqz || (op >= OpI32Clz && op <= OpI32Popcnt) || op == OpI32Extend8S || op == OpI32Extend16S {
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if (op >= OpI32Eq && op <= OpI32GeU) || (op >= OpI32Add && op <= OpI32Rotr) {
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if op == OpI64Eqz {
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if op >= OpI64Eq && op <= OpI64GeU {
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if op >= OpF32Eq && op <= OpF32Ge {
        try vs.PopValExpect(ValType.F32, op_off)
        try vs.PopValExpect(ValType.F32, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if op >= OpF64Eq && op <= OpF64Ge {
        try vs.PopValExpect(ValType.F64, op_off)
        try vs.PopValExpect(ValType.F64, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }
    if (op >= OpI64Clz && op <= OpI64Popcnt) || (op >= OpI64Extend8S && op <= OpI64Extend32S) {
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PushValType(ValType.I64, op_off)
        return
    }
    if op >= OpI64Add && op <= OpI64Rotr {
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PopValExpect(ValType.I64, op_off)
        try vs.PushValType(ValType.I64, op_off)
        return
    }
    if op >= OpF32Abs && op <= OpF32Sqrt {
        try vs.PopValExpect(ValType.F32, op_off)
        try vs.PushValType(ValType.F32, op_off)
        return
    }
    if op >= OpF32Add && op <= OpF32Copysign {
        try vs.PopValExpect(ValType.F32, op_off)
        try vs.PopValExpect(ValType.F32, op_off)
        try vs.PushValType(ValType.F32, op_off)
        return
    }
    if op >= OpF64Abs && op <= OpF64Sqrt {
        try vs.PopValExpect(ValType.F64, op_off)
        try vs.PushValType(ValType.F64, op_off)
        return
    }
    if op >= OpF64Add && op <= OpF64Copysign {
        try vs.PopValExpect(ValType.F64, op_off)
        try vs.PopValExpect(ValType.F64, op_off)
        try vs.PushValType(ValType.F64, op_off)
        return
    }
    // Conversions and reinterpretations (`0xA7..0xBF`).
    in_t := match op {
        OpI32WrapI64 | OpF32ConvertI64S | OpF32ConvertI64U | OpF64ConvertI64S | OpF64ConvertI64U | OpF64ReinterpretI64 {
            ValType.I64
        }
        OpI32TruncF32S | OpI32TruncF32U | OpI64TruncF32S | OpI64TruncF32U | OpF64PromoteF32 | OpI32ReinterpretF32 {
            ValType.F32
        }
        OpI32TruncF64S | OpI32TruncF64U | OpI64TruncF64S | OpI64TruncF64U | OpF32DemoteF64 | OpI64ReinterpretF64 {
            ValType.F64
        }
        _ { ValType.I32 }
    }
    out_t := match op {
        OpI32WrapI64 | OpI32TruncF32S | OpI32TruncF32U | OpI32TruncF64S | OpI32TruncF64U | OpI32ReinterpretF32 {
            ValType.I32
        }
        OpI64ExtendI32S | OpI64ExtendI32U | OpI64TruncF32S | OpI64TruncF32U | OpI64TruncF64S | OpI64TruncF64U | OpI64ReinterpretF64 {
            ValType.I64
        }
        OpF32ConvertI32S | OpF32ConvertI32U | OpF32ConvertI64S | OpF32ConvertI64U | OpF32DemoteF64 | OpF32ReinterpretI32 {
            ValType.F32
        }
        _ { ValType.F64 }
    }
    try vs.PopValExpect(in_t, op_off)
    try vs.PushValType(out_t, op_off)
}
