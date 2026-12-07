// WebAssembly Core 2.0 SIMD128 (`0xFD`) single-pass instruction validator (Section 3.3.6 / 5.4.7).
// Covers all 236 standard Core 2.0 SIMD128 opcodes (0..255) and rejects all 20 reserved slots and >= 256.

// Validates a lane index byte immediate against `lane_count` (2, 4, 8, or 16).
ReadSimdLane(r: mut BinaryReader, lane_count: u8): WasmError!u8 {
    off := r.Offset()
    lane := try r.ReadByte()
    if lane >= lane_count {
        fail WasmValidateError(offset: off, message: "invalid lane index")
    }
    return lane
}

// Validates `0xFD` SIMD128 vector instructions (all 236 Core 2.0 opcodes in 0..255).
ValidateSimdOp(
    r: mut BinaryReader,
    vs: mut ValStack,
    m: &WasmModule,
    opts: ValidateOptions,
    op_off: u32,
): WasmError!void {
    if !opts.simd128 {
        fail WasmValidateError(offset: op_off, message: "SIMD instructions not enabled")
    }
    sub := try r.ReadU32()
    // 1. Vector memory loads (0..10, 92..93) and v128.store (11).
    if sub <= 11 || sub == SimdV128Load32Zero || sub == SimdV128Load64Zero {
        max_align := match sub {
            0 { u32(4) }
            11 { u32(4) }
            7 { u32(0) }
            8 { u32(1) }
            9 { u32(2) }
            92 { u32(2) }
            _ { u32(3) }
        }
        try ReadMemArgAndCheck(r, m, opts, max_align)
        if sub == SimdV128Store {
            try vs.PopValExpect(ValType.V128, op_off)
            try vs.PopValExpect(ValType.I32, op_off)
            return
        }
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // 2. v128.const (12), i8x16.shuffle (13), i8x16.swizzle (14).
    if sub == SimdV128Const {
        _ = try r.ReadV128()
        try vs.PushValType(ValType.V128, op_off)
        return
    }
    if sub == SimdI8x16Shuffle {
        lanes_off := r.Offset()
        lanes := try r.ReadV128()
        for i in 0..16 {
            if lanes[i] >= 32 {
                fail WasmValidateError(offset: lanes_off +% Trunc[u32](i), message: "invalid lane index")
            }
        }
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }
    if sub == SimdI8x16Swizzle {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // 3. Splats (15..20).
    if sub >= SimdI8x16Splat && sub <= SimdF64x2Splat {
        scalar := match sub {
            15 { ValType.I32 }
            16 { ValType.I32 }
            17 { ValType.I32 }
            18 { ValType.I64 }
            19 { ValType.F32 }
            _ { ValType.F64 }
        }
        try vs.PopValExpect(scalar, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // 4. Extract lane & replace lane (21..34).
    if sub >= SimdI8x16ExtractLaneS && sub <= SimdF64x2ReplaceLane {
        lane_cnt := match sub {
            21..24 { u8(16) }
            24..27 { u8(8) }
            27..29 { u8(4) }
            29..31 { u8(2) }
            31..33 { u8(4) }
            _ { u8(2) }
        }
        _ = try ReadSimdLane(r, lane_cnt)
        is_replace := sub == SimdI8x16ReplaceLane || sub == SimdI16x8ReplaceLane || sub == SimdI32x4ReplaceLane ||
            sub == SimdI64x2ReplaceLane || sub == SimdF32x4ReplaceLane || sub == SimdF64x2ReplaceLane
        scalar := match sub {
            29..31 { ValType.I64 }
            31..33 { ValType.F32 }
            33..35 { ValType.F64 }
            _ { ValType.I32 }
        }
        if is_replace {
            try vs.PopValExpect(scalar, op_off)
            try vs.PopValExpect(ValType.V128, op_off)
            try vs.PushValType(ValType.V128, op_off)
        } else {
            try vs.PopValExpect(ValType.V128, op_off)
            try vs.PushValType(scalar, op_off)
        }
        return
    }

    // 5. Comparisons (35..76): all `[v128, v128] -> [v128]`.
    if sub >= SimdI8x16Eq && sub <= SimdF64x2Ge {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // 6. Bitwise ops (77..83).
    if sub == SimdV128Not {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }
    if sub >= SimdV128And && sub <= SimdV128Xor {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }
    if sub == SimdV128Bitselect {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }
    if sub == SimdV128AnyTrue {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }

    // 7. Memory lane loads (84..87) and lane stores (88..91).
    if sub >= SimdV128Load8Lane && sub <= SimdV128Store64Lane {
        max_align := match sub {
            84 { u32(0) }
            88 { u32(0) }
            85 { u32(1) }
            89 { u32(1) }
            86 { u32(2) }
            90 { u32(2) }
            _ { u32(3) }
        }
        lane_cnt := match sub {
            84 { u8(16) }
            88 { u8(16) }
            85 { u8(8) }
            89 { u8(8) }
            86 { u8(4) }
            90 { u8(4) }
            _ { u8(2) }
        }
        try ReadMemArgAndCheck(r, m, opts, max_align)
        _ = try ReadSimdLane(r, lane_cnt)
        if sub <= SimdV128Load64Lane {
            try vs.PopValExpect(ValType.V128, op_off)
            try vs.PopValExpect(ValType.I32, op_off)
            try vs.PushValType(ValType.V128, op_off)
        } else {
            try vs.PopValExpect(ValType.V128, op_off)
            try vs.PopValExpect(ValType.I32, op_off)
        }
        return
    }

    // 8. Remaining Core 2.0 SIMD128 ops (94..255). Reject reserved holes and >= 256.
    if sub > 255 {
        fail WasmDecodeError(offset: op_off, message: "illegal SIMD opcode")
    }
    if IsReservedSimdSubop(sub) {
        fail WasmDecodeError(offset: op_off, message: "illegal SIMD opcode")
    }

    // `[v128] -> [i32]` predicates & bitmasks.
    if sub == SimdI8x16AllTrue || sub == SimdI8x16Bitmask ||
        sub == SimdI16x8AllTrue || sub == SimdI16x8Bitmask ||
        sub == SimdI32x4AllTrue || sub == SimdI32x4Bitmask ||
        sub == SimdI64x2AllTrue || sub == SimdI64x2Bitmask {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.I32, op_off)
        return
    }

    // `[v128, i32] -> [v128]` vector shifts.
    if (sub >= SimdI8x16Shl && sub <= SimdI8x16ShrU) ||
        (sub >= SimdI16x8Shl && sub <= SimdI16x8ShrU) ||
        (sub >= SimdI32x4Shl && sub <= SimdI32x4ShrU) ||
        (sub >= SimdI64x2Shl && sub <= SimdI64x2ShrU) {
        try vs.PopValExpect(ValType.I32, op_off)
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // `[v128] -> [v128]` unary vector ops.
    if IsSimdUnaryV128(sub) {
        try vs.PopValExpect(ValType.V128, op_off)
        try vs.PushValType(ValType.V128, op_off)
        return
    }

    // All remaining valid Core 2.0 SIMD128 ops in 94..255 are `[v128, v128] -> [v128]` binary ops.
    try vs.PopValExpect(ValType.V128, op_off)
    try vs.PopValExpect(ValType.V128, op_off)
    try vs.PushValType(ValType.V128, op_off)
}

// Returns true iff `sub` in 94..255 is one of the 20 reserved/unused Core 2.0 SIMD128 opcodes.
IsReservedSimdSubop(sub: u32): bool {
    return sub == 154 || sub == 162 || sub == 165 || sub == 166 ||
        sub == 175 || sub == 176 || sub == 178 || sub == 179 || sub == 180 ||
        sub == 187 || sub == 194 || sub == 197 || sub == 198 ||
        sub == 207 || sub == 208 || sub == 210 || sub == 211 || sub == 212 ||
        sub == 226 || sub == 238
}

// Returns true iff `sub` in 94..255 is a `[v128] -> [v128]` unary vector operation.
IsSimdUnaryV128(sub: u32): bool {
    if sub == SimdF32x4DemoteF64x2Zero || sub == SimdF64x2PromoteLowF32x4 {
        return true
    }
    if sub == SimdI8x16Abs || sub == SimdI8x16Neg || sub == SimdI8x16Popcnt {
        return true
    }
    if sub >= SimdF32x4Ceil && sub <= SimdF32x4Nearest {
        return true
    }
    if sub == SimdF64x2Ceil || sub == SimdF64x2Floor || sub == SimdF64x2Trunc || sub == SimdF64x2Nearest {
        return true
    }
    if sub >= SimdI16x8ExtaddPairwiseI8x16S && sub <= SimdI32x4ExtaddPairwiseI16x8U {
        return true
    }
    if sub == SimdI16x8Abs || sub == SimdI16x8Neg {
        return true
    }
    if sub >= SimdI16x8ExtendLowI8x16S && sub <= SimdI16x8ExtendHighI8x16U {
        return true
    }
    if sub == SimdI32x4Abs || sub == SimdI32x4Neg {
        return true
    }
    if sub >= SimdI32x4ExtendLowI16x8S && sub <= SimdI32x4ExtendHighI16x8U {
        return true
    }
    if sub == SimdI64x2Abs || sub == SimdI64x2Neg {
        return true
    }
    if sub >= SimdI64x2ExtendLowI32x4S && sub <= SimdI64x2ExtendHighI32x4U {
        return true
    }
    if sub == SimdF32x4Abs || sub == SimdF32x4Neg || sub == SimdF32x4Sqrt {
        return true
    }
    if sub == SimdF64x2Abs || sub == SimdF64x2Neg || sub == SimdF64x2Sqrt {
        return true
    }
    return sub >= SimdI32x4TruncSatF32x4S && sub <= SimdF64x2ConvertLowI32x4U
}
