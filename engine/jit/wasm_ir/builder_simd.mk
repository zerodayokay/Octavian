// Wasm -> SSA lowering for all 236 WebAssembly Core 2.0 SIMD128 (`0xFD`) instructions.
// Preserves exact `0xFD` sub-opcode in `imm`/`imm2`, exact memory access width for bounds checks,
// and interns 16-byte `v128.const` / `i8x16.shuffle` payloads in `Func.consts128`.

import oct_front.wasm

// Returns true iff `sub` in `94..255` is one of the 20 reserved/illegal Core 2.0 SIMD128 opcodes.
IsReservedSimdOp(sub: u32): bool {
    return sub == 154 || sub == 162 || sub == 165 || sub == 166 ||
        sub == 175 || sub == 176 || sub == 178 || sub == 179 || sub == 180 ||
        sub == 187 || sub == 194 || sub == 197 || sub == 198 ||
        sub == 207 || sub == 208 || sub == 210 || sub == 211 || sub == 212 ||
        sub == 226 || sub == 238
}

// Returns true iff `sub` in `94..255` is a `[v128] -> [v128]` unary vector operation.
IsSimdUnarySub(sub: u32): bool {
    if sub == wasm.SimdF32x4DemoteF64x2Zero || sub == wasm.SimdF64x2PromoteLowF32x4 {
        return true
    }
    if sub == wasm.SimdI8x16Abs || sub == wasm.SimdI8x16Neg || sub == wasm.SimdI8x16Popcnt {
        return true
    }
    if sub >= wasm.SimdF32x4Ceil && sub <= wasm.SimdF32x4Nearest {
        return true
    }
    if sub == wasm.SimdF64x2Ceil || sub == wasm.SimdF64x2Floor || sub == wasm.SimdF64x2Trunc || sub == wasm.SimdF64x2Nearest {
        return true
    }
    if sub >= wasm.SimdI16x8ExtaddPairwiseI8x16S && sub <= wasm.SimdI32x4ExtaddPairwiseI16x8U {
        return true
    }
    if sub == wasm.SimdI16x8Abs || sub == wasm.SimdI16x8Neg {
        return true
    }
    if sub >= wasm.SimdI16x8ExtendLowI8x16S && sub <= wasm.SimdI16x8ExtendHighI8x16U {
        return true
    }
    if sub == wasm.SimdI32x4Abs || sub == wasm.SimdI32x4Neg {
        return true
    }
    if sub >= wasm.SimdI32x4ExtendLowI16x8S && sub <= wasm.SimdI32x4ExtendHighI16x8U {
        return true
    }
    if sub == wasm.SimdI64x2Abs || sub == wasm.SimdI64x2Neg {
        return true
    }
    if sub >= wasm.SimdI64x2ExtendLowI32x4S && sub <= wasm.SimdI64x2ExtendHighI32x4U {
        return true
    }
    if sub == wasm.SimdF32x4Abs || sub == wasm.SimdF32x4Neg || sub == wasm.SimdF32x4Sqrt {
        return true
    }
    if sub == wasm.SimdF64x2Abs || sub == wasm.SimdF64x2Neg || sub == wasm.SimdF64x2Sqrt {
        return true
    }
    return sub >= wasm.SimdI32x4TruncSatF32x4S && sub <= wasm.SimdF64x2ConvertLowI32x4U
}

// Lowers one `0xFD` SIMD128 instruction into grouped `IrOp.Simd*` SSA nodes.
Builder.LowerSimdOp(mut self, m: &wasm.WasmModule, r: mut wasm.BinaryReader): WasmIrError!void {
    sub := r.ReadU32() else e { fail DecodeErr(e) }
    if sub > 255 || IsReservedSimdOp(sub) {
        fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "illegal 0xFD SIMD128 sub-opcode")
    }

    // 1. Vector memory loads (`0..10`, `92..93`) and `v128.store` (`11`).
    if sub <= 11 || sub == wasm.SimdV128Load32Zero || sub == wasm.SimdV128Load64Zero {
        ma := try ReadMemArg(r, m)
        imm2 := PackMemImm2(ma.mem_idx, ma.align, 0, sub)
        guard_flag: u16 = if self.opts.guarded_memory && ma.mem_idx == 0 { InstFlagGuardedMem } else { 0 }
        width := SimdMemAccessBytes(sub)

        if sub == wasm.SimdV128Store {
            vec := try self.PopVal()
            idx := try self.PopVal()
            mem_base := try self.EmitMemAccessPrep(ma.mem_idx, idx, ma.mem_offset, width)
            args: [3]ValId = [mem_base, idx, vec]
            _ = try self.f.AppendInstFlags(
                self.cur_blk,
                IrOp.SimdStore,
                IrType.Void,
                DefaultFlags(IrOp.SimdStore) | guard_flag,
                args[..],
                u64(ma.mem_offset),
                imm2,
            )
            return
        }

        idx := try self.PopVal()
        mem_base := try self.EmitMemAccessPrep(ma.mem_idx, idx, ma.mem_offset, width)
        ir_op := if sub >= wasm.SimdV128Load8Splat && sub <= wasm.SimdV128Load64Splat {
            IrOp.SimdLoadSplat
        } else {
            IrOp.SimdLoad
        }
        args: [2]ValId = [mem_base, idx]
        id := try self.f.AppendInstFlags(
            self.cur_blk,
            ir_op,
            IrType.V128,
            DefaultFlags(ir_op) | guard_flag,
            args[..],
            u64(ma.mem_offset),
            imm2,
        )
        try self.PushInstResult(id)
        return
    }

    // 2. `v128.const` (12), `i8x16.shuffle` (13), `i8x16.swizzle` (14).
    if sub == wasm.SimdV128Const {
        bs := r.ReadV128() else e { fail DecodeErr(e) }
        cid := try self.f.AddConst128(Const128.FromBytes(bs))
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstV128, IrType.V128, NoVals, u64(cid), 0)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.SimdI8x16Shuffle {
        lanes := r.ReadV128() else e { fail DecodeErr(e) }
        for i in 0..16 {
            if lanes[i] >= 32 {
                fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "invalid i8x16.shuffle lane index")
            }
        }
        cid := try self.f.AddConst128(Const128.FromBytes(lanes))
        v1 := try self.PopVal()
        v0 := try self.PopVal()
        args: [2]ValId = [v0, v1]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdShuffle, IrType.V128, args[..], u64(cid), sub)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.SimdI8x16Swizzle {
        v1 := try self.PopVal()
        v0 := try self.PopVal()
        args: [2]ValId = [v0, v1]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdBinary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 3. Splats (`15..20`).
    if sub >= wasm.SimdI8x16Splat && sub <= wasm.SimdF64x2Splat {
        x := try self.PopVal()
        args: [1]ValId = [x]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdSplat, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 4. Extract lane & replace lane (`21..34`).
    if sub >= wasm.SimdI8x16ExtractLaneS && sub <= wasm.SimdF64x2ReplaceLane {
        lane := r.ReadByte() else e { fail DecodeErr(e) }
        max_lanes := match sub {
            21..24 { u8(16) }
            24..27 { u8(8) }
            27..29 { u8(4) }
            29..31 { u8(2) }
            31..33 { u8(4) }
            _ { u8(2) }
        }
        if lane >= max_lanes {
            fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "invalid SIMD lane index")
        }
        is_replace := sub == wasm.SimdI8x16ReplaceLane || sub == wasm.SimdI16x8ReplaceLane ||
            sub == wasm.SimdI32x4ReplaceLane || sub == wasm.SimdI64x2ReplaceLane ||
            sub == wasm.SimdF32x4ReplaceLane || sub == wasm.SimdF64x2ReplaceLane
        if is_replace {
            scalar := try self.PopVal()
            vec := try self.PopVal()
            args: [2]ValId = [vec, scalar]
            id := try self.f.AppendInst(self.cur_blk, IrOp.SimdReplaceLane, IrType.V128, args[..], u64(sub), u32(lane))
            try self.PushInstResult(id)
        } else {
            out_ty := match sub {
                29..31 { IrType.I64 }
                31..33 { IrType.F32 }
                33..35 { IrType.F64 }
                _ { IrType.I32 }
            }
            vec := try self.PopVal()
            args: [1]ValId = [vec]
            id := try self.f.AppendInst(self.cur_blk, IrOp.SimdExtractLane, out_ty, args[..], u64(sub), u32(lane))
            try self.PushInstResult(id)
        }
        return
    }

    // 5. Vector comparisons (`35..76`): `[v128, v128] -> [v128]`.
    if sub >= wasm.SimdI8x16Eq && sub <= wasm.SimdF64x2Ge {
        v1 := try self.PopVal()
        v0 := try self.PopVal()
        args: [2]ValId = [v0, v1]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdBinary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 6. Bitwise ops (`77..83`).
    if sub == wasm.SimdV128Not {
        v0 := try self.PopVal()
        args: [1]ValId = [v0]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdUnary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }
    if sub >= wasm.SimdV128And && sub <= wasm.SimdV128Xor {
        v1 := try self.PopVal()
        v0 := try self.PopVal()
        args: [2]ValId = [v0, v1]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdBinary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.SimdV128Bitselect {
        c := try self.PopVal()
        v2 := try self.PopVal()
        v1 := try self.PopVal()
        args: [3]ValId = [v1, v2, c]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdTernary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.SimdV128AnyTrue {
        v0 := try self.PopVal()
        args: [1]ValId = [v0]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdTest, IrType.I32, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 7. Memory lane loads (`84..87`) and lane stores (`88..91`).
    if sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Store64Lane {
        ma := try ReadMemArg(r, m)
        lane := r.ReadByte() else e { fail DecodeErr(e) }
        max_lanes := match sub {
            84 | 88 { u8(16) }
            85 | 89 { u8(8) }
            86 | 90 { u8(4) }
            _ { u8(2) }
        }
        if lane >= max_lanes {
            fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "invalid SIMD memory lane index")
        }
        imm2 := PackMemImm2(ma.mem_idx, ma.align, u32(lane), sub)
        guard_flag: u16 = if self.opts.guarded_memory && ma.mem_idx == 0 { InstFlagGuardedMem } else { 0 }
        width := SimdMemAccessBytes(sub)
        vec := try self.PopVal()
        idx := try self.PopVal()
        mem_base := try self.EmitMemAccessPrep(ma.mem_idx, idx, ma.mem_offset, width)
        args: [3]ValId = [mem_base, idx, vec]
        if sub <= wasm.SimdV128Load64Lane {
            id := try self.f.AppendInstFlags(
                self.cur_blk,
                IrOp.SimdLoadLane,
                IrType.V128,
                DefaultFlags(IrOp.SimdLoadLane) | guard_flag,
                args[..],
                u64(ma.mem_offset),
                imm2,
            )
            try self.PushInstResult(id)
        } else {
            _ = try self.f.AppendInstFlags(
                self.cur_blk,
                IrOp.SimdStoreLane,
                IrType.Void,
                DefaultFlags(IrOp.SimdStoreLane) | guard_flag,
                args[..],
                u64(ma.mem_offset),
                imm2,
            )
        }
        return
    }

    // 8. Predicates / bitmasks `[v128] -> [i32]`.
    if sub == wasm.SimdI8x16AllTrue || sub == wasm.SimdI8x16Bitmask ||
        sub == wasm.SimdI16x8AllTrue || sub == wasm.SimdI16x8Bitmask ||
        sub == wasm.SimdI32x4AllTrue || sub == wasm.SimdI32x4Bitmask ||
        sub == wasm.SimdI64x2AllTrue || sub == wasm.SimdI64x2Bitmask {
        v0 := try self.PopVal()
        args: [1]ValId = [v0]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdTest, IrType.I32, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 9. Vector shifts `[v128, i32] -> [v128]`.
    if (sub >= wasm.SimdI8x16Shl && sub <= wasm.SimdI8x16ShrU) ||
        (sub >= wasm.SimdI16x8Shl && sub <= wasm.SimdI16x8ShrU) ||
        (sub >= wasm.SimdI32x4Shl && sub <= wasm.SimdI32x4ShrU) ||
        (sub >= wasm.SimdI64x2Shl && sub <= wasm.SimdI64x2ShrU) {
        sh := try self.PopVal()
        vec := try self.PopVal()
        args: [2]ValId = [vec, sh]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdShift, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 10. Unary `[v128] -> [v128]`.
    if IsSimdUnarySub(sub) {
        v0 := try self.PopVal()
        args: [1]ValId = [v0]
        id := try self.f.AppendInst(self.cur_blk, IrOp.SimdUnary, IrType.V128, args[..], u64(sub), 0)
        try self.PushInstResult(id)
        return
    }

    // 11. Binary `[v128, v128] -> [v128]`.
    v1 := try self.PopVal()
    v0 := try self.PopVal()
    args: [2]ValId = [v0, v1]
    id := try self.f.AppendInst(self.cur_blk, IrOp.SimdBinary, IrType.V128, args[..], u64(sub), 0)
    try self.PushInstResult(id)
}
