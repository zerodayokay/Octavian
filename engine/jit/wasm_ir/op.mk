// Complete WebAssembly Core 2.0 + SIMD128 + O2 strength-reduction opcode set (`IrOp`),
// packed immediate helpers (`PackMemImm2` / `PackIndexedImm2`), default effect flags,
// and access-width / comparison helpers.

import oct_front.wasm

/// Compact SSA instruction opcode covering all WebAssembly Core 2.0, SIMD128 (236 ops),
/// memory/bounds abstractions, and x86-64 O2 strength-reduction primitives.
export enum IrOp: u8 {
    // --- Constants ---
    /// `i32.const` (`imm = u64(u32(val))`).
    ConstI32
    /// `i64.const` (`imm = u64(val)`).
    ConstI64
    /// `f32.const` (`imm = u64(f32_bits)`).
    ConstF32
    /// `f64.const` (`imm = f64_bits`).
    ConstF64
    /// `v128.const` (`imm = const128_id`).
    ConstV128
    /// `ref.null` (`imm = 0` funcref, `1` externref).
    ConstRefNull
    /// `ref.func` (`imm = func_idx`).
    RefFunc

    // --- Instance, Memory Control, Bounds & Globals ---
    /// Loads linear memory base pointer (`I64`, `imm = mem_idx`; CSE/LICM-able between `MayGrowMem` barriers).
    LoadMemBase
    /// Loads linear memory byte size (`I64`, `imm = mem_idx`; CSE/LICM-able between `MayGrowMem` barriers).
    LoadMemSize
    /// Explicit bounds check `u64(u32(idx)) + access_end_off <= mem_size` (`args = [idx: I32, size: I64]`, `imm = access_end_off`, `imm2 = mem_idx`).
    BoundsCheck
    /// `global.get` (`imm = global_idx`; sets `InstFlagPure | InstFlagImmGlobal` when immutable).
    GlobalGet
    /// `global.set` (`args = [val]`, `imm = global_idx`).
    GlobalSet
    /// `memory.size` (`imm = mem_idx`, returns page count `I32`).
    MemorySize
    /// `memory.grow` (`args = [delta: I32]`, `imm = mem_idx`, returns old pages or -1 `I32`).
    MemoryGrow
    /// `memory.copy` (`args = [dst: I32, src: I32, len: I32]`, `imm = dst_mem`, `imm2 = src_mem`).
    MemoryCopy
    /// `memory.fill` (`args = [dst: I32, val: I32, len: I32]`, `imm = mem_idx`).
    MemoryFill
    /// `memory.init` (`args = [dst: I32, src: I32, len: I32]`, `imm = data_idx`, `imm2 = mem_idx`).
    MemoryInit
    /// `data.drop` (`imm = data_idx`).
    DataDrop

    // --- Scalar Linear-Memory Loads (`args = [mem_base: I64, addr: I32]`, `imm = mem_offset`, `imm2 = PackMemImm2`) ---
    /// `i32.load`.
    I32Load
    /// `i64.load`.
    I64Load
    /// `f32.load`.
    F32Load
    /// `f64.load`.
    F64Load
    /// `i32.load8_s`.
    I32Load8S
    /// `i32.load8_u`.
    I32Load8U
    /// `i32.load16_s`.
    I32Load16S
    /// `i32.load16_u`.
    I32Load16U
    /// `i64.load8_s`.
    I64Load8S
    /// `i64.load8_u`.
    I64Load8U
    /// `i64.load16_s`.
    I64Load16S
    /// `i64.load16_u`.
    I64Load16U
    /// `i64.load32_s`.
    I64Load32S
    /// `i64.load32_u`.
    I64Load32U

    // --- Scalar Linear-Memory Stores (`args = [mem_base: I64, addr: I32, val]`, `imm = mem_offset`, `imm2 = PackMemImm2`) ---
    /// `i32.store`.
    I32Store
    /// `i64.store`.
    I64Store
    /// `f32.store`.
    F32Store
    /// `f64.store`.
    F64Store
    /// `i32.store8`.
    I32Store8
    /// `i32.store16`.
    I32Store16
    /// `i64.store8`.
    I64Store8
    /// `i64.store16`.
    I64Store16
    /// `i64.store32`.
    I64Store32

    // --- Addressing-Mode & Scaled Memory Ops (for x86-64 `[rbx + idx*scale + offset]` lowering) ---
    /// Effective 32-bit address computation `base + idx * scale + addend` (`args = [base: I32, idx: I32]`, `imm = addend`, `imm2 = scale`).
    AddrAdd
    /// Scaled scalar load from `[mem_base + zext32(idx) * (1 << scale_log2) + offset]` (`args = [mem_base: I64, idx: I32]`, `imm = offset`, `imm2 = PackIndexedImm2`).
    LoadIndexed
    /// Scaled scalar store to `[mem_base + zext32(idx) * (1 << scale_log2) + offset]` (`args = [mem_base: I64, idx: I32, val]`, `imm = offset`, `imm2 = PackIndexedImm2`).
    StoreIndexed

    // --- Tables & References ---
    /// `ref.is_null` (`args = [ref: Ref]` -> `I32`).
    RefIsNull
    /// `table.get` (`args = [idx: I32]`, `imm = table_idx` -> `Ref`).
    TableGet
    /// `table.set` (`args = [idx: I32, val: Ref]`, `imm = table_idx`).
    TableSet
    /// `table.size` (`imm = table_idx` -> `I32`).
    TableSize
    /// `table.grow` (`args = [init_val: Ref, delta: I32]`, `imm = table_idx` -> `I32`).
    TableGrow
    /// `table.fill` (`args = [dst: I32, val: Ref, len: I32]`, `imm = table_idx`).
    TableFill
    /// `table.copy` (`args = [dst: I32, src: I32, len: I32]`, `imm = dst_tbl`, `imm2 = src_tbl`).
    TableCopy
    /// `table.init` (`args = [dst: I32, src: I32, len: I32]`, `imm = elem_idx`, `imm2 = table_idx`).
    TableInit
    /// `elem.drop` (`imm = elem_idx`).
    ElemDrop

    // --- Calls (single or multi-value results via `Inst.result` + `extra_results_pool`) ---
    /// Direct function call `call func_idx` (`args = [params...]`, `imm = func_idx`, `imm2 = type_idx`).
    Call
    /// Indirect function call `call_indirect type_idx table_idx` (`args = [callee_idx: I32, params...]`, `imm = type_idx`, `imm2 = table_idx`).
    CallIndirect

    // --- Parametric & Copy ---
    /// `select` (`args = [cond: I32, true_val: T, false_val: T]` -> `T`).
    Select
    /// Value copy / identity (`args = [val: T]` -> `T`).
    Copy

    // --- I32 ALU, Bitops, Comparisons & Sign Extensions ---
    /// `i32.add`.
    I32Add
    /// `i32.sub`.
    I32Sub
    /// `i32.mul`.
    I32Mul
    /// `i32.div_s` (traps on `/ 0` or `INT32_MIN / -1`).
    I32DivS
    /// `i32.div_u` (traps on `/ 0`).
    I32DivU
    /// `i32.rem_s` (traps on `% 0`).
    I32RemS
    /// `i32.rem_u` (traps on `% 0`).
    I32RemU
    /// `i32.and`.
    I32And
    /// `i32.or`.
    I32Or
    /// `i32.xor`.
    I32Xor
    /// `i32.shl`.
    I32Shl
    /// `i32.shr_s`.
    I32ShrS
    /// `i32.shr_u`.
    I32ShrU
    /// `i32.rotl`.
    I32Rotl
    /// `i32.rotr`.
    I32Rotr
    /// `i32.clz`.
    I32Clz
    /// `i32.ctz`.
    I32Ctz
    /// `i32.popcnt`.
    I32Popcnt
    /// `i32.eqz`.
    I32Eqz
    /// `i32.eq`.
    I32Eq
    /// `i32.ne`.
    I32Ne
    /// `i32.lt_s`.
    I32LtS
    /// `i32.lt_u`.
    I32LtU
    /// `i32.gt_s`.
    I32GtS
    /// `i32.gt_u`.
    I32GtU
    /// `i32.le_s`.
    I32LeS
    /// `i32.le_u`.
    I32LeU
    /// `i32.ge_s`.
    I32GeS
    /// `i32.ge_u`.
    I32GeU
    /// `i32.extend8_s`.
    I32Extend8S
    /// `i32.extend16_s`.
    I32Extend16S

    // --- I64 ALU, Bitops, Comparisons & Sign Extensions ---
    /// `i64.add`.
    I64Add
    /// `i64.sub`.
    I64Sub
    /// `i64.mul`.
    I64Mul
    /// `i64.div_s` (traps on `/ 0` or `INT64_MIN / -1`).
    I64DivS
    /// `i64.div_u` (traps on `/ 0`).
    I64DivU
    /// `i64.rem_s` (traps on `% 0`).
    I64RemS
    /// `i64.rem_u` (traps on `% 0`).
    I64RemU
    /// `i64.and`.
    I64And
    /// `i64.or`.
    I64Or
    /// `i64.xor`.
    I64Xor
    /// `i64.shl`.
    I64Shl
    /// `i64.shr_s`.
    I64ShrS
    /// `i64.shr_u`.
    I64ShrU
    /// `i64.rotl`.
    I64Rotl
    /// `i64.rotr`.
    I64Rotr
    /// `i64.clz`.
    I64Clz
    /// `i64.ctz`.
    I64Ctz
    /// `i64.popcnt`.
    I64Popcnt
    /// `i64.eqz` (`args = [I64]` -> `I32`).
    I64Eqz
    /// `i64.eq`.
    I64Eq
    /// `i64.ne`.
    I64Ne
    /// `i64.lt_s`.
    I64LtS
    /// `i64.lt_u`.
    I64LtU
    /// `i64.gt_s`.
    I64GtS
    /// `i64.gt_u`.
    I64GtU
    /// `i64.le_s`.
    I64LeS
    /// `i64.le_u`.
    I64LeU
    /// `i64.ge_s`.
    I64GeS
    /// `i64.ge_u`.
    I64GeU
    /// `i64.extend8_s`.
    I64Extend8S
    /// `i64.extend16_s`.
    I64Extend16S
    /// `i64.extend32_s`.
    I64Extend32S

    // --- F32 Operations ---
    /// `f32.abs`.
    F32Abs
    /// `f32.neg`.
    F32Neg
    /// `f32.ceil`.
    F32Ceil
    /// `f32.floor`.
    F32Floor
    /// `f32.trunc`.
    F32Trunc
    /// `f32.nearest`.
    F32Nearest
    /// `f32.sqrt`.
    F32Sqrt
    /// `f32.add`.
    F32Add
    /// `f32.sub`.
    F32Sub
    /// `f32.mul`.
    F32Mul
    /// `f32.div`.
    F32Div
    /// `f32.min`.
    F32Min
    /// `f32.max`.
    F32Max
    /// `f32.copysign`.
    F32Copysign
    /// `f32.eq`.
    F32Eq
    /// `f32.ne`.
    F32Ne
    /// `f32.lt`.
    F32Lt
    /// `f32.gt`.
    F32Gt
    /// `f32.le`.
    F32Le
    /// `f32.ge`.
    F32Ge

    // --- F64 Operations ---
    /// `f64.abs`.
    F64Abs
    /// `f64.neg`.
    F64Neg
    /// `f64.ceil`.
    F64Ceil
    /// `f64.floor`.
    F64Floor
    /// `f64.trunc`.
    F64Trunc
    /// `f64.nearest`.
    F64Nearest
    /// `f64.sqrt`.
    F64Sqrt
    /// `f64.add`.
    F64Add
    /// `f64.sub`.
    F64Sub
    /// `f64.mul`.
    F64Mul
    /// `f64.div`.
    F64Div
    /// `f64.min`.
    F64Min
    /// `f64.max`.
    F64Max
    /// `f64.copysign`.
    F64Copysign
    /// `f64.eq`.
    F64Eq
    /// `f64.ne`.
    F64Ne
    /// `f64.lt`.
    F64Lt
    /// `f64.gt`.
    F64Gt
    /// `f64.le`.
    F64Le
    /// `f64.ge`.
    F64Ge

    // --- Conversions & Bit Reinterpretations ---
    /// `i32.wrap_i64`.
    I32WrapI64
    /// `i64.extend_i32_s`.
    I64ExtendI32S
    /// `i64.extend_i32_u`.
    I64ExtendI32U
    /// `i32.trunc_f32_s` (trapping).
    I32TruncF32S
    /// `i32.trunc_f32_u` (trapping).
    I32TruncF32U
    /// `i32.trunc_f64_s` (trapping).
    I32TruncF64S
    /// `i32.trunc_f64_u` (trapping).
    I32TruncF64U
    /// `i64.trunc_f32_s` (trapping).
    I64TruncF32S
    /// `i64.trunc_f32_u` (trapping).
    I64TruncF32U
    /// `i64.trunc_f64_s` (trapping).
    I64TruncF64S
    /// `i64.trunc_f64_u` (trapping).
    I64TruncF64U
    /// `i32.trunc_sat_f32_s` (non-trapping).
    I32TruncSatF32S
    /// `i32.trunc_sat_f32_u` (non-trapping).
    I32TruncSatF32U
    /// `i32.trunc_sat_f64_s` (non-trapping).
    I32TruncSatF64S
    /// `i32.trunc_sat_f64_u` (non-trapping).
    I32TruncSatF64U
    /// `i64.trunc_sat_f32_s` (non-trapping).
    I64TruncSatF32S
    /// `i64.trunc_sat_f32_u` (non-trapping).
    I64TruncSatF32U
    /// `i64.trunc_sat_f64_s` (non-trapping).
    I64TruncSatF64S
    /// `i64.trunc_sat_f64_u` (non-trapping).
    I64TruncSatF64U
    /// `f32.convert_i32_s`.
    F32ConvertI32S
    /// `f32.convert_i32_u`.
    F32ConvertI32U
    /// `f32.convert_i64_s`.
    F32ConvertI64S
    /// `f32.convert_i64_u`.
    F32ConvertI64U
    /// `f32.demote_f64`.
    F32DemoteF64
    /// `f64.convert_i32_s`.
    F64ConvertI32S
    /// `f64.convert_i32_u`.
    F64ConvertI32U
    /// `f64.convert_i64_s`.
    F64ConvertI64S
    /// `f64.convert_i64_u`.
    F64ConvertI64U
    /// `f64.promote_f32`.
    F64PromoteF32
    /// `i32.reinterpret_f32`.
    I32ReinterpretF32
    /// `i64.reinterpret_f64`.
    I64ReinterpretF64
    /// `f32.reinterpret_i32`.
    F32ReinterpretI32
    /// `f64.reinterpret_i64`.
    F64ReinterpretI64

    // --- Grouped SIMD128 Ops (exact `0xFD` sub-opcode stored in `imm` or `PackMemImm2`) ---
    /// Vector memory loads (`v128.load`, `load8x8/16x4/32x2_s/u`, `load32/64_zero`; `args = [mem_base, addr]`).
    SimdLoad
    /// Vector memory store (`v128.store`; `args = [mem_base, addr, vec]`).
    SimdStore
    /// Vector splat loads (`v128.load8/16/32/64_splat`; `args = [mem_base, addr]`).
    SimdLoadSplat
    /// Vector lane load (`v128.load8/16/32/64_lane`; `args = [mem_base, addr, vec]` -> `V128`).
    SimdLoadLane
    /// Vector lane store (`v128.store8/16/32/64_lane`; `args = [mem_base, addr, vec]` -> `Void`).
    SimdStoreLane
    /// Scalar-to-vector splat (`i8x16..f64x2.splat`; `args = [scalar]`, `imm = sub` -> `V128`).
    SimdSplat
    /// Vector lane extract (`args = [vec]`, `imm = sub`, `imm2 = lane` -> scalar).
    SimdExtractLane
    /// Vector lane replace (`args = [vec, scalar]`, `imm = sub`, `imm2 = lane` -> `V128`).
    SimdReplaceLane
    /// `i8x16.shuffle` (`args = [v0, v1]`, `imm = const128_id`, `imm2 = SimdI8x16Shuffle` -> `V128`).
    SimdShuffle
    /// Unary `[v128] -> [v128]` SIMD128 operation (`imm = sub`).
    SimdUnary
    /// Binary `[v128, v128] -> [v128]` SIMD128 operation (`imm = sub`).
    SimdBinary
    /// Ternary `[v128, v128, v128] -> [v128]` SIMD128 operation (`v128.bitselect`, `imm = sub`).
    SimdTernary
    /// Vector shift `[v128, i32] -> [v128]` SIMD128 operation (`imm = sub`).
    SimdShift
    /// Vector test/bitmask `[v128] -> [i32]` SIMD128 operation (`any_true`, `all_true`, `bitmask`, `imm = sub`).
    SimdTest

    // --- O2 Strength-Reduction & x86-64 Friendly Primitives ---
    /// High 32 bits of unsigned 32x32->64 multiply (`args = [a: I32, b: I32]` -> `I32`).
    I32MulHiU
    /// High 32 bits of signed 32x32->64 multiply (`args = [a: I32, b: I32]` -> `I32`).
    I32MulHiS
    /// High 64 bits of unsigned 64x64->128 multiply (`args = [a: I64, b: I64]` -> `I64`).
    I64MulHiU
    /// High 64 bits of signed 64x64->128 multiply (`args = [a: I64, b: I64]` -> `I64`).
    I64MulHiS
    /// 32-bit scaled add `base + idx * scale + addend` (or `idx * scale + addend` with 1 arg; `imm = addend`, `imm2 = scale` in `{1,2,4,8}`).
    I32LeaScale
    /// 64-bit scaled add `base + idx * scale + addend` (or `idx * scale + addend` with 1 arg; `imm = addend`, `imm2 = scale` in `{1,2,4,8}`).
    I64LeaScale
    /// 32-bit bitwise AND-NOT `(~a) & b` (`args = [a: I32, b: I32]` -> `I32`, lowers to BMI1 `andn`).
    I32Andn
    /// 64-bit bitwise AND-NOT `(~a) & b` (`args = [a: I64, b: I64]` -> `I64`, lowers to BMI1 `andn`).
    I64Andn
}

// --- Packed Memory Immediate Helpers ---

/// Packs `(mem_idx, align, lane, simd_sub)` into a single 32-bit `Inst.imm2` word:
/// bits 0..15 = `mem_idx`, bits 16..19 = `align`, bits 20..23 = `lane`, bits 24..31 = `simd_sub`.
export PackMemImm2(mem_idx: u32, align: u32, lane: u32, simd_sub: u32): u32 {
    return (mem_idx & 0xFFFF) |
        ((align & 0xF) << 16) |
        ((lane & 0xF) << 20) |
        ((simd_sub & 0xFF) << 24)
}

/// Extracts `mem_idx` (bits 0..15) from a packed memory `imm2`.
export UnpackMemIdx(imm2: u32): u32 {
    return imm2 & 0xFFFF
}

/// Extracts `align` log2 (bits 16..19) from a packed memory `imm2`.
export UnpackMemAlign(imm2: u32): u32 {
    return (imm2 >> 16) & 0xF
}

/// Extracts SIMD lane index `0..15` (bits 20..23) from a packed memory `imm2`.
export UnpackMemLane(imm2: u32): u32 {
    return (imm2 >> 20) & 0xF
}

/// Extracts SIMD sub-opcode `0..255` (bits 24..31) from a packed memory `imm2`.
export UnpackMemSub(imm2: u32): u32 {
    return (imm2 >> 24) & 0xFF
}

/// Packed sub-kind tags stored in bits 24..31 of `LoadIndexed` / `StoreIndexed` `imm2`.
export const IndexedI32: u32 = 0
/// Packed sub-kind tag for `i64.load` / `i64.store`.
export const IndexedI64: u32 = 1
/// Packed sub-kind tag for `f32.load` / `f32.store`.
export const IndexedF32: u32 = 2
/// Packed sub-kind tag for `f64.load` / `f64.store`.
export const IndexedF64: u32 = 3
/// Packed sub-kind tag for `i32.load8_s` / `i32.store8`.
export const IndexedI32W8S: u32 = 4
/// Packed sub-kind tag for `i32.load8_u`.
export const IndexedI32W8U: u32 = 5
/// Packed sub-kind tag for `i32.load16_s` / `i32.store16`.
export const IndexedI32W16S: u32 = 6
/// Packed sub-kind tag for `i32.load16_u`.
export const IndexedI32W16U: u32 = 7
/// Packed sub-kind tag for `i64.load8_s` / `i64.store8`.
export const IndexedI64W8S: u32 = 8
/// Packed sub-kind tag for `i64.load8_u`.
export const IndexedI64W8U: u32 = 9
/// Packed sub-kind tag for `i64.load16_s` / `i64.store16`.
export const IndexedI64W16S: u32 = 10
/// Packed sub-kind tag for `i64.load16_u`.
export const IndexedI64W16U: u32 = 11
/// Packed sub-kind tag for `i64.load32_s` / `i64.store32`.
export const IndexedI64W32S: u32 = 12
/// Packed sub-kind tag for `i64.load32_u`.
export const IndexedI64W32U: u32 = 13

/// Packs `(mem_idx, align, scale_log2, access_kind)` into `imm2` for `LoadIndexed` / `StoreIndexed`.
export PackIndexedImm2(mem_idx: u32, align: u32, scale_log2: u32, access_kind: u32): u32 {
    return PackMemImm2(mem_idx, align, scale_log2, access_kind)
}

/// Extracts `scale_log2` (`0..3`, meaning scale `1, 2, 4, 8`) from `LoadIndexed` / `StoreIndexed` `imm2`.
export UnpackIndexedScaleLog2(imm2: u32): u32 {
    return UnpackMemLane(imm2)
}

/// Extracts the scalar access sub-kind tag from `LoadIndexed` / `StoreIndexed` `imm2`.
export UnpackIndexedKind(imm2: u32): u32 {
    return UnpackMemSub(imm2)
}

// --- Opcode Classification & Metadata Helpers ---

/// Returns the default conservative `Inst.flags` bitmask for opcode `op`.
export DefaultFlags(op: IrOp): u16 {
    return match op {
        .LoadMemBase | .LoadMemSize | .MemorySize | .TableSize { 0 }
        .BoundsCheck | .TableGet { InstFlagMayTrap }
        .GlobalGet { InstFlagReadsGlobal }
        .GlobalSet | .DataDrop | .ElemDrop | .TableGrow { InstFlagSideEffect }
        .MemoryGrow { InstFlagSideEffect | InstFlagMayGrowMem }
        .MemoryCopy { InstFlagSideEffect | InstFlagMayTrap | InstFlagReadsMem }
        .MemoryFill | .MemoryInit | .TableSet | .TableFill | .TableCopy | .TableInit { InstFlagSideEffect | InstFlagMayTrap }
        .Call | .CallIndirect { InstFlagSideEffect | InstFlagMayTrap | InstFlagMayGrowMem }
        .I32Load | .I64Load | .F32Load | .F64Load | .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U |
            .I64Load8S | .I64Load8U | .I64Load16S | .I64Load16U | .I64Load32S | .I64Load32U | .LoadIndexed |
            .SimdLoad | .SimdLoadSplat | .SimdLoadLane {
            InstFlagReadsMem | InstFlagMayTrap
        }
        .I32Store | .I64Store | .F32Store | .F64Store | .I32Store8 | .I32Store16 | .I64Store8 | .I64Store16 | .I64Store32 |
            .StoreIndexed | .SimdStore | .SimdStoreLane {
            InstFlagSideEffect | InstFlagMayTrap
        }
        .I32DivS | .I32DivU | .I32RemS | .I32RemU | .I64DivS | .I64DivU | .I64RemS | .I64RemU |
            .I32TruncF32S | .I32TruncF32U | .I32TruncF64S | .I32TruncF64U |
            .I64TruncF32S | .I64TruncF32U | .I64TruncF64S | .I64TruncF64U {
            InstFlagMayTrap
        }
        _ { InstFlagPure }
    }
}

/// Returns true iff `op` is a binary commutative operation whose operands can be canonically ordered for GVN.
export IsCommutative(op: IrOp): bool {
    return match op {
        .I32Add | .I32Mul | .I32And | .I32Or | .I32Xor | .I32Eq | .I32Ne |
            .I64Add | .I64Mul | .I64And | .I64Or | .I64Xor | .I64Eq | .I64Ne |
            .F32Eq | .F32Ne | .F64Eq | .F64Ne |
            .I32MulHiU | .I32MulHiS | .I64MulHiU | .I64MulHiS {
            true
        }
        _ { false }
    }
}

/// Returns the byte access width (`1`, `2`, `4`, or `8`) for a scalar load/store `IrOp`, or `0` for non-memory ops.
export ScalarMemAccessBytes(op: IrOp): u32 {
    return match op {
        .I32Load8S | .I32Load8U | .I64Load8S | .I64Load8U | .I32Store8 | .I64Store8 { 1 }
        .I32Load16S | .I32Load16U | .I64Load16S | .I64Load16U | .I32Store16 | .I64Store16 { 2 }
        .I32Load | .F32Load | .I64Load32S | .I64Load32U | .I32Store | .F32Store | .I64Store32 { 4 }
        .I64Load | .F64Load | .I64Store | .F64Store { 8 }
        _ { 0 }
    }
}

/// Returns the byte access width (`1`, `2`, `4`, `8`, or `16`) for a `0xFD` SIMD128 memory sub-opcode.
export SimdMemAccessBytes(sub: u32): u32 {
    if sub == wasm.SimdV128Load || sub == wasm.SimdV128Store {
        return 16
    }
    if sub == wasm.SimdV128Load8Splat || sub == wasm.SimdV128Load8Lane || sub == wasm.SimdV128Store8Lane {
        return 1
    }
    if sub == wasm.SimdV128Load16Splat || sub == wasm.SimdV128Load16Lane || sub == wasm.SimdV128Store16Lane {
        return 2
    }
    if sub == wasm.SimdV128Load32Splat || sub == wasm.SimdV128Load32Zero ||
        sub == wasm.SimdV128Load32Lane || sub == wasm.SimdV128Store32Lane {
        return 4
    }
    return 8
}

/// Returns the indexed access sub-kind tag for a scalar load `IrOp`, or `none` if `op` is not a scalar load.
export ScalarLoadToIndexedKind(op: IrOp): ?u32 {
    return match op {
        .I32Load { some(IndexedI32) }
        .I64Load { some(IndexedI64) }
        .F32Load { some(IndexedF32) }
        .F64Load { some(IndexedF64) }
        .I32Load8S { some(IndexedI32W8S) }
        .I32Load8U { some(IndexedI32W8U) }
        .I32Load16S { some(IndexedI32W16S) }
        .I32Load16U { some(IndexedI32W16U) }
        .I64Load8S { some(IndexedI64W8S) }
        .I64Load8U { some(IndexedI64W8U) }
        .I64Load16S { some(IndexedI64W16S) }
        .I64Load16U { some(IndexedI64W16U) }
        .I64Load32S { some(IndexedI64W32S) }
        .I64Load32U { some(IndexedI64W32U) }
        _ { none }
    }
}

/// Returns the indexed access sub-kind tag for a scalar store `IrOp`, or `none` if `op` is not a scalar store.
export ScalarStoreToIndexedKind(op: IrOp): ?u32 {
    return match op {
        .I32Store { some(IndexedI32) }
        .I64Store { some(IndexedI64) }
        .F32Store { some(IndexedF32) }
        .F64Store { some(IndexedF64) }
        .I32Store8 { some(IndexedI32W8S) }
        .I32Store16 { some(IndexedI32W16S) }
        .I64Store8 { some(IndexedI64W8S) }
        .I64Store16 { some(IndexedI64W16S) }
        .I64Store32 { some(IndexedI64W32S) }
        _ { none }
    }
}

/// Maps an integer comparison `IrOp` (`I32Eq..I32GeU` or `I64Eq..I64GeU`) to `(cc, is_i64)`, or `none`.
export OpToCmpCC(op: IrOp): ?(cc: u8, is_i64: bool) {
    return match op {
        .I32Eq { some((cc: CmpEq, is_i64: false)) }
        .I32Ne { some((cc: CmpNe, is_i64: false)) }
        .I32LtS { some((cc: CmpLtS, is_i64: false)) }
        .I32LtU { some((cc: CmpLtU, is_i64: false)) }
        .I32GtS { some((cc: CmpGtS, is_i64: false)) }
        .I32GtU { some((cc: CmpGtU, is_i64: false)) }
        .I32LeS { some((cc: CmpLeS, is_i64: false)) }
        .I32LeU { some((cc: CmpLeU, is_i64: false)) }
        .I32GeS { some((cc: CmpGeS, is_i64: false)) }
        .I32GeU { some((cc: CmpGeU, is_i64: false)) }
        .I64Eq { some((cc: CmpEq, is_i64: true)) }
        .I64Ne { some((cc: CmpNe, is_i64: true)) }
        .I64LtS { some((cc: CmpLtS, is_i64: true)) }
        .I64LtU { some((cc: CmpLtU, is_i64: true)) }
        .I64GtS { some((cc: CmpGtS, is_i64: true)) }
        .I64GtU { some((cc: CmpGtU, is_i64: true)) }
        .I64LeS { some((cc: CmpLeS, is_i64: true)) }
        .I64LeU { some((cc: CmpLeU, is_i64: true)) }
        .I64GeS { some((cc: CmpGeS, is_i64: true)) }
        .I64GeU { some((cc: CmpGeU, is_i64: true)) }
        _ { none }
    }
}

/// Maps `(cc, is_i64)` back to the corresponding integer comparison `IrOp`.
export CmpCCToOp(cc: u8, is_i64: bool): IrOp {
    if is_i64 {
        return match cc {
            0 { IrOp.I64Eq }
            1 { IrOp.I64Ne }
            2 { IrOp.I64LtS }
            3 { IrOp.I64LtU }
            4 { IrOp.I64GtS }
            5 { IrOp.I64GtU }
            6 { IrOp.I64LeS }
            7 { IrOp.I64LeU }
            8 { IrOp.I64GeS }
            _ { IrOp.I64GeU }
        }
    }
    return match cc {
        0 { IrOp.I32Eq }
        1 { IrOp.I32Ne }
        2 { IrOp.I32LtS }
        3 { IrOp.I32LtU }
        4 { IrOp.I32GtS }
        5 { IrOp.I32GtU }
        6 { IrOp.I32LeS }
        7 { IrOp.I32LeU }
        8 { IrOp.I32GeS }
        _ { IrOp.I32GeU }
    }
}

/// Returns the stable numeric tag of `op` for GVN hashing.
export OpTag(op: IrOp): u32 {
    return u32(u8(op))
}
