// Tier 2 `Helios-Wasm O2` backward bitset liveness, program-point numbering, fixed-register
// clobber scanning, loop-depth spill weighting, and preference/coalescing hint collection.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

struct O2Interval {
    val: wasm_ir.ValId
    ty: wasm_ir.IrType
    start: u32
    end: u32
    weight: u64
    crosses_call: bool
    is_pinned_mem0: bool
    has_gpr_hint: bool
    gpr_hint: masm_x64.Gpr
    has_xmm_hint: bool
    xmm_hint: masm_x64.Xmm
    copy_hint: wasm_ir.ValId
    forbidden_gpr_mask: u16
}

struct ClobberPoint {
    pt: u32
    gpr_mask: u16
    // True for inclusive overlap (`start <= pt && pt <= end`, used by `BrTable` base GPR);
    // false for strict crossing (`start < pt && pt < end`, used by `Div`/`Rem`/`MulHi`/`Shift`).
    inclusive: bool
}

struct O2LivenessResult {
    intervals: List[O2Interval]
    imm_folded: []u8
    has_calls: bool
    has_helper_calls: bool
    is_pure_leaf: bool
    allow_rbx: bool
    uses_full_scratch: bool
    max_call_overflow_slots: u32
    block_start_pt: []u32
    block_end_pt: []u32
}

// Returns true iff `ty` is held in an XMM register / FP-vector class (`F32`, `F64`, `V128`).
O2IsXmmType(ty: wasm_ir.IrType): bool {
    return ty == wasm_ir.IrType.F32 || ty == wasm_ir.IrType.F64 || ty == wasm_ir.IrType.V128
}

// Returns true iff `op` invokes a C-ABI runtime helper (`WasmHelperTable`, needs Win64 shadow space & TempC staging).
O2IsHelperOnlyOp(op: wasm_ir.IrOp): bool {
    return match op {
        .MemoryGrow | .MemoryCopy | .MemoryFill | .MemoryInit | .DataDrop |
            .TableGet | .TableSet | .TableSize | .TableGrow | .TableFill | .TableCopy | .TableInit | .ElemDrop |
            .RefFunc { true }
        _ { false }
    }
}

// Returns true iff `op` invokes a Wasm callee or C-ABI runtime helper (clobbering all caller-saved regs).
O2IsCallOrHelperOp(op: wasm_ir.IrOp): bool {
    return op == wasm_ir.IrOp.Call || op == wasm_ir.IrOp.CallIndirect || O2IsHelperOnlyOp(op)
}

// Conservative check: returns true iff `inst` might read/write `OffFrameTempA..C` or `OffO2ScratchD..E`.
O2InstNeedsFullScratch(f: &wasm_ir.Func, id: wasm_ir.InstId, features: cpu.FeatureSet): bool {
    inst := &f.insts[Cast[int](id)]
    op := inst.op
    if O2IsHelperOnlyOp(op) {
        return true
    }
    return match op {
        .ConstF32 | .ConstF64 | .ConstV128 |
            .GlobalSet |
            .F32Store | .F64Store |
            .F32Abs | .F32Neg | .F32Ceil | .F32Floor | .F32Trunc | .F32Nearest | .F32Sqrt |
            .F32Add | .F32Sub | .F32Mul | .F32Div | .F32Min | .F32Max | .F32Copysign |
            .F32Eq | .F32Ne | .F32Lt | .F32Gt | .F32Le | .F32Ge |
            .F64Abs | .F64Neg | .F64Ceil | .F64Floor | .F64Trunc | .F64Nearest | .F64Sqrt |
            .F64Add | .F64Sub | .F64Mul | .F64Div | .F64Min | .F64Max | .F64Copysign |
            .F64Eq | .F64Ne | .F64Lt | .F64Gt | .F64Le | .F64Ge |
            .I32TruncF32S | .I32TruncF32U | .I32TruncF64S | .I32TruncF64U |
            .I64TruncF32S | .I64TruncF32U | .I64TruncF64S | .I64TruncF64U |
            .I32TruncSatF32S | .I32TruncSatF32U | .I32TruncSatF64S | .I32TruncSatF64U |
            .I64TruncSatF32S | .I64TruncSatF32U | .I64TruncSatF64S | .I64TruncSatF64U |
            .F32ConvertI32S | .F32ConvertI32U | .F32ConvertI64S | .F32ConvertI64U | .F32DemoteF64 |
            .F64ConvertI32S | .F64ConvertI32U | .F64ConvertI64S | .F64ConvertI64U | .F64PromoteF32 |
            .I32ReinterpretF32 | .I64ReinterpretF64 | .F32ReinterpretI32 | .F64ReinterpretI64 |
            .SimdLoad | .SimdStore | .SimdLoadSplat | .SimdLoadLane | .SimdStoreLane |
            .SimdSplat | .SimdExtractLane | .SimdReplaceLane | .SimdShuffle |
            .SimdUnary | .SimdBinary | .SimdTernary | .SimdShift | .SimdTest { true }
        .I32Store | .I64Store | .I32Store8 | .I32Store16 | .I64Store8 | .I64Store16 | .I64Store32 {
            inst.imm > 0x7FFF_FFFF || !O2StoreValIsConstImm(f, id)
        }
        .StoreIndexed {
            k := wasm_ir.UnpackIndexedKind(inst.imm2)
            k == wasm_ir.IndexedF32 || k == wasm_ir.IndexedF64 || inst.imm > 0x7FFF_FFFF || !O2StoreValIsConstImm(f, id)
        }
        .I32Popcnt | .I64Popcnt { !features.Has(cpu.Feature.Popcnt) }
        .I64LeaScale {
            s := Trunc[i64](inst.imm)
            s < -0x8000_0000 || s > 0x7FFF_FFFF
        }
        .AddrAdd | .I32LeaScale | .BoundsCheck |
            .I32Load | .I64Load | .F32Load | .F64Load |
            .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U |
            .I64Load8S | .I64Load8U | .I64Load16S | .I64Load16U |
            .I64Load32S | .I64Load32U | .LoadIndexed {
            inst.imm > 0x7FFF_FFFF
        }
        _ { false }
    }
}

// Returns 10^min(depth, 3) loop-depth spill weight multiplier.
LoopWeight(depth: u16): u64 {
    return match depth {
        0 { 1 }
        1 { 10 }
        2 { 100 }
        _ { 1000 }
    }
}

// Returns the slot index in `O2AllocGprs` (`0..11`) for `r`, or `-1` if `r` is not allocatable.
GprToAllocSlot(r: masm_x64.Gpr): int {
    for i in 0..O2AllocGprs.Len() {
        if O2AllocGprs[i] == r {
            return i
        }
    }
    return -1
}

// Returns the slot index in `O2AllocXmms` (`0..13`) for `x`, or `-1` if `x` is not allocatable.
XmmToAllocSlot(x: masm_x64.Xmm): int {
    for i in 0..O2AllocXmms.Len() {
        if O2AllocXmms[i] == x {
            return i
        }
    }
    return -1
}

// Bitmask helper for allocatable GPR slot `0..8`.
GprBit(r: masm_x64.Gpr): u16 {
    s := GprToAllocSlot(r)
    if s < 0 {
        return 0
    }
    return u16(1) << Trunc[u16](s)
}

// Bitset helpers over flat `[]u64` arrays of `words` u64s per block.
BitSet(bits: mut []u64, base: int, v: wasm_ir.ValId) {
    vi := Cast[int](v)
    bits[base + (vi >> 6)] = bits[base + (vi >> 6)] | (u64(1) << Trunc[u64](vi & 63))
}

BitClear(bits: mut []u64, base: int, v: wasm_ir.ValId) {
    vi := Cast[int](v)
    bits[base + (vi >> 6)] = bits[base + (vi >> 6)] & ~(u64(1) << Trunc[u64](vi & 63))
}

// Unions `dst[dst_base..+words] |= src[src_base..+words]`; returns true if any bit changed.
BitUnionInto(dst: mut []u64, dst_base: int, src: []u64, src_base: int, words: int): bool {
    var changed := false
    for w in 0..words {
        old := dst[dst_base + w]
        nw := old | src[src_base + w]
        if nw != old {
            dst[dst_base + w] = nw
            changed = true
        }
    }
    return changed
}

// Extends `[iv_start[v], iv_end[v]]` to cover program point `pt`.
ExtendRange(iv_start: mut []u32, iv_end: mut []u32, v: wasm_ir.ValId, pt: u32) {
    if v == wasm_ir.NoVal {
        return
    }
    vi := Cast[int](v)
    if vi >= iv_start.Len() {
        return
    }
    if pt < iv_start[vi] {
        iv_start[vi] = pt
    }
    if pt > iv_end[vi] {
        iv_end[vi] = pt
    }
}

// Records a use of `v` at `pt` with loop weight `w`.
RecordUse(iv_start: mut []u32, iv_end: mut []u32, weights: mut []u64, has_use: mut []u8, v: wasm_ir.ValId, pt: u32, w: u64) {
    if v == wasm_ir.NoVal {
        return
    }
    vi := Cast[int](v)
    if vi >= iv_start.Len() {
        return
    }
    has_use[vi] = 1
    weights[vi] +%= w
    ExtendRange(iv_start, iv_end, v, pt)
}

// Applies an outgoing edge `(target, args_off, args_len)` to `live_out[b]` during backward liveness.
AccumEdgeLiveOut(
    f: &wasm_ir.Func,
    live_out: mut []u64,
    out_base: int,
    live_in: []u64,
    words: int,
    target: wasm_ir.BlockId,
    args_off: u32,
    args_len: u16,
) {
    ti := Cast[int](target)
    if ti < f.blocks.Len() && !f.blocks[ti].dead {
        _ = BitUnionInto(live_out, out_base, live_in, ti * words, words)
    }
    args := f.ArgSlice(args_off, args_len)
    for k in 0..args.Len() {
        av := args[k]
        if av != wasm_ir.NoVal && Cast[int](av) < f.values.Len() {
            BitSet(live_out, out_base, av)
        }
    }
}

// Checks whether a sorted list of call points contains any `c` strictly inside `(start, end)`.
CrossesAnyCall(call_pts: []u32, start: u32, end: u32): bool {
    if call_pts.Len() == 0 || start >= end {
        return false
    }
    var lo := 0
    var hi := call_pts.Len()
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        if call_pts[mid] <= start {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo < call_pts.Len() && call_pts[lo] < end
}

// Computes the forbidden allocatable-GPR bitmask for an interval `[start, end]`.
ComputeForbiddenGprs(clobbers: []ClobberPoint, start: u32, end: u32): u16 {
    if clobbers.Len() == 0 || start > end {
        return 0
    }
    var lo := 0
    var hi := clobbers.Len()
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        if clobbers[mid].pt < start {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    var mask: u16 = 0
    var i := lo
    for i < clobbers.Len() && clobbers[i].pt <= end {
        c := clobbers[i]
        if c.inclusive {
            mask = mask | c.gpr_mask
        } else if c.pt > start && c.pt < end {
            mask = mask | c.gpr_mask
        }
        i += 1
    }
    return mask
}

// Helper: checks if SSA `v` is defined by a constant integer instruction (for shift count immediate checks).
O2IsConstInt(f: &wasm_ir.Func, v: wasm_ir.ValId): bool {
    if v == wasm_ir.NoVal || Cast[int](v) >= f.values.Len() {
        return false
    }
    di := f.values[Cast[int](v)].def_inst
    if di == wasm_ir.NoInst {
        return false
    }
    op := f.insts[Cast[int](di)].op
    return op == wasm_ir.IrOp.ConstI32 || op == wasm_ir.IrOp.ConstI64
}

TrailingZeros64(x: u64): int {
    var v := x
    var n := 0
    if (v & 0xFFFF_FFFF) == 0 {
        n += 32
        v = v >> 32
    }
    if (v & 0xFFFF) == 0 {
        n += 16
        v = v >> 16
    }
    if (v & 0xFF) == 0 {
        n += 8
        v = v >> 8
    }
    if (v & 0xF) == 0 {
        n += 4
        v = v >> 4
    }
    if (v & 0x3) == 0 {
        n += 2
        v = v >> 2
    }
    if (v & 0x1) == 0 {
        n += 1
    }
    return n
}

SetGprHintIfUnset(set: mut []u8, hints: mut []masm_x64.Gpr, v: wasm_ir.ValId, r: masm_x64.Gpr) {
    if v == wasm_ir.NoVal {
        return
    }
    vi := Cast[int](v)
    if vi < set.Len() && set[vi] == 0 {
        set[vi] = 1
        hints[vi] = r
    }
}

SetXmmHintIfUnset(set: mut []u8, hints: mut []masm_x64.Xmm, v: wasm_ir.ValId, x: masm_x64.Xmm) {
    if v == wasm_ir.NoVal {
        return
    }
    vi := Cast[int](v)
    if vi < set.Len() && set[vi] == 0 {
        set[vi] = 1
        hints[vi] = x
    }
}

ApplyCallHints(
    f: &wasm_ir.Func,
    id: wasm_ir.InstId,
    args: []wasm_ir.ValId,
    cabi: &FuncAbi,
    arg_skip: int,
    gpr_set: mut []u8,
    gpr_hints: mut []masm_x64.Gpr,
    xmm_set: mut []u8,
    xmm_hints: mut []masm_x64.Xmm,
) {
    for k in 0..cabi.params.Len() {
        ai := arg_skip + k
        if ai < args.Len() {
            pl := cabi.params[k]
            if pl.kind == AbiLocKind.Gpr {
                SetGprHintIfUnset(gpr_set, gpr_hints, args[ai], pl.gpr)
            } else if pl.kind == AbiLocKind.Xmm {
                SetXmmHintIfUnset(xmm_set, xmm_hints, args[ai], pl.xmm)
            }
        }
    }
    rc := f.InstResultCount(id)
    for k in 0..rc {
        if k < cabi.results.Len() {
            rv := f.InstResultAt(id, k)
            rl := cabi.results[k]
            if rl.kind == AbiLocKind.Gpr {
                SetGprHintIfUnset(gpr_set, gpr_hints, rv, rl.gpr)
            } else if rl.kind == AbiLocKind.Xmm {
                SetXmmHintIfUnset(xmm_set, xmm_hints, rv, rl.xmm)
            }
        }
    }
}

RecordEdgeUsesAndHints(
    f: &wasm_ir.Func,
    src_blk: wasm_ir.BlockId,
    target: wasm_ir.BlockId,
    args_off: u32,
    args_len: u16,
    b_term: u32,
    w_mult: u64,
    block_start_pt: []u32,
    iv_start: mut []u32,
    iv_end: mut []u32,
    weights: mut []u64,
    has_use: mut []u8,
    copy_hints: mut []wasm_ir.ValId,
    copy_hint_pri: mut []u8,
) {
    args := f.ArgSlice(args_off, args_len)
    tparams := f.BlockParams(target)
    ti := Cast[int](target)
    si := Cast[int](src_blk)
    is_backedge := block_start_pt[ti] <= block_start_pt[si]
    pri: u8 = if is_backedge { 3 } else { 2 }
    for k in 0..args.Len() {
        av := args[k]
        RecordUse(iv_start, iv_end, weights, has_use, av, b_term, w_mult)
        if k < tparams.Len() {
            pv := tparams[k]
            if av != wasm_ir.NoVal && pv != wasm_ir.NoVal && av != pv {
                avi := Cast[int](av)
                pvi := Cast[int](pv)
                // Backedge args prefer their loop header param (`pri = 3`); header params prefer entry arg (`pri = 2`).
                if pri > copy_hint_pri[avi] {
                    copy_hints[avi] = pv
                    copy_hint_pri[avi] = pri
                }
                if !is_backedge && copy_hint_pri[pvi] < 2 {
                    copy_hints[pvi] = av
                    copy_hint_pri[pvi] = 2
                }
            }
        }
    }
}

// Runs program-point numbering, fixed-clobber/call scanning, backward iterative bitset liveness,
// and live-interval construction for `AllocateRegsO2`.
BuildO2Liveness(
    a: &Arena,
    m: &wasm.WasmModule,
    f: &wasm_ir.Func,
    fn_abi: &FuncAbi,
    features: cpu.FeatureSet,
): WasmCompileError!O2LivenessResult from a {
    nb := f.blocks.Len()
    nv := f.values.Len()
    ni := f.insts.Len()
    n_rpo := f.rpo_order.Len()

    // 1. Assign dense linear program points across `f.rpo_order` and record call & clobber points.
    var block_start_pt := a.Slice[u32](nb) else { fail OomErr() }
    var block_term_pt := a.Slice[u32](nb) else { fail OomErr() }
    var block_end_pt := a.Slice[u32](nb) else { fail OomErr() }
    var inst_pt := a.Slice[u32](ni) else { fail OomErr() }

    var call_pts := List[u32].New(a)
    var clobbers := List[ClobberPoint].New(a)
    var has_calls := false
    var has_helper_calls := false
    var has_any_call := false
    var has_non_self_call := false
    var has_cross_instance_or_indirect := false
    var uses_full_scratch := fn_abi.param_overflow_slots > 0
    var max_call_ovf: u32 = 0
    has_bmi2 := features.Has(cpu.Feature.Bmi2)

    var pt: u32 = 2
    for ri in 0..n_rpo {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        block_start_pt[bi] = pt
        pt +%= 2

        var id := f.blocks[bi].first_inst
        for id != wasm_ir.NoInst {
            ii := Cast[int](id)
            inst := &f.insts[ii]
            inst_pt[ii] = pt

            if !uses_full_scratch && O2InstNeedsFullScratch(f, id, features) {
                uses_full_scratch = true
            }
            if O2IsCallOrHelperOp(inst.op) {
                has_calls = true
                has_any_call = true
                if O2IsHelperOnlyOp(inst.op) {
                    has_helper_calls = true
                    has_non_self_call = true
                    has_cross_instance_or_indirect = true
                }
                call_pts.Push(pt) else { fail OomErr() }
                if inst.op == wasm_ir.IrOp.Call {
                    cidx := Trunc[u32](inst.imm)
                    if cidx != f.func_idx {
                        has_non_self_call = true
                    }
                    if cidx < m.num_imported_funcs {
                        has_cross_instance_or_indirect = true
                    }
                    cft := m.FuncTypeOf(cidx) else {
                        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call func idx out of bounds")
                    }
                    cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                    if cabi.param_overflow_slots > max_call_ovf {
                        max_call_ovf = cabi.param_overflow_slots
                    }
                } else if inst.op == wasm_ir.IrOp.CallIndirect {
                    has_non_self_call = true
                    has_cross_instance_or_indirect = true
                    if inst.imm2 != 0 {
                        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-table call_indirect (table_idx > 0) not yet supported in Helios-Wasm O2")
                    }
                    ti := Cast[int](inst.imm)
                    if ti >= m.types.Len() {
                        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call_indirect type idx out of bounds")
                    }
                    cft := &m.types[ti]
                    cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                    if cabi.param_overflow_slots > max_call_ovf {
                        max_call_ovf = cabi.param_overflow_slots
                    }
                }
            } else {
                match inst.op {
                    .I32DivS | .I32DivU | .I32RemS | .I32RemU |
                        .I64DivS | .I64DivU | .I64RemS | .I64RemU |
                        .I32MulHiU | .I32MulHiS | .I64MulHiU | .I64MulHiS {
                        clobbers.Push(ClobberPoint(
                            pt: pt,
                            gpr_mask: GprBit(masm_x64.Gpr.Rax) | GprBit(masm_x64.Gpr.Rdx),
                            inclusive: false,
                        )) else { fail OomErr() }
                    }
                    .I32Shl | .I32ShrS | .I32ShrU | .I64Shl | .I64ShrS | .I64ShrU {
                        args := f.InstArgs(id)
                        if !has_bmi2 && args.Len() == 2 && !O2IsConstInt(f, args[1]) {
                            clobbers.Push(ClobberPoint(pt: pt, gpr_mask: GprBit(masm_x64.Gpr.Rcx), inclusive: false)) else { fail OomErr() }
                        }
                    }
                    .I32Rotl | .I32Rotr | .I64Rotl | .I64Rotr {
                        args := f.InstArgs(id)
                        if args.Len() == 2 && !O2IsConstInt(f, args[1]) {
                            clobbers.Push(ClobberPoint(pt: pt, gpr_mask: GprBit(masm_x64.Gpr.Rcx), inclusive: false)) else { fail OomErr() }
                        }
                    }
                    _ {}
                }
            }
            pt +%= 2
            id = inst.next
        }

        block_term_pt[bi] = pt
        block_end_pt[bi] = pt +% 1
        match f.blocks[bi].term {
            .Jump(target: _, args_off: _, args_len) {
                if args_len >= 2 { uses_full_scratch = true }
            }
            .BrIf(cond: _, then_blk: _, then_args_off: _, then_args_len, else_blk: _, else_args_off: _, else_args_len) {
                if then_args_len >= 2 || else_args_len >= 2 { uses_full_scratch = true }
            }
            .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk: _, then_args_off: _, then_args_len, else_blk: _, else_args_off: _, else_args_len) {
                if then_args_len >= 2 || else_args_len >= 2 { uses_full_scratch = true }
            }
            .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk: _, then_args_off: _, then_args_len, else_blk: _, else_args_off: _, else_args_len) {
                if then_args_len >= 2 || else_args_len >= 2 { uses_full_scratch = true }
            }
            .BrTable(index: _, jt_id) {
                if Cast[int](jt_id) < f.jump_tables.Len() {
                    if f.jump_tables[Cast[int](jt_id)].default_entry.args_len >= 2 {
                        uses_full_scratch = true
                    }
                    entries := f.JumpTableEntries(jt_id)
                    for k in 0..entries.Len() {
                        if entries[k].args_len >= 2 { uses_full_scratch = true }
                    }
                }
                if Cast[int](jt_id) < f.jump_tables.Len() && f.jump_tables[Cast[int](jt_id)].entries_len > 0 {
                    // Reserve `R10` as jump-table base across `BrTable`'s dispatch point so `Enc.Switch` never clobbers a live value.
                    clobbers.Push(ClobberPoint(pt: pt, gpr_mask: GprBit(masm_x64.Gpr.R10), inclusive: true)) else { fail OomErr() }
                }
            }
            .ReturnCall(func_idx, args_off: _, args_len: _) {
                has_any_call = true
                if func_idx != f.func_idx {
                    has_non_self_call = true
                }
                if func_idx < m.num_imported_funcs {
                    has_cross_instance_or_indirect = true
                }
                cft := m.FuncTypeOf(func_idx) else {
                    fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "return_call func idx out of bounds")
                }
                cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                if cabi.param_overflow_slots > fn_abi.param_overflow_slots {
                    has_calls = true
                    if cabi.param_overflow_slots > max_call_ovf {
                        max_call_ovf = cabi.param_overflow_slots
                    }
                }
            }
            .ReturnCallIndirect(type_idx, table_idx, callee: _, args_off: _, args_len: _) {
                has_any_call = true
                has_non_self_call = true
                has_cross_instance_or_indirect = true
                if table_idx != 0 {
                    fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-table return_call_indirect (table_idx > 0) not yet supported in Helios-Wasm O2")
                }
                if Cast[int](type_idx) >= m.types.Len() {
                    fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "return_call_indirect type idx out of bounds")
                }
                cft := &m.types[Cast[int](type_idx)]
                cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                if cabi.param_overflow_slots > fn_abi.param_overflow_slots {
                    has_calls = true
                    if cabi.param_overflow_slots > max_call_ovf {
                        max_call_ovf = cabi.param_overflow_slots
                    }
                }
            }
            _ {}
        }
        pt +%= 2
    }

    // 2. Backward iterative bitset liveness (`live_in` = live BEFORE block params; `live_out` = live at block exit).
    words := if nv == 0 { 1 } else { (nv + 63) / 64 }
    var live_in := a.Slice[u64](nb * words) else { fail OomErr() }
    var live_out := a.Slice[u64](nb * words) else { fail OomErr() }
    var cur_live := a.Slice[u64](words) else { fail OomErr() }

    if nv > 0 {
        var changed := true
        for changed {
            changed = false
            var ri := n_rpo - 1
            for ri >= 0 {
                b := f.rpo_order[ri]
                bi := Cast[int](b)
                out_base := bi * words
                in_base := bi * words

                for w in 0..words {
                    live_out[out_base + w] = 0
                }
                match f.blocks[bi].term {
                    .None | .Trap(trap_kind: _) {}
                    .Jump(target, args_off, args_len) {
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, target, args_off, args_len)
                    }
                    .BrIf(cond: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, then_blk, then_args_off, then_args_len)
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, else_blk, else_args_off, else_args_len)
                    }
                    .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, then_blk, then_args_off, then_args_len)
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, else_blk, else_args_off, else_args_len)
                    }
                    .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, then_blk, then_args_off, then_args_len)
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, else_blk, else_args_off, else_args_len)
                    }
                    .BrTable(index: _, jt_id) {
                        entries := f.JumpTableEntries(jt_id)
                        for k in 0..entries.Len() {
                            e := entries[k]
                            AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, e.target, e.args_off, e.args_len)
                        }
                        de := f.jump_tables[Cast[int](jt_id)].default_entry
                        AccumEdgeLiveOut(f, live_out, out_base, live_in[..], words, de.target, de.args_off, de.args_len)
                    }
                    .Return(vals_off: _, vals_len: _) {}
                    .ReturnCall(func_idx: _, args_off: _, args_len: _) {}
                    .ReturnCallIndirect(type_idx: _, table_idx: _, callee: _, args_off: _, args_len: _) {}
                }

                for w in 0..words {
                    cur_live[w] = live_out[out_base + w]
                }
                match f.blocks[bi].term {
                    .BrIf(cond, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
                        if cond != wasm_ir.NoVal { BitSet(cur_live, 0, cond) }
                    }
                    .BrCmpI32(cc: _, lhs, rhs, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
                        if lhs != wasm_ir.NoVal { BitSet(cur_live, 0, lhs) }
                        if rhs != wasm_ir.NoVal { BitSet(cur_live, 0, rhs) }
                    }
                    .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
                        if lhs != wasm_ir.NoVal { BitSet(cur_live, 0, lhs) }
                        if rhs != wasm_ir.NoVal { BitSet(cur_live, 0, rhs) }
                    }
                    .BrTable(index, jt_id: _) {
                        if index != wasm_ir.NoVal { BitSet(cur_live, 0, index) }
                    }
                    .Return(vals_off, vals_len) {
                        rv := f.ArgSlice(vals_off, vals_len)
                        for k in 0..rv.Len() { BitSet(cur_live, 0, rv[k]) }
                    }
                    .ReturnCall(func_idx: _, args_off, args_len) {
                        ca := f.ArgSlice(args_off, args_len)
                        for k in 0..ca.Len() { BitSet(cur_live, 0, ca[k]) }
                    }
                    .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                        if callee != wasm_ir.NoVal { BitSet(cur_live, 0, callee) }
                        ca := f.ArgSlice(args_off, args_len)
                        for k in 0..ca.Len() { BitSet(cur_live, 0, ca[k]) }
                    }
                    _ {}
                }

                var id := f.blocks[bi].last_inst
                for id != wasm_ir.NoInst {
                    inst := &f.insts[Cast[int](id)]
                    rc := f.InstResultCount(id)
                    for rk in 0..rc {
                        rv := f.InstResultAt(id, rk)
                        if rv != wasm_ir.NoVal {
                            BitClear(cur_live, 0, rv)
                        }
                    }
                    args := f.InstArgs(id)
                    for ak in 0..args.Len() {
                        av := args[ak]
                        if av != wasm_ir.NoVal {
                            BitSet(cur_live, 0, av)
                        }
                    }
                    id = inst.prev
                }

                bparams := f.BlockParams(b)
                for pk in 0..bparams.Len() {
                    BitClear(cur_live, 0, bparams[pk])
                }

                if BitUnionInto(live_in, in_base, cur_live[..], 0, words) {
                    changed = true
                }
                ri -= 1
            }
        }
    }

    // 3. Build exact live intervals, loop-depth weights, and preference/coalescing hints.
    var iv_start := a.Slice[u32](nv) else { fail OomErr() }
    var iv_end := a.Slice[u32](nv) else { fail OomErr() }
    var weights := a.Slice[u64](nv) else { fail OomErr() }
    var has_use := a.Slice[u8](nv) else { fail OomErr() }
    var has_def := a.Slice[u8](nv) else { fail OomErr() }
    var gpr_hint_set := a.Slice[u8](nv) else { fail OomErr() }
    var gpr_hints := a.Slice[masm_x64.Gpr](nv) else { fail OomErr() }
    var xmm_hint_set := a.Slice[u8](nv) else { fail OomErr() }
    var xmm_hints := a.Slice[masm_x64.Xmm](nv) else { fail OomErr() }
    var copy_hints := a.Slice[wasm_ir.ValId](nv) else { fail OomErr() }
    var copy_hint_pri := a.Slice[u8](nv) else { fail OomErr() }

    for vi in 0..nv {
        iv_start[vi] = 0xFFFF_FFFF
        iv_end[vi] = 0
        copy_hints[vi] = wasm_ir.NoVal
    }

    entry_params := f.BlockParams(wasm_ir.EntryBlock)
    for k in 0..entry_params.Len() {
        if k < fn_abi.params.Len() {
            vi := Cast[int](entry_params[k])
            pl := fn_abi.params[k]
            if pl.kind == AbiLocKind.Gpr {
                gpr_hint_set[vi] = 1
                gpr_hints[vi] = pl.gpr
            } else if pl.kind == AbiLocKind.Xmm {
                xmm_hint_set[vi] = 1
                xmm_hints[vi] = pl.xmm
            }
        }
    }

    for ri in 0..n_rpo {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        b_start := block_start_pt[bi]
        b_term := block_term_pt[bi]
        b_end := block_end_pt[bi]
        w_mult := LoopWeight(f.blocks[bi].loop_depth)

        in_base := bi * words
        out_base := bi * words
        for w in 0..words {
            var bits_in := live_in[in_base + w]
            for bits_in != 0 {
                tz := TrailingZeros64(bits_in)
                vi := (w << 6) + tz
                if vi < nv {
                    ExtendRange(iv_start, iv_end, Trunc[wasm_ir.ValId](vi), b_start)
                }
                bits_in = bits_in & (bits_in -% 1)
            }
            var bits_out := live_out[out_base + w]
            for bits_out != 0 {
                tz := TrailingZeros64(bits_out)
                vi := (w << 6) + tz
                if vi < nv {
                    ExtendRange(iv_start, iv_end, Trunc[wasm_ir.ValId](vi), b_end)
                }
                bits_out = bits_out & (bits_out -% 1)
            }
        }

        bparams := f.BlockParams(b)
        for pk in 0..bparams.Len() {
            pv := bparams[pk]
            pvi := Cast[int](pv)
            has_def[pvi] = 1
            weights[pvi] +%= w_mult
            ExtendRange(iv_start, iv_end, pv, b_start)
        }

        var id := f.blocks[bi].first_inst
        for id != wasm_ir.NoInst {
            ii := Cast[int](id)
            inst := &f.insts[ii]
            ipt := inst_pt[ii]
            args := f.InstArgs(id)
            for ak in 0..args.Len() {
                RecordUse(iv_start, iv_end, weights, has_use, args[ak], ipt, w_mult)
            }
            rc := f.InstResultCount(id)
            for rk in 0..rc {
                rv := f.InstResultAt(id, rk)
                if rv != wasm_ir.NoVal {
                    rvi := Cast[int](rv)
                    has_def[rvi] = 1
                    weights[rvi] +%= w_mult
                    ExtendRange(iv_start, iv_end, rv, ipt +% 1)
                }
            }
            match inst.op {
                .I32DivS | .I32DivU | .I64DivS | .I64DivU {
                    if args.Len() == 2 { SetGprHintIfUnset(gpr_hint_set, gpr_hints, args[0], masm_x64.Gpr.Rax) }
                    if inst.result != wasm_ir.NoVal { SetGprHintIfUnset(gpr_hint_set, gpr_hints, inst.result, masm_x64.Gpr.Rax) }
                }
                .I32RemS | .I32RemU | .I64RemS | .I64RemU | .I32MulHiU | .I32MulHiS | .I64MulHiU | .I64MulHiS {
                    if args.Len() == 2 { SetGprHintIfUnset(gpr_hint_set, gpr_hints, args[0], masm_x64.Gpr.Rax) }
                    if inst.result != wasm_ir.NoVal { SetGprHintIfUnset(gpr_hint_set, gpr_hints, inst.result, masm_x64.Gpr.Rdx) }
                }
                .I32Shl | .I32ShrS | .I32ShrU | .I64Shl | .I64ShrS | .I64ShrU {
                    if !has_bmi2 && args.Len() == 2 && !O2IsConstInt(f, args[1]) {
                        SetGprHintIfUnset(gpr_hint_set, gpr_hints, args[1], masm_x64.Gpr.Rcx)
                    }
                }
                .I32Rotl | .I32Rotr | .I64Rotl | .I64Rotr {
                    if args.Len() == 2 && !O2IsConstInt(f, args[1]) {
                        SetGprHintIfUnset(gpr_hint_set, gpr_hints, args[1], masm_x64.Gpr.Rcx)
                    }
                }
                .I32Add | .I32Sub | .I32And | .I32Or | .I32Xor | .I32Mul |
                    .I64Add | .I64Sub | .I64And | .I64Or | .I64Xor | .I64Mul {
                    if args.Len() == 2 && inst.result != wasm_ir.NoVal && !O2IsConstInt(f, args[0]) {
                        rvi := Cast[int](inst.result)
                        if copy_hint_pri[rvi] == 0 {
                            copy_hints[rvi] = args[0]
                            copy_hint_pri[rvi] = 1
                        }
                    }
                }
                .Select {
                    if args.Len() == 3 && inst.result != wasm_ir.NoVal {
                        rvi := Cast[int](inst.result)
                        tv := args[1]
                        fv := args[2]
                        if copy_hint_pri[rvi] == 0 && tv != wasm_ir.NoVal && fv != wasm_ir.NoVal &&
                            Cast[int](tv) < nv && Cast[int](fv) < nv {
                            t_const := O2IsConstInt(f, tv)
                            f_const := O2IsConstInt(f, fv)
                            var hint := wasm_ir.NoVal
                            if !t_const && f_const {
                                hint = tv
                            } else if t_const && !f_const {
                                hint = fv
                            } else if !t_const && !f_const {
                                // Prefer the older/accumulator operand (e.g., `cnt` over `cnt + 1`) so
                                // `cnt = select(cond, cnt, cnt + 1)` keeps `cnt` in the same register with zero moves.
                                hint = if iv_start[Cast[int](tv)] <= iv_start[Cast[int](fv)] { tv } else { fv }
                            }
                            if hint != wasm_ir.NoVal {
                                copy_hints[rvi] = hint
                                copy_hint_pri[rvi] = 1
                            }
                        }
                    }
                }
                .Call {
                    if cft := m.FuncTypeOf(Trunc[u32](inst.imm)) {
                        cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                        ApplyCallHints(f, id, args, &cabi, 0, gpr_hint_set, gpr_hints, xmm_hint_set, xmm_hints)
                    }
                }
                .CallIndirect {
                    ti := Cast[int](inst.imm)
                    if ti < m.types.Len() {
                        cft := &m.types[ti]
                        cabi := ComputeFuncAbi(a, cft.params.Items(), cft.results.Items()) else { fail OomErr() }
                        ApplyCallHints(f, id, args, &cabi, 1, gpr_hint_set, gpr_hints, xmm_hint_set, xmm_hints)
                    }
                }
                _ {}
            }
            id = inst.next
        }

        match f.blocks[bi].term {
            .None | .Trap(trap_kind: _) {}
            .Jump(target, args_off, args_len) {
                RecordEdgeUsesAndHints(f, b, target, args_off, args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
            }
            .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RecordUse(iv_start, iv_end, weights, has_use, cond, b_term, w_mult)
                RecordEdgeUsesAndHints(f, b, then_blk, then_args_off, then_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
                RecordEdgeUsesAndHints(f, b, else_blk, else_args_off, else_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
            }
            .BrCmpI32(cc: _, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RecordUse(iv_start, iv_end, weights, has_use, lhs, b_term, w_mult)
                RecordUse(iv_start, iv_end, weights, has_use, rhs, b_term, w_mult)
                RecordEdgeUsesAndHints(f, b, then_blk, then_args_off, then_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
                RecordEdgeUsesAndHints(f, b, else_blk, else_args_off, else_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
            }
            .BrCmpI64(cc: _, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RecordUse(iv_start, iv_end, weights, has_use, lhs, b_term, w_mult)
                RecordUse(iv_start, iv_end, weights, has_use, rhs, b_term, w_mult)
                RecordEdgeUsesAndHints(f, b, then_blk, then_args_off, then_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
                RecordEdgeUsesAndHints(f, b, else_blk, else_args_off, else_args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
            }
            .BrTable(index, jt_id) {
                RecordUse(iv_start, iv_end, weights, has_use, index, b_term, w_mult)
                entries := f.JumpTableEntries(jt_id)
                for k in 0..entries.Len() {
                    e := entries[k]
                    RecordEdgeUsesAndHints(f, b, e.target, e.args_off, e.args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
                }
                de := f.jump_tables[Cast[int](jt_id)].default_entry
                RecordEdgeUsesAndHints(f, b, de.target, de.args_off, de.args_len, b_term, w_mult, block_start_pt[..], iv_start, iv_end, weights, has_use, copy_hints, copy_hint_pri)
            }
            .Return(vals_off, vals_len) {
                rvals := f.ArgSlice(vals_off, vals_len)
                for k in 0..rvals.Len() {
                    rv := rvals[k]
                    RecordUse(iv_start, iv_end, weights, has_use, rv, b_term, w_mult)
                    if k < fn_abi.results.Len() {
                        rl := fn_abi.results[k]
                        if rl.kind == AbiLocKind.Gpr {
                            SetGprHintIfUnset(gpr_hint_set, gpr_hints, rv, rl.gpr)
                        } else if rl.kind == AbiLocKind.Xmm {
                            SetXmmHintIfUnset(xmm_hint_set, xmm_hints, rv, rl.xmm)
                        }
                    }
                }
            }
            .ReturnCall(func_idx: _, args_off, args_len) {
                cargs := f.ArgSlice(args_off, args_len)
                for k in 0..cargs.Len() {
                    RecordUse(iv_start, iv_end, weights, has_use, cargs[k], b_term, w_mult)
                }
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                RecordUse(iv_start, iv_end, weights, has_use, callee, b_term, w_mult)
                cargs := f.ArgSlice(args_off, args_len)
                for k in 0..cargs.Len() {
                    RecordUse(iv_start, iv_end, weights, has_use, cargs[k], b_term, w_mult)
                }
            }
        }
    }

    // 4. Identify pure foldable constants (`ImmFolded`), then collect live intervals, call-crossings,
    // `LoadMemBase(0)` pinning, and fixed-register clobber masks.
    imm_folded := try ComputeImmFoldable(a, f, has_use[..])
    var intervals := List[O2Interval].New(a)
    for vi in 0..nv {
        if has_def[vi] == 0 || has_use[vi] == 0 || iv_start[vi] == 0xFFFF_FFFF {
            continue
        }
        if imm_folded[vi] != 0 {
            continue
        }
        v := Trunc[wasm_ir.ValId](vi)
        st := iv_start[vi]
        en := iv_end[vi]
        ty := f.values[vi].ty
        crosses := CrossesAnyCall(call_pts.Items(), st, en)
        var pinned_mem0 := false
        di := f.values[vi].def_inst
        if di != wasm_ir.NoInst && f.insts[Cast[int](di)].op == wasm_ir.IrOp.LoadMemBase &&
            f.insts[Cast[int](di)].imm == 0 {
            pinned_mem0 = true
        }
        var forb: u16 = 0
        if !O2IsXmmType(ty) && !pinned_mem0 && !crosses {
            forb = ComputeForbiddenGprs(clobbers.Items(), st, en)
        }
        intervals.Push(O2Interval(
            val: v,
            ty: ty,
            start: st,
            end: en,
            weight: weights[vi],
            crosses_call: crosses,
            is_pinned_mem0: pinned_mem0,
            has_gpr_hint: gpr_hint_set[vi] != 0,
            gpr_hint: gpr_hints[vi],
            has_xmm_hint: xmm_hint_set[vi] != 0,
            xmm_hint: xmm_hints[vi],
            copy_hint: copy_hints[vi],
            forbidden_gpr_mask: forb,
        )) else { fail OomErr() }
    }

    is_pure_leaf := !has_any_call
    only_self_calls := !has_non_self_call
    allow_rbx := m.TotalMemories() == 0 && (is_pure_leaf ||
        (!has_helper_calls && (only_self_calls || (!has_cross_instance_or_indirect && m.num_imported_funcs == 0 && m.TotalTables() == 0))))

    return O2LivenessResult(
        intervals: intervals,
        imm_folded: imm_folded,
        has_calls: has_calls,
        has_helper_calls: has_helper_calls,
        is_pure_leaf: is_pure_leaf,
        allow_rbx: allow_rbx,
        uses_full_scratch: uses_full_scratch,
        max_call_overflow_slots: max_call_ovf,
        block_start_pt: block_start_pt[..],
        block_end_pt: block_end_pt[..],
    )
}
