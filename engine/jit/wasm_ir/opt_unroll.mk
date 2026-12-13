// Exact 2x Loop Unrolling (`opt_unroll.mk`) for small single-block self-loops (`L -> L / exit`)
// and simple two-block top-tested loops (`H -> exit / B`, `B -> Jump(H)`).
// Preserves 100% exact Wasm Core 2.0 + SIMD128 semantics, odd/even trip counts, early traps,
// and strict SSA dominance with zero trip-count proof required:
//   - Only unrolls when zero loop-defined SSA values are used directly outside the loop
//     (every live-out value flows explicitly through `exit_blk`'s block parameters).
//   - Eliminates backedge swap copies (e.g. `fib_iter` `a, b = b, a + b` becomes in-place `a += b; b += a`)
//     and halves loop-branch and shift-copy overhead on tight kernels (`sieve`, `sha256_mix`, `simd_dot`).
// 100% pure safe Mk (zero unsafe).

const MaxUnrollLoopInsts: u32 = 64
const MaxUnroll4xLoopInsts: u32 = 12
const MaxUnroll4xPureLoopInsts: u32 = 44
const MaxUnrollFuncInsts: u32 = 360

const CondTermBrIf: u8 = 0
const CondTermBrCmpI32: u8 = 1
const CondTermBrCmpI64: u8 = 2

struct CondTermInfo {
    kind: u8
    cc: u8
    lhs: ValId
    rhs: ValId
    then_blk: BlockId
    then_off: u32
    then_len: u16
    else_blk: BlockId
    else_off: u32
    else_len: u16
}

ExtractCondTerm(term: Term): ?CondTermInfo {
    return match term {
        .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            some(CondTermInfo(
                kind: CondTermBrIf,
                cc: 0,
                lhs: cond,
                rhs: NoVal,
                then_blk: then_blk,
                then_off: then_args_off,
                then_len: then_args_len,
                else_blk: else_blk,
                else_off: else_args_off,
                else_len: else_args_len,
            ))
        }
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            some(CondTermInfo(
                kind: CondTermBrCmpI32,
                cc: cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: then_blk,
                then_off: then_args_off,
                then_len: then_args_len,
                else_blk: else_blk,
                else_off: else_args_off,
                else_len: else_args_len,
            ))
        }
        .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            some(CondTermInfo(
                kind: CondTermBrCmpI64,
                cc: cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: then_blk,
                then_off: then_args_off,
                then_len: then_args_len,
                else_blk: else_blk,
                else_off: else_args_off,
                else_len: else_args_len,
            ))
        }
        _ { none }
    }
}

BuildCondTerm(
    info: CondTermInfo,
    lhs: ValId,
    rhs: ValId,
    then_blk: BlockId,
    then_off: u32,
    then_len: u16,
    else_blk: BlockId,
    else_off: u32,
    else_len: u16,
): Term {
    return match info.kind {
        CondTermBrIf {
            Term.BrIf(
                cond: lhs,
                then_blk: then_blk,
                then_args_off: then_off,
                then_args_len: then_len,
                else_blk: else_blk,
                else_args_off: else_off,
                else_args_len: else_len,
            )
        }
        CondTermBrCmpI32 {
            Term.BrCmpI32(
                cc: info.cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: then_blk,
                then_args_off: then_off,
                then_args_len: then_len,
                else_blk: else_blk,
                else_args_off: else_off,
                else_args_len: else_len,
            )
        }
        _ {
            Term.BrCmpI64(
                cc: info.cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: then_blk,
                then_args_off: then_off,
                then_args_len: then_len,
                else_blk: else_blk,
                else_args_off: else_off,
                else_args_len: else_len,
            )
        }
    }
}

// Rejects calls, memory.grow, and runtime-helper ops inside unroll candidates.
LoopOpDisallowsUnroll(op: IrOp): bool {
    return match op {
        .Call | .CallIndirect |
            .MemoryGrow | .MemoryCopy | .MemoryFill | .MemoryInit | .DataDrop |
            .TableGet | .TableSet | .TableSize | .TableGrow | .TableFill | .TableCopy | .TableInit | .ElemDrop |
            .RefFunc { true }
        _ { false }
    }
}

BlockHasDisallowedUnrollOp(f: &Func, b: BlockId): bool {
    var id := f.blocks[Cast[int](b)].first_inst
    for id != NoInst {
        inst := &f.insts[Cast[int](id)]
        if (inst.flags & InstFlagDead) == 0 && LoopOpDisallowsUnroll(inst.op) {
            return true
        }
        id = inst.next
    }
    return false
}

// Marks every SSA value defined in `b` (block parameters and instruction results).
MarkBlockDefinedVals(f: &Func, b: BlockId, mark: mut []u8) {
    bparams := f.BlockParams(b)
    for k in 0..bparams.Len() {
        pv := bparams[k]
        if pv != NoVal && Cast[int](pv) < mark.Len() {
            mark[Cast[int](pv)] = 1
        }
    }
    var id := f.blocks[Cast[int](b)].first_inst
    for id != NoInst {
        inst := &f.insts[Cast[int](id)]
        if (inst.flags & InstFlagDead) == 0 {
            rc := f.InstResultCount(id)
            for rk in 0..rc {
                rv := f.InstResultAt(id, rk)
                if rv != NoVal && Cast[int](rv) < mark.Len() {
                    mark[Cast[int](rv)] = 1
                }
            }
        }
        id = inst.next
    }
}

ValIsMarked(v: ValId, mark: []u8): bool {
    return v != NoVal && Cast[int](v) < mark.Len() && mark[Cast[int](v)] != 0
}

// Collects all unique marked values (`mark[v] != 0`) used in any live block outside `{b0, b1}`,
// verifying that every outside use is dominated by single-predecessor `exit_blk` (LCSSA safety).
// Returns `false` if any outside use cannot be promoted into an `exit_blk` block parameter.
CollectOutsideMarkedUses(
    f: &Func,
    b0: BlockId,
    b1: BlockId,
    exit_blk: BlockId,
    mark: []u8,
    out_idx: mut []i32,
    live_out_vals: mut List[ValId],
): WasmIrError!bool {
    exit_ok := exit_blk != EntryBlock && exit_blk != b0 && exit_blk != b1 &&
        !f.blocks[Cast[int](exit_blk)].dead && f.blocks[Cast[int](exit_blk)].preds_len == 1
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        cur := Trunc[BlockId](bi)
        if cur == b0 || cur == b1 {
            continue
        }
        var cur_uses_marked := false
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 {
                args := f.InstArgs(id)
                for ak in 0..args.Len() {
                    av := args[ak]
                    if ValIsMarked(av, mark) {
                        cur_uses_marked = true
                        try RecordLiveOutVal(av, out_idx, live_out_vals)
                    }
                }
            }
            id = inst.next
        }
        match f.blocks[bi].term {
            .None | .Trap(trap_kind: _) {}
            .Jump(target: _, args_off, args_len) {
                if try ScanSpanMarked(f, args_off, args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .BrIf(cond, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                if ValIsMarked(cond, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(cond, out_idx, live_out_vals)
                }
                if try ScanSpanMarked(f, then_args_off, then_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
                if try ScanSpanMarked(f, else_args_off, else_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .BrCmpI32(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                if ValIsMarked(lhs, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(lhs, out_idx, live_out_vals)
                }
                if ValIsMarked(rhs, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(rhs, out_idx, live_out_vals)
                }
                if try ScanSpanMarked(f, then_args_off, then_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
                if try ScanSpanMarked(f, else_args_off, else_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                if ValIsMarked(lhs, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(lhs, out_idx, live_out_vals)
                }
                if ValIsMarked(rhs, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(rhs, out_idx, live_out_vals)
                }
                if try ScanSpanMarked(f, then_args_off, then_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
                if try ScanSpanMarked(f, else_args_off, else_args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .BrTable(index, jt_id) {
                if ValIsMarked(index, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(index, out_idx, live_out_vals)
                }
                if Cast[int](jt_id) < f.jump_tables.Len() {
                    entries := f.JumpTableEntries(jt_id)
                    for k in 0..entries.Len() {
                        if try ScanSpanMarked(f, entries[k].args_off, entries[k].args_len, mark, out_idx, live_out_vals) {
                            cur_uses_marked = true
                        }
                    }
                    de := f.jump_tables[Cast[int](jt_id)].default_entry
                    if try ScanSpanMarked(f, de.args_off, de.args_len, mark, out_idx, live_out_vals) {
                        cur_uses_marked = true
                    }
                }
            }
            .Return(vals_off, vals_len) {
                if try ScanSpanMarked(f, vals_off, vals_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .ReturnCall(func_idx: _, args_off, args_len) {
                if try ScanSpanMarked(f, args_off, args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                if ValIsMarked(callee, mark) {
                    cur_uses_marked = true
                    try RecordLiveOutVal(callee, out_idx, live_out_vals)
                }
                if try ScanSpanMarked(f, args_off, args_len, mark, out_idx, live_out_vals) { cur_uses_marked = true }
            }
        }
        if cur_uses_marked && (!exit_ok || !f.Dominates(exit_blk, cur)) {
            return false
        }
    }
    return true
}

RecordLiveOutVal(v: ValId, out_idx: mut []i32, live_out_vals: mut List[ValId]): WasmIrError!void {
    vi := Cast[int](v)
    if out_idx[vi] < 0 {
        out_idx[vi] = Trunc[i32](live_out_vals.Len())
        live_out_vals.Push(v) else { fail WasmIrError.Oom() }
    }
}

ScanSpanMarked(
    f: &Func,
    off: u32,
    len: u16,
    mark: []u8,
    out_idx: mut []i32,
    live_out_vals: mut List[ValId],
): WasmIrError!bool {
    var hit := false
    args := f.ArgSlice(off, len)
    for k in 0..args.Len() {
        av := args[k]
        if ValIsMarked(av, mark) {
            hit = true
            try RecordLiveOutVal(av, out_idx, live_out_vals)
        }
    }
    return hit
}

ReplaceOutsideVal(v: ValId, out_idx: []i32, live_out_params: []ValId): ValId {
    if v == NoVal || Cast[int](v) >= out_idx.Len() {
        return v
    }
    idx := out_idx[Cast[int](v)]
    if idx < 0 {
        return v
    }
    return live_out_params[Cast[int](idx)]
}

RewriteOutsideSpan(f: mut Func, off: u32, len: u16, out_idx: []i32, live_out_params: []ValId) {
    base := Cast[int](off)
    for k in 0..Cast[int](len) {
        old_v := f.args_pool[base + k]
        nv := ReplaceOutsideVal(old_v, out_idx, live_out_params)
        if nv != old_v {
            f.args_pool[base + k] = nv
        }
    }
}

// Promotes every value in `live_out_vals` into a fresh `exit_blk` block parameter and rewrites
// all uses outside `{b0, b1}` to read those parameters. Returns the extended exit-edge arg span.
PromoteLiveOutsToExitParams(
    a: &Arena,
    f: mut Func,
    b0: BlockId,
    b1: BlockId,
    exit_blk: BlockId,
    old_exit_off: u32,
    old_exit_len: u16,
    out_idx: []i32,
    live_out_vals: []ValId,
): WasmIrError!(off: u32, len: u16) {
    if live_out_vals.Len() == 0 {
        return (off: old_exit_off, len: old_exit_len)
    }
    var live_out_params := List[ValId].New(a)
    for k in 0..live_out_vals.Len() {
        v := live_out_vals[k]
        pv := try f.AddBlockParam(exit_blk, f.ValType(v))
        live_out_params.Push(pv) else { fail WasmIrError.Oom() }
    }
    p_slice := live_out_params.Items()
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        cur := Trunc[BlockId](bi)
        if cur == b0 || cur == b1 {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            ii := Cast[int](id)
            aoff := Cast[int](f.insts[ii].args_off)
            alen := Cast[int](f.insts[ii].args_len)
            next_id := f.insts[ii].next
            if (f.insts[ii].flags & InstFlagDead) == 0 {
                for ak in 0..alen {
                    ov := f.args_pool[aoff + ak]
                    nv := ReplaceOutsideVal(ov, out_idx, p_slice)
                    if nv != ov {
                        f.args_pool[aoff + ak] = nv
                    }
                }
            }
            id = next_id
        }
        f.blocks[bi].term = match f.blocks[bi].term {
            .None { Term.None }
            .Trap(trap_kind) { Term.Trap(trap_kind: trap_kind) }
            .Jump(target, args_off, args_len) {
                RewriteOutsideSpan(f, args_off, args_len, out_idx, p_slice)
                Term.Jump(target: target, args_off: args_off, args_len: args_len)
            }
            .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RewriteOutsideSpan(f, then_args_off, then_args_len, out_idx, p_slice)
                RewriteOutsideSpan(f, else_args_off, else_args_len, out_idx, p_slice)
                Term.BrIf(
                    cond: ReplaceOutsideVal(cond, out_idx, p_slice),
                    then_blk: then_blk,
                    then_args_off: then_args_off,
                    then_args_len: then_args_len,
                    else_blk: else_blk,
                    else_args_off: else_args_off,
                    else_args_len: else_args_len,
                )
            }
            .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RewriteOutsideSpan(f, then_args_off, then_args_len, out_idx, p_slice)
                RewriteOutsideSpan(f, else_args_off, else_args_len, out_idx, p_slice)
                Term.BrCmpI32(
                    cc: cc,
                    lhs: ReplaceOutsideVal(lhs, out_idx, p_slice),
                    rhs: ReplaceOutsideVal(rhs, out_idx, p_slice),
                    then_blk: then_blk,
                    then_args_off: then_args_off,
                    then_args_len: then_args_len,
                    else_blk: else_blk,
                    else_args_off: else_args_off,
                    else_args_len: else_args_len,
                )
            }
            .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                RewriteOutsideSpan(f, then_args_off, then_args_len, out_idx, p_slice)
                RewriteOutsideSpan(f, else_args_off, else_args_len, out_idx, p_slice)
                Term.BrCmpI64(
                    cc: cc,
                    lhs: ReplaceOutsideVal(lhs, out_idx, p_slice),
                    rhs: ReplaceOutsideVal(rhs, out_idx, p_slice),
                    then_blk: then_blk,
                    then_args_off: then_args_off,
                    then_args_len: then_args_len,
                    else_blk: else_blk,
                    else_args_off: else_args_off,
                    else_args_len: else_args_len,
                )
            }
            .BrTable(index, jt_id) {
                if Cast[int](jt_id) < f.jump_tables.Len() {
                    off := Cast[int](f.jump_tables[Cast[int](jt_id)].entries_off)
                    cnt := Cast[int](f.jump_tables[Cast[int](jt_id)].entries_len)
                    for k in 0..cnt {
                        e := f.jt_entries[off + k]
                        RewriteOutsideSpan(f, e.args_off, e.args_len, out_idx, p_slice)
                    }
                    de := f.jump_tables[Cast[int](jt_id)].default_entry
                    RewriteOutsideSpan(f, de.args_off, de.args_len, out_idx, p_slice)
                }
                Term.BrTable(index: ReplaceOutsideVal(index, out_idx, p_slice), jt_id: jt_id)
            }
            .Return(vals_off, vals_len) {
                RewriteOutsideSpan(f, vals_off, vals_len, out_idx, p_slice)
                Term.Return(vals_off: vals_off, vals_len: vals_len)
            }
            .ReturnCall(func_idx, args_off, args_len) {
                RewriteOutsideSpan(f, args_off, args_len, out_idx, p_slice)
                Term.ReturnCall(func_idx: func_idx, args_off: args_off, args_len: args_len)
            }
            .ReturnCallIndirect(type_idx, table_idx, callee, args_off, args_len) {
                RewriteOutsideSpan(f, args_off, args_len, out_idx, p_slice)
                Term.ReturnCallIndirect(
                    type_idx: type_idx,
                    table_idx: table_idx,
                    callee: ReplaceOutsideVal(callee, out_idx, p_slice),
                    args_off: args_off,
                    args_len: args_len,
                )
            }
        }
    }
    var new_exit := List[ValId].New(a)
    base := Cast[int](old_exit_off)
    for k in 0..Cast[int](old_exit_len) {
        new_exit.Push(f.args_pool[base + k]) else { fail WasmIrError.Oom() }
    }
    for k in 0..live_out_vals.Len() {
        new_exit.Push(live_out_vals[k]) else { fail WasmIrError.Oom() }
    }
    return try f.PushArgs(new_exit.Items())
}

MapUnrollVal(val_map: []ValId, v: ValId): ValId {
    if v == NoVal || Cast[int](v) >= val_map.Len() {
        return v
    }
    return val_map[Cast[int](v)]
}

MapUnrollArgSpan(
    f: mut Func,
    val_map: []ValId,
    off: u32,
    len: u16,
    scratch: mut List[ValId],
): WasmIrError!(off: u32, len: u16) {
    scratch.Clear()
    base := Cast[int](off)
    for k in 0..Cast[int](len) {
        mv := MapUnrollVal(val_map, f.args_pool[base + k])
        scratch.Push(mv) else { fail WasmIrError.Oom() }
    }
    return try f.PushArgs(scratch.Items())
}

// Clones every live instruction of `src_blk` into `dst_blk`, updating `val_map[old_res] = new_res`.
CloneLoopBlockInsts(
    f: mut Func,
    src_blk: BlockId,
    dst_blk: BlockId,
    val_map: mut []ValId,
    scratch_args: mut List[ValId],
    extra_tys: mut List[IrType],
): WasmIrError!void {
    var id := f.blocks[Cast[int](src_blk)].first_inst
    for id != NoInst {
        ii := Cast[int](id)
        op := f.insts[ii].op
        ty := f.insts[ii].ty
        flags := f.insts[ii].flags
        imm := f.insts[ii].imm
        imm2 := f.insts[ii].imm2
        aoff := Cast[int](f.insts[ii].args_off)
        alen := Cast[int](f.insts[ii].args_len)
        rcnt := f.InstResultCount(id)
        next_id := f.insts[ii].next

        if (flags & InstFlagDead) == 0 {
            scratch_args.Clear()
            for ak in 0..alen {
                mv := MapUnrollVal(val_map[..], f.args_pool[aoff + ak])
                scratch_args.Push(mv) else { fail WasmIrError.Oom() }
            }
            extra_tys.Clear()
            for rk in 1..rcnt {
                extra_tys.Push(f.ValType(f.InstResultAt(id, rk))) else { fail WasmIrError.Oom() }
            }
            new_id := try f.AllocInst(dst_blk, op, ty, flags, scratch_args.Items(), imm, imm2, extra_tys.Items())
            f.LinkInstEnd(dst_blk, new_id)
            for rk in 0..rcnt {
                old_r := f.InstResultAt(id, rk)
                if old_r != NoVal && Cast[int](old_r) < val_map.Len() {
                    val_map[Cast[int](old_r)] = f.InstResultAt(new_id, rk)
                }
            }
        }
        id = next_id
    }
}

// Returns true iff every live instruction in `blk` is pure (zero memory ops, calls, or trapping ops).
BlockIsPureCompute(f: &Func, blk: BlockId): bool {
    var id := f.blocks[Cast[int](blk)].first_inst
    for id != NoInst {
        inst := &f.insts[Cast[int](id)]
        if (inst.flags & InstFlagDead) == 0 && (inst.flags & InstFlagPure) == 0 {
            return false
        }
        id = inst.next
    }
    return true
}

// Unrolls a single-block self-loop `L` `factor`x (4x when `<= 12` insts or pure compute `<= 44` insts, else 2x):
// `L -> (L1 | exit)`, ..., `L_{k-1} -> (L | exit)`.
TryUnrollSingleBlockLoop(
    a: &Arena,
    f: mut Func,
    loop_blk: BlockId,
    info: CondTermInfo,
    then_is_back: bool,
): WasmIrError!bool {
    li := Cast[int](loop_blk)
    l_insts := f.blocks[li].inst_count
    if l_insts > MaxUnrollLoopInsts || f.LiveInstCount() + l_insts > MaxUnrollFuncInsts {
        return false
    }
    var factor: u32 = 2
    want_4x := l_insts <= MaxUnroll4xLoopInsts ||
        (l_insts <= MaxUnroll4xPureLoopInsts && BlockIsPureCompute(&*f, loop_blk))
    if want_4x &&
        f.LiveInstCount() + l_insts * 3 <= MaxUnrollFuncInsts &&
        Cast[u32](f.blocks.Len()) + 4 <= f.max_blocks &&
        Cast[u32](f.insts.Len()) + l_insts * 3 <= f.max_insts {
        factor = 4
    }
    extra_copies := factor - 1
    if Cast[u32](f.blocks.Len()) + extra_copies + 1 > f.max_blocks ||
        Cast[u32](f.insts.Len()) + l_insts * extra_copies > f.max_insts {
        return false
    }
    if BlockHasDisallowedUnrollOp(&*f, loop_blk) {
        return false
    }
    back_off := if then_is_back { info.then_off } else { info.else_off }
    back_len := if then_is_back { info.then_len } else { info.else_len }
    if back_len != f.blocks[li].params_len {
        return false
    }

    // Allow one trip-count constant and two reduction instructions.
    group_growth := l_insts * extra_copies + 3
    if factor >= 4 && f.LiveInstCount() + group_growth <= MaxUnrollFuncInsts &&
        Cast[u32](f.insts.Len()) + group_growth <= f.max_insts && BlockIsPureCompute(&*f, loop_blk) {
        if next := CountdownValue(&*f, loop_blk, info, then_is_back, back_off) {
            try UnrollCountdown(a, f, loop_blk, next, back_off, factor)
            return true
        }
    }

    old_nv := f.values.Len()
    var mark := a.Slice[u8](old_nv) else { fail WasmIrError.Oom() }
    MarkBlockDefinedVals(&*f, loop_blk, mark)
    var out_idx := a.Slice[i32](old_nv) else { fail WasmIrError.Oom() }
    for vi in 0..old_nv {
        out_idx[vi] = -1
    }
    var live_out_vals := List[ValId].New(a)
    exit_blk := if then_is_back { info.else_blk } else { info.then_blk }
    if !(try CollectOutsideMarkedUses(&*f, loop_blk, NoBlock, exit_blk, mark[..], out_idx, mut live_out_vals)) {
        return false
    }
    var cur_info := info
    if live_out_vals.Len() > 0 {
        old_ex_off := if then_is_back { cur_info.else_off } else { cur_info.then_off }
        old_ex_len := if then_is_back { cur_info.else_len } else { cur_info.then_len }
        ne := try PromoteLiveOutsToExitParams(a, f, loop_blk, NoBlock, exit_blk, old_ex_off, old_ex_len, out_idx[..], live_out_vals.Items())
        if then_is_back {
            cur_info.else_off = ne.off
            cur_info.else_len = ne.len
        } else {
            cur_info.then_off = ne.off
            cur_info.then_len = ne.len
        }
    }

    // Allocate `factor - 1` cloned iteration blocks (`clones[0..extra_copies]`, each 0 block params).
    var clones := List[BlockId].New(a)
    for _ in 0..Cast[int](extra_copies) {
        cb := try f.NewBlock()
        clones.Push(cb) else { fail WasmIrError.Oom() }
    }

    var val_map := a.Slice[ValId](old_nv) else { fail WasmIrError.Oom() }
    for vi in 0..old_nv {
        val_map[vi] = Trunc[ValId](vi)
    }
    p_off := Cast[int](f.blocks[li].params_off)
    n_params := Cast[int](back_len)
    var next_params := a.Slice[ValId](n_params) else { fail WasmIrError.Oom() }
    var scratch_args := List[ValId].New(a)
    var extra_tys := List[IrType].New(a)

    // Wire `loop_blk` -> `clones[0]` (0 args) while preserving its exit arm.
    if then_is_back {
        f.blocks[li].term = BuildCondTerm(cur_info, cur_info.lhs, cur_info.rhs, clones[0], 0, 0, cur_info.else_blk, cur_info.else_off, cur_info.else_len)
    } else {
        f.blocks[li].term = BuildCondTerm(cur_info, cur_info.lhs, cur_info.rhs, cur_info.then_blk, cur_info.then_off, cur_info.then_len, clones[0], 0, 0)
    }

    for step in 0..Cast[int](extra_copies) {
        // Compute simultaneous next-iteration param bindings from previous step's `val_map`.
        for k in 0..n_params {
            next_params[k] = MapUnrollVal(val_map[..], f.args_pool[Cast[int](back_off) + k])
        }
        for k in 0..n_params {
            pv := f.param_pool[p_off + k]
            val_map[Cast[int](pv)] = next_params[k]
        }
        cur_c := clones[step]
        try CloneLoopBlockInsts(f, loop_blk, cur_c, val_map, mut scratch_args, mut extra_tys)

        m_lhs := MapUnrollVal(val_map[..], cur_info.lhs)
        m_rhs := MapUnrollVal(val_map[..], cur_info.rhs)
        is_last := step + 1 == Cast[int](extra_copies)
        if then_is_back {
            m_else := try MapUnrollArgSpan(f, val_map[..], cur_info.else_off, cur_info.else_len, mut scratch_args)
            if is_last {
                m_then := try MapUnrollArgSpan(f, val_map[..], cur_info.then_off, cur_info.then_len, mut scratch_args)
                f.blocks[Cast[int](cur_c)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, loop_blk, m_then.off, m_then.len, cur_info.else_blk, m_else.off, m_else.len)
            } else {
                f.blocks[Cast[int](cur_c)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, clones[step + 1], 0, 0, cur_info.else_blk, m_else.off, m_else.len)
            }
        } else {
            m_then := try MapUnrollArgSpan(f, val_map[..], cur_info.then_off, cur_info.then_len, mut scratch_args)
            if is_last {
                m_else := try MapUnrollArgSpan(f, val_map[..], cur_info.else_off, cur_info.else_len, mut scratch_args)
                f.blocks[Cast[int](cur_c)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, cur_info.then_blk, m_then.off, m_then.len, loop_blk, m_else.off, m_else.len)
            } else {
                f.blocks[Cast[int](cur_c)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, cur_info.then_blk, m_then.off, m_then.len, clones[step + 1], 0, 0)
            }
        }
    }
    return true
}

// Unrolls a simple two-block top-tested loop `(H, B)` where `H -> (exit | B)` and `B -> Jump(H)`
// `factor`x (4x when `<= 12` insts, else 2x); subsequent `SimplifyCfg` merges each `B_i -> H_{i+1}`!
TryUnrollTwoBlockLoop(
    a: &Arena,
    f: mut Func,
    hdr: BlockId,
    body: BlockId,
    info: CondTermInfo,
    then_is_body: bool,
): WasmIrError!bool {
    hi := Cast[int](hdr)
    bi := Cast[int](body)
    if body == EntryBlock || body == hdr || f.blocks[bi].dead || f.blocks[bi].preds_len != 1 {
        return false
    }
    // `body` must terminate with an unconditional backedge `Jump(hdr, back_args)`.
    var back_off: u32 = 0
    var back_len: u16 = 0
    match f.blocks[bi].term {
        .Jump(target, args_off, args_len) {
            if target != hdr {
                return false
            }
            back_off = args_off
            back_len = args_len
        }
        _ { return false }
    }
    // Verify `body` is the SOLE backedge predecessor of `hdr`.
    var back_cnt := 0
    hpreds := f.BlockPreds(hdr)
    for k in 0..hpreds.Len() {
        p := hpreds[k]
        if f.Dominates(hdr, p) {
            if p != body {
                return false
            }
            back_cnt += 1
        }
    }
    if back_cnt != 1 {
        return false
    }

    loop_insts := f.blocks[hi].inst_count + f.blocks[bi].inst_count
    if loop_insts > MaxUnrollLoopInsts || f.LiveInstCount() + loop_insts > MaxUnrollFuncInsts {
        return false
    }
    var factor: u32 = 2
    if loop_insts <= MaxUnroll4xLoopInsts &&
        f.LiveInstCount() + loop_insts * 3 <= MaxUnrollFuncInsts &&
        Cast[u32](f.blocks.Len()) + 8 <= f.max_blocks &&
        Cast[u32](f.insts.Len()) + loop_insts * 3 <= f.max_insts {
        factor = 4
    }
    extra_copies := factor - 1
    if Cast[u32](f.blocks.Len()) + extra_copies * 2 + 2 > f.max_blocks ||
        Cast[u32](f.insts.Len()) + loop_insts * extra_copies > f.max_insts {
        return false
    }
    if BlockHasDisallowedUnrollOp(&*f, hdr) || BlockHasDisallowedUnrollOp(&*f, body) {
        return false
    }
    h_to_b_off := if then_is_body { info.then_off } else { info.else_off }
    h_to_b_len := if then_is_body { info.then_len } else { info.else_len }
    if back_len != f.blocks[hi].params_len || h_to_b_len != f.blocks[bi].params_len {
        return false
    }

    old_nv := f.values.Len()
    var mark := a.Slice[u8](old_nv) else { fail WasmIrError.Oom() }
    MarkBlockDefinedVals(&*f, hdr, mark)
    MarkBlockDefinedVals(&*f, body, mark)
    var out_idx := a.Slice[i32](old_nv) else { fail WasmIrError.Oom() }
    for vi in 0..old_nv {
        out_idx[vi] = -1
    }
    var live_out_vals := List[ValId].New(a)
    exit_blk := if then_is_body { info.else_blk } else { info.then_blk }
    if !(try CollectOutsideMarkedUses(&*f, hdr, body, exit_blk, mark[..], out_idx, mut live_out_vals)) {
        return false
    }
    var cur_info := info
    if live_out_vals.Len() > 0 {
        old_ex_off := if then_is_body { cur_info.else_off } else { cur_info.then_off }
        old_ex_len := if then_is_body { cur_info.else_len } else { cur_info.then_len }
        ne := try PromoteLiveOutsToExitParams(a, f, hdr, body, exit_blk, old_ex_off, old_ex_len, out_idx[..], live_out_vals.Items())
        if then_is_body {
            cur_info.else_off = ne.off
            cur_info.else_len = ne.len
        } else {
            cur_info.then_off = ne.off
            cur_info.then_len = ne.len
        }
        // Update `hdr`'s exit edge immediately so `hdr -> exit_blk` matches `exit_blk`'s new params!
        f.blocks[hi].term = BuildCondTerm(
            cur_info,
            cur_info.lhs,
            cur_info.rhs,
            cur_info.then_blk,
            cur_info.then_off,
            cur_info.then_len,
            cur_info.else_blk,
            cur_info.else_off,
            cur_info.else_len,
        )
    }

    var h_clones := List[BlockId].New(a)
    var b_clones := List[BlockId].New(a)
    for _ in 0..Cast[int](extra_copies) {
        hc := try f.NewBlock()
        bc := try f.NewBlock()
        h_clones.Push(hc) else { fail WasmIrError.Oom() }
        b_clones.Push(bc) else { fail WasmIrError.Oom() }
    }

    var val_map := a.Slice[ValId](old_nv) else { fail WasmIrError.Oom() }
    for vi in 0..old_nv {
        val_map[vi] = Trunc[ValId](vi)
    }
    hp_off := Cast[int](f.blocks[hi].params_off)
    bp_off := Cast[int](f.blocks[bi].params_off)
    n_hparams := Cast[int](back_len)
    n_bparams := Cast[int](h_to_b_len)
    var next_hp := a.Slice[ValId](n_hparams) else { fail WasmIrError.Oom() }
    var next_bp := a.Slice[ValId](n_bparams) else { fail WasmIrError.Oom() }
    var scratch_args := List[ValId].New(a)
    var extra_tys := List[IrType].New(a)

    // Wire `body` -> `h_clones[0]` (0 args).
    f.blocks[bi].term = Term.Jump(target: h_clones[0], args_off: 0, args_len: 0)

    for step in 0..Cast[int](extra_copies) {
        for k in 0..n_hparams {
            next_hp[k] = MapUnrollVal(val_map[..], f.args_pool[Cast[int](back_off) + k])
        }
        for k in 0..n_hparams {
            pv := f.param_pool[hp_off + k]
            val_map[Cast[int](pv)] = next_hp[k]
        }
        cur_h := h_clones[step]
        cur_b := b_clones[step]
        try CloneLoopBlockInsts(f, hdr, cur_h, val_map, mut scratch_args, mut extra_tys)

        for k in 0..n_bparams {
            next_bp[k] = MapUnrollVal(val_map[..], f.args_pool[Cast[int](h_to_b_off) + k])
        }
        for k in 0..n_bparams {
            pv := f.param_pool[bp_off + k]
            val_map[Cast[int](pv)] = next_bp[k]
        }
        try CloneLoopBlockInsts(f, body, cur_b, val_map, mut scratch_args, mut extra_tys)

        m_lhs := MapUnrollVal(val_map[..], cur_info.lhs)
        m_rhs := MapUnrollVal(val_map[..], cur_info.rhs)
        if then_is_body {
            m_exit := try MapUnrollArgSpan(f, val_map[..], cur_info.else_off, cur_info.else_len, mut scratch_args)
            f.blocks[Cast[int](cur_h)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, cur_b, 0, 0, cur_info.else_blk, m_exit.off, m_exit.len)
        } else {
            m_exit := try MapUnrollArgSpan(f, val_map[..], cur_info.then_off, cur_info.then_len, mut scratch_args)
            f.blocks[Cast[int](cur_h)].term = BuildCondTerm(cur_info, m_lhs, m_rhs, cur_info.then_blk, m_exit.off, m_exit.len, cur_b, 0, 0)
        }
        if step + 1 == Cast[int](extra_copies) {
            m_back := try MapUnrollArgSpan(f, val_map[..], back_off, back_len, mut scratch_args)
            f.blocks[Cast[int](cur_b)].term = Term.Jump(target: hdr, args_off: m_back.off, args_len: m_back.len)
        } else {
            f.blocks[Cast[int](cur_b)].term = Term.Jump(target: h_clones[step + 1], args_off: 0, args_len: 0)
        }
    }
    return true
}

/// Performs exact 2x loop unrolling on eligible small single-block self-loops and two-block
/// top-tested loops in `f`, recomputing CFG and dominators if any loop was unrolled.
export RunUnroll(a: &Arena, f: mut Func): WasmIrError!bool {
    // Snapshot candidate loop headers so newly created unrolled blocks are not unrolled again.
    var cands := List[BlockId].New(a)
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        if b != EntryBlock && !f.blocks[Cast[int](b)].dead && f.blocks[Cast[int](b)].is_loop_header {
            cands.Push(b) else { fail WasmIrError.Oom() }
        }
    }
    var any_unrolled := false
    for ci in 0..cands.Len() {
        h := cands[ci]
        hi := Cast[int](h)
        if f.blocks[hi].dead {
            continue
        }
        info := ExtractCondTerm(f.blocks[hi].term) else { continue }
        if info.then_blk == info.else_blk {
            continue
        }
        var did := false
        if info.then_blk == h {
            did = try TryUnrollSingleBlockLoop(a, f, h, info, true)
        } else if info.else_blk == h {
            did = try TryUnrollSingleBlockLoop(a, f, h, info, false)
        } else {
            // Try two-block top-tested loop `(h, body)` where `body` jumps straight back to `h`.
            did = try TryUnrollTwoBlockLoop(a, f, h, info.then_blk, info, true)
            if !did {
                did = try TryUnrollTwoBlockLoop(a, f, h, info.else_blk, info, false)
            }
        }
        if did {
            any_unrolled = true
            try ComputeCfg(a, f)
        }
    }
    return any_unrolled
}
