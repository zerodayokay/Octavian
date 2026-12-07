// Bounds-Check Elimination (BCE) for non-guarded `Compact` linear-memory mode:
// 1. Constant-index checks proven <= `mem0_min_bytes` are eliminated.
// 2. Dominator-tree redundant check elimination (including non-wrapping `base + const` offsets).
// 3. Counted-loop induction-variable BCE (constant-in-bounds, preheader-dominated limit, and pure-loop hoist).

// Scoped dominator-tree record of an already-proven `BoundsCheck(base, mem_size, max_end_off)`.
struct ProvenCheck {
    base: ValId
    mem_size: ValId
    mem_epoch: u32
    max_end_off: u64
}

// Normalizes `(idx, end_off)` to `(base, combined_end_off)` when `idx = I32Add(base, ConstI32(c))`
// and `base + c` cannot wrap `u32`.
NormalizeCheckKey(f: &Func, idx: ValId, end_off: u64): (base: ValId, end_off: u64) {
    di := f.values[Cast[int](idx)].def_inst
    if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 && f.insts[Cast[int](di)].op == IrOp.I32Add {
        args := f.InstArgs(di)
        if args.Len() == 2 {
            if c := TryConstI32(f, args[1]) {
                base := args[0]
                if KnownMaxU32(f, base) + u64(c) <= 0xFFFF_FFFF {
                    combined := end_off +% u64(c)
                    if combined >= end_off {
                        return (base: base, end_off: combined)
                    }
                }
            }
        }
    }
    return (base: idx, end_off: end_off)
}

// Marks `BoundsCheck` instruction `id` as proven safe (`InstFlagNoBoundsCheck`) and removes it.
EliminateBoundsCheck(f: mut Func, id: InstId) {
    ii := Cast[int](id)
    f.insts[ii].flags = (f.insts[ii].flags | InstFlagNoBoundsCheck) & ~InstFlagMayTrap
    f.RemoveInst(id)
}

/// Runs bounds-check elimination across `f` (effective when `!f.guarded_memory`).
export RunBce(a: &Arena, f: mut Func, mem0_min_bytes: u64): WasmIrError!bool {
    nb := f.blocks.Len()
    if nb == 0 || f.rpo_order.Len() == 0 {
        return false
    }

    var changed := false

    // 1. Constant-index check elimination against `mem0_min_bytes` (memory never shrinks in Wasm).
    if mem0_min_bytes > 0 {
        for ri in 0..f.rpo_order.Len() {
            b := f.rpo_order[ri]
            var id := f.blocks[Cast[int](b)].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                inst := &f.insts[Cast[int](id)]
                if inst.op == IrOp.BoundsCheck && inst.imm2 == 0 {
                    args := f.InstArgs(id)
                    if args.Len() == 2 {
                        if c := TryConstI32(&*f, args[0]) {
                            end_addr := u64(c) +% inst.imm
                            if end_addr >= u64(c) && end_addr <= mem0_min_bytes {
                                EliminateBoundsCheck(f, id)
                                changed = true
                            }
                        }
                    }
                }
                id = nxt
            }
        }
    }

    // 2. Scoped dominator-tree redundant check elimination (respecting `MayGrowMem` epochs).
    epochs := try ComputeMemGlobalEpochs(a, &*f)
    var kid_at := a.Slice[u32](nb + 1) else { fail WasmIrError.Oom() }
    var kids := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        d := f.blocks[Cast[int](b)].idom
        if d != NoBlock && d != b {
            kid_at[Cast[int](d) + 1] += 1
        }
    }
    for bi in 0..nb {
        kid_at[bi + 1] += kid_at[bi]
    }
    var kfill := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        kfill[bi] = kid_at[bi]
    }
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        d := f.blocks[Cast[int](b)].idom
        if d != NoBlock && d != b {
            kids[Cast[int](kfill[Cast[int](d)])] = b
            kfill[Cast[int](d)] += 1
        }
    }

    var proven := List[ProvenCheck].New(a)
    var stk_blk := List[BlockId].New(a)
    var stk_kid := List[u32].New(a)
    var stk_mark := List[u32].New(a)
    var next_local_ep: u32 = Trunc[u32](1 + 2 * nb + 1)

    stk_blk.Push(EntryBlock) else { fail WasmIrError.Oom() }
    stk_kid.Push(0) else { fail WasmIrError.Oom() }
    stk_mark.Push(0) else { fail WasmIrError.Oom() }

    for stk_blk.Len() > 0 {
        top := stk_blk.Len() - 1
        b := stk_blk[top]
        k := stk_kid[top]
        bi := Cast[int](b)

        if k == 0 {
            stk_mark[top] = Trunc[u32](proven.Len())
            var cur_ep := epochs.mem_in[bi]
            var id := f.blocks[bi].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                inst_op := f.insts[Cast[int](id)].op
                inst_flags := f.insts[Cast[int](id)].flags
                if inst_op == IrOp.BoundsCheck {
                    args := f.InstArgs(id)
                    if args.Len() == 2 {
                        norm := NormalizeCheckKey(&*f, args[0], f.insts[Cast[int](id)].imm)
                        mem_sz := args[1]
                        var covered := false
                        for pi in 0..proven.Len() {
                            pc := proven[pi]
                            if pc.base == norm.base && pc.mem_size == mem_sz && pc.mem_epoch == cur_ep &&
                                pc.max_end_off >= norm.end_off {
                                covered = true
                                break
                            }
                        }
                        if covered {
                            EliminateBoundsCheck(f, id)
                            changed = true
                        } else {
                            proven.Push(ProvenCheck(
                                base: norm.base,
                                mem_size: mem_sz,
                                mem_epoch: cur_ep,
                                max_end_off: norm.end_off,
                            )) else {
                                fail WasmIrError.Oom()
                            }
                        }
                    }
                }
                if (inst_flags & InstFlagMayGrowMem) != 0 {
                    cur_ep = next_local_ep
                    next_local_ep +%= 1
                }
                id = nxt
            }
        }

        lo := kid_at[bi]
        hi := kid_at[bi + 1]
        if lo + k < hi {
            stk_kid[top] = k + 1
            child := kids[Cast[int](lo + k)]
            stk_blk.Push(child) else { fail WasmIrError.Oom() }
            stk_kid.Push(0) else { fail WasmIrError.Oom() }
            stk_mark.Push(0) else { fail WasmIrError.Oom() }
            continue
        }

        proven.Truncate(Cast[int](stk_mark[top]))
        _ = stk_blk.Pop()
        _ = stk_kid.Pop()
        _ = stk_mark.Pop()
    }

    // 3. Counted-loop induction-variable BCE.
    if try RunLoopIvBce(a, f, mem0_min_bytes) {
        changed = true
    }
    return changed
}

// Extracts `(iv, limit, is_signed, body_blk)` if block `h` ends with a counted-loop comparison
// branching to `body_blk` when `iv <u limit` or `iv <s limit`.
MatchLoopGuard(f: &Func, h: BlockId): ?(iv: ValId, limit: ValId, is_signed: bool, body_blk: BlockId) {
    hi := Cast[int](h)
    match f.blocks[hi].term {
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off: _, then_args_len: _, else_blk, else_args_off: _, else_args_len: _) {
            if cc == CmpLtU {
                return some((iv: lhs, limit: rhs, is_signed: false, body_blk: then_blk))
            }
            if cc == CmpLtS {
                return some((iv: lhs, limit: rhs, is_signed: true, body_blk: then_blk))
            }
            if cc == CmpGeU {
                return some((iv: lhs, limit: rhs, is_signed: false, body_blk: else_blk))
            }
            if cc == CmpGeS {
                return some((iv: lhs, limit: rhs, is_signed: true, body_blk: else_blk))
            }
        }
        .BrIf(cond, then_blk, then_args_off: _, then_args_len: _, else_blk, else_args_off: _, else_args_len: _) {
            di := f.values[Cast[int](cond)].def_inst
            if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 {
                args := f.InstArgs(di)
                if args.Len() == 2 {
                    op := f.insts[Cast[int](di)].op
                    if op == IrOp.I32LtU {
                        return some((iv: args[0], limit: args[1], is_signed: false, body_blk: then_blk))
                    }
                    if op == IrOp.I32LtS {
                        return some((iv: args[0], limit: args[1], is_signed: true, body_blk: then_blk))
                    }
                    if op == IrOp.I32GeU {
                        return some((iv: args[0], limit: args[1], is_signed: false, body_blk: else_blk))
                    }
                    if op == IrOp.I32GeS {
                        return some((iv: args[0], limit: args[1], is_signed: true, body_blk: else_blk))
                    }
                }
            }
        }
        _ {}
    }
    return none
}

// Returns the `param_idx`-th branch arg sent along edge `src -> dst`, or `NoVal` if ambiguous/absent.
EdgeArgAt(f: &Func, src: BlockId, dst: BlockId, param_idx: int): ValId {
    si := Cast[int](src)
    match f.blocks[si].term {
        .Jump(target, args_off, args_len) {
            if target == dst && param_idx < Cast[int](args_len) {
                return f.args_pool[Cast[int](args_off) + param_idx]
            }
        }
        .BrIf(cond: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if then_blk == dst && else_blk != dst && param_idx < Cast[int](then_args_len) {
                return f.args_pool[Cast[int](then_args_off) + param_idx]
            }
            if else_blk == dst && then_blk != dst && param_idx < Cast[int](else_args_len) {
                return f.args_pool[Cast[int](else_args_off) + param_idx]
            }
        }
        .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if then_blk == dst && else_blk != dst && param_idx < Cast[int](then_args_len) {
                return f.args_pool[Cast[int](then_args_off) + param_idx]
            }
            if else_blk == dst && then_blk != dst && param_idx < Cast[int](else_args_len) {
                return f.args_pool[Cast[int](else_args_off) + param_idx]
            }
        }
        .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if then_blk == dst && else_blk != dst && param_idx < Cast[int](then_args_len) {
                return f.args_pool[Cast[int](then_args_off) + param_idx]
            }
            if else_blk == dst && then_blk != dst && param_idx < Cast[int](else_args_len) {
                return f.args_pool[Cast[int](else_args_off) + param_idx]
            }
        }
        _ {}
    }
    return NoVal
}

// Matches `chk_idx` as `iv` (shift 0) or `I32Shl(iv, ConstI32(k))` (shift `k in 1..3`).
MatchIvScaled(f: &Func, chk_idx: ValId, iv: ValId): ?u32 {
    if chk_idx == iv {
        return some(0)
    }
    di := f.values[Cast[int](chk_idx)].def_inst
    if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 && f.insts[Cast[int](di)].op == IrOp.I32Shl {
        args := f.InstArgs(di)
        if args.Len() == 2 && args[0] == iv {
            if c := TryConstI32(f, args[1]) {
                sh := c & 31
                if sh >= 1 && sh <= 3 {
                    return some(sh)
                }
            }
        }
    }
    return none
}

// Counted-loop induction-variable bounds-check elimination.
RunLoopIvBce(a: &Arena, f: mut Func, mem0_min_bytes: u64): WasmIrError!bool {
    var changed := false
    nb := f.blocks.Len()
    var in_loop := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var work := List[BlockId].New(a)
    var stamp: u32 = 0

    for ri in 0..f.rpo_order.Len() {
        h := f.rpo_order[ri]
        if h == EntryBlock || !f.blocks[Cast[int](h)].is_loop_header {
            continue
        }
        ph := FindLoopPreheader(&*f, h)
        if ph == NoBlock {
            continue
        }
        guard := MatchLoopGuard(&*f, h) else { continue }
        iv := guard.iv
        if iv == NoVal || f.values[Cast[int](iv)].def_block != h || f.values[Cast[int](iv)].def_inst != NoInst ||
            f.ValType(iv) != IrType.I32 {
            continue
        }
        if !f.Dominates(f.values[Cast[int](guard.limit)].def_block, ph) {
            continue
        }
        param_idx := Cast[int](f.values[Cast[int](iv)].result_idx)
        init_val := EdgeArgAt(&*f, ph, h, param_idx)
        init_c := TryConstI32(&*f, init_val) else { continue }
        if guard.is_signed && init_c >= 0x8000_0000 {
            continue
        }

        // Verify every back-edge into `h` increments `iv` by `+1`.
        preds := f.BlockPreds(h)
        var step_ok := true
        var back_cnt := 0
        for pk in 0..preds.Len() {
            p := preds[pk]
            if f.Dominates(h, p) {
                back_cnt += 1
                next_v := EdgeArgAt(&*f, p, h, param_idx)
                di := if next_v != NoVal { f.values[Cast[int](next_v)].def_inst } else { NoInst }
                if di == NoInst || f.insts[Cast[int](di)].op != IrOp.I32Add {
                    step_ok = false
                    break
                }
                sargs := f.InstArgs(di)
                if sargs.Len() != 2 || sargs[0] != iv {
                    step_ok = false
                    break
                }
                step_c := TryConstI32(&*f, sargs[1]) else {
                    step_ok = false
                    break
                }
                if step_c != 1 {
                    step_ok = false
                    break
                }
            }
        }
        if !step_ok || back_cnt == 0 {
            continue
        }

        // Collect loop blocks and check if the loop has any memory-grow or observable side effects.
        stamp +%= 1
        work.Clear()
        in_loop[Cast[int](h)] = stamp
        for pk in 0..preds.Len() {
            p := preds[pk]
            if f.Dominates(h, p) {
                work.Push(p) else { fail WasmIrError.Oom() }
            }
        }
        for work.Len() > 0 {
            x := work.Pop() else { break }
            xi := Cast[int](x)
            if in_loop[xi] == stamp {
                continue
            }
            in_loop[xi] = stamp
            xpreds := f.BlockPreds(x)
            for pk in 0..xpreds.Len() {
                xp := xpreds[pk]
                if in_loop[Cast[int](xp)] != stamp {
                    work.Push(xp) else { fail WasmIrError.Oom() }
                }
            }
        }

        var has_grow := false
        var has_side_effect := false
        for bi in 0..nb {
            if in_loop[bi] != stamp {
                continue
            }
            var id := f.blocks[bi].first_inst
            for id != NoInst {
                fl := f.insts[Cast[int](id)].flags
                if (fl & InstFlagMayGrowMem) != 0 {
                    has_grow = true
                }
                if (fl & InstFlagSideEffect) != 0 {
                    has_side_effect = true
                }
                id = f.insts[Cast[int](id)].next
            }
        }
        if has_grow {
            continue
        }

        const_limit := TryConstI32(&*f, guard.limit)
        // Inspect `BoundsCheck` ops in loop blocks dominated by `guard.body_blk`.
        for bi in 0..nb {
            if in_loop[bi] != stamp {
                continue
            }
            blk := Trunc[BlockId](bi)
            if !f.Dominates(guard.body_blk, blk) {
                continue
            }
            var id := f.blocks[bi].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                if f.insts[Cast[int](id)].op == IrOp.BoundsCheck && f.insts[Cast[int](id)].imm2 == 0 {
                    args := f.InstArgs(id)
                    end_off := f.insts[Cast[int](id)].imm
                    if args.Len() == 2 && f.Dominates(f.values[Cast[int](args[1])].def_block, ph) {
                        mem_sz := args[1]
                        if sh := MatchIvScaled(&*f, args[0], iv) {
                            if n := const_limit {
                                if guard.is_signed && n >= 0x8000_0000 {
                                    id = nxt
                                    continue
                                }
                                if n <= init_c {
                                    // Loop body unreachable for this constant bound; safe to drop.
                                    EliminateBoundsCheck(f, id)
                                    changed = true
                                } else {
                                    max_iv := u64(n - 1)
                                    if max_iv <= (u64(0xFFFF_FFFF) >> sh) {
                                        max_byte := (max_iv << sh) +% end_off
                                        if max_byte >= (max_iv << sh) && max_byte <= mem0_min_bytes {
                                            EliminateBoundsCheck(f, id)
                                            changed = true
                                        } else if !has_side_effect && blk == guard.body_blk {
                                            // Pure-load loop with guaranteed execution: hoist single max check to `ph`.
                                            max_idx_val := Trunc[u32](max_iv << sh)
                                            c_id := try f.AppendInst(ph, IrOp.ConstI32, IrType.I32, NoVals, u64(max_idx_val), 0)
                                            c_v := f.insts[Cast[int](c_id)].result
                                            chk_args: [2]ValId = [c_v, mem_sz]
                                            _ = try f.AppendInst(ph, IrOp.BoundsCheck, IrType.Void, chk_args[..], end_off, 0)
                                            EliminateBoundsCheck(f, id)
                                            changed = true
                                        }
                                    }
                                }
                            } else if sh == 0 && HasDominatingCheckOn(&*f, ph, guard.limit, mem_sz, end_off) {
                                // `limit` was already bounds-checked at >= `end_off` dominating `ph`, and `0 <= iv < limit`.
                                EliminateBoundsCheck(f, id)
                                changed = true
                            }
                        }
                    }
                }
                id = nxt
            }
        }
    }
    return changed
}

// Returns true iff some `BoundsCheck(val, mem_size, >= need_end_off)` exists in a block dominating `blk`
// with no intervening `MayGrowMem`.
HasDominatingCheckOn(f: &Func, blk: BlockId, val: ValId, mem_size: ValId, need_end_off: u64): bool {
    var cur := blk
    for _ in 0..256 {
        ci := Cast[int](cur)
        var id := f.blocks[ci].last_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagMayGrowMem) != 0 {
                return false
            }
            if inst.op == IrOp.BoundsCheck && inst.imm >= need_end_off {
                args := f.InstArgs(id)
                if args.Len() == 2 && args[0] == val && args[1] == mem_size {
                    return true
                }
            }
            id = inst.prev
        }
        parent := f.blocks[ci].idom
        if parent == NoBlock || parent == cur {
            break
        }
        cur = parent
    }
    return false
}
