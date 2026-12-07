// CFG edge construction, unreachable-block pruning, iterative RPO, Cooper-Harvey-Kennedy
// immediate dominators, natural loop detection, loop preheader insertion, and CFG simplification.

// Appends all successor `BlockId`s of terminator `term` into `out`.
CollectTermSuccs(f: &Func, term: Term, out: mut List[BlockId]): WasmIrError!void {
    match term {
        .None | .Return(vals_off: _, vals_len: _) | .ReturnCall(func_idx: _, args_off: _, args_len: _) |
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee: _, args_off: _, args_len: _) | .Trap(trap_kind: _) {}
        .Jump(target, args_off: _, args_len: _) {
            out.Push(target) else { fail WasmIrError.Oom() }
        }
        .BrIf(cond: _, then_blk, then_args_off: _, then_args_len: _, else_blk, else_args_off: _, else_args_len: _) {
            out.Push(then_blk) else { fail WasmIrError.Oom() }
            out.Push(else_blk) else { fail WasmIrError.Oom() }
        }
        .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off: _, then_args_len: _, else_blk, else_args_off: _, else_args_len: _) {
            out.Push(then_blk) else { fail WasmIrError.Oom() }
            out.Push(else_blk) else { fail WasmIrError.Oom() }
        }
        .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk, then_args_off: _, then_args_len: _, else_blk, else_args_off: _, else_args_len: _) {
            out.Push(then_blk) else { fail WasmIrError.Oom() }
            out.Push(else_blk) else { fail WasmIrError.Oom() }
        }
        .BrTable(index: _, jt_id) {
            jti := Cast[int](jt_id)
            if jti < f.jump_tables.Len() {
                jt := f.jump_tables[jti]
                off := Cast[int](jt.entries_off)
                for k in 0..Cast[int](jt.entries_len) {
                    out.Push(f.jt_entries[off + k].target) else { fail WasmIrError.Oom() }
                }
                out.Push(jt.default_entry.target) else { fail WasmIrError.Oom() }
            }
        }
    }
}

/// Rebuilds `succ_pool` and `pred_pool` across all live basic blocks from their terminators.
export RebuildEdges(a: &Arena, f: mut Func): WasmIrError!void {
    nb := f.blocks.Len()
    f.succ_pool.Clear()
    f.pred_pool.Clear()
    var pred_counts := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var tmp_succs := List[BlockId].New(a)

    for bi in 0..nb {
        f.blocks[bi].preds_off = 0
        f.blocks[bi].preds_len = 0
        f.blocks[bi].succs_off = 0
        f.blocks[bi].succs_len = 0
        if f.blocks[bi].dead {
            continue
        }
        tmp_succs.Clear()
        try CollectTermSuccs(&*f, f.blocks[bi].term, mut tmp_succs)
        off := Trunc[u32](f.succ_pool.Len())
        f.succ_pool.Extend(tmp_succs.Items()) else { fail WasmIrError.Oom() }
        f.blocks[bi].succs_off = off
        f.blocks[bi].succs_len = Trunc[u32](tmp_succs.Len())
        for k in 0..tmp_succs.Len() {
            ti := Cast[int](tmp_succs[k])
            if ti < nb && !f.blocks[ti].dead {
                pred_counts[ti] += 1
            }
        }
    }

    // Prefix sums for flat `pred_pool`.
    var total_preds: u32 = 0
    var pred_fill := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        f.blocks[bi].preds_off = total_preds
        f.blocks[bi].preds_len = pred_counts[bi]
        pred_fill[bi] = total_preds
        total_preds += pred_counts[bi]
    }
    f.pred_pool.Resize(Cast[int](total_preds), NoBlock) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        if f.blocks[bi].dead {
            continue
        }
        soff := Cast[int](f.blocks[bi].succs_off)
        slen := Cast[int](f.blocks[bi].succs_len)
        for k in 0..slen {
            t := f.succ_pool[soff + k]
            ti := Cast[int](t)
            if ti < nb && !f.blocks[ti].dead {
                pos := Cast[int](pred_fill[ti])
                f.pred_pool[pos] = Trunc[BlockId](bi)
                pred_fill[ti] += 1
            }
        }
    }
}

/// Marks blocks unreachable from `EntryBlock` as `dead`, unlinks their instructions, and rebuilds edges.
export PruneUnreachableBlocks(a: &Arena, f: mut Func): WasmIrError!bool {
    nb := f.blocks.Len()
    if nb == 0 {
        return false
    }
    var visited := a.Slice[u8](nb) else { fail WasmIrError.Oom() }
    var stack := List[BlockId].New(a)
    if !f.blocks[0].dead {
        visited[0] = 1
        stack.Push(EntryBlock) else { fail WasmIrError.Oom() }
    }
    for stack.Len() > 0 {
        b := stack.Pop() else { break }
        bi := Cast[int](b)
        soff := Cast[int](f.blocks[bi].succs_off)
        slen := Cast[int](f.blocks[bi].succs_len)
        for k in 0..slen {
            s := f.succ_pool[soff + k]
            si := Cast[int](s)
            if si < nb && !f.blocks[si].dead && visited[si] == 0 {
                visited[si] = 1
                stack.Push(s) else { fail WasmIrError.Oom() }
            }
        }
    }
    var pruned := false
    for bi in 0..nb {
        if !f.blocks[bi].dead && visited[bi] == 0 {
            pruned = true
            var id := f.blocks[bi].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                f.RemoveInst(id)
                id = nxt
            }
            f.blocks[bi].term = Term.None
            f.blocks[bi].dead = true
        }
    }
    if pruned {
        try RebuildEdges(a, f)
    }
    return pruned
}

// Nearest common dominator of processed blocks `x` and `y` in Cooper-Harvey-Kennedy's algorithm.
DomIntersect(idom: []BlockId, rpo_idx: []u32, x: BlockId, y: BlockId): BlockId {
    var f1 := x
    var f2 := y
    for f1 != f2 {
        for rpo_idx[Cast[int](f1)] > rpo_idx[Cast[int](f2)] {
            f1 = idom[Cast[int](f1)]
        }
        for rpo_idx[Cast[int](f2)] > rpo_idx[Cast[int](f1)] {
            f2 = idom[Cast[int](f2)]
        }
    }
    return f1
}

/// Computes CFG edges, prunes unreachable blocks, computes RPO, Cooper-Harvey-Kennedy immediate
/// dominators, O(1) dominator-tree timestamps (`dom_pre`/`dom_post`), and natural loop depths/headers.
export ComputeCfg(a: &Arena, f: mut Func): WasmIrError!void {
    try RebuildEdges(a, f)
    _ = try PruneUnreachableBlocks(a, f)

    nb := f.blocks.Len()
    f.rpo_order.Clear()
    for bi in 0..nb {
        f.blocks[bi].idom = NoBlock
        f.blocks[bi].rpo_index = NoIndex
        f.blocks[bi].dom_pre = NoIndex
        f.blocks[bi].dom_post = NoIndex
        f.blocks[bi].is_loop_header = false
        f.blocks[bi].loop_depth = 0
        f.blocks[bi].loop_header = NoBlock
    }
    if nb == 0 || f.blocks[0].dead {
        return
    }

    // 1. Iterative DFS post-order -> reverse into RPO.
    var post := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    var state := a.Slice[u8](nb) else { fail WasmIrError.Oom() }
    var dfs := List[u64].New(a)
    dfs.Push(u64(EntryBlock) << 32) else { fail WasmIrError.Oom() }
    state[0] = 1
    var post_cnt := 0
    for dfs.Len() > 0 {
        top := dfs[dfs.Len() - 1]
        b := Trunc[BlockId](top >> 32)
        k := Trunc[u32](top)
        bi := Cast[int](b)
        if k < f.blocks[bi].succs_len {
            dfs[dfs.Len() - 1] = top +% 1
            s := f.succ_pool[Cast[int](f.blocks[bi].succs_off) + Cast[int](k)]
            si := Cast[int](s)
            if si < nb && !f.blocks[si].dead && state[si] == 0 {
                state[si] = 1
                dfs.Push(u64(s) << 32) else { fail WasmIrError.Oom() }
            }
            continue
        }
        _ = dfs.Pop()
        post[post_cnt] = b
        post_cnt += 1
    }

    var rpo_idx := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        rpo_idx[bi] = NoIndex
    }
    for i in 0..post_cnt {
        b := post[post_cnt - 1 - i]
        f.rpo_order.Push(b) else { fail WasmIrError.Oom() }
        rpo_idx[Cast[int](b)] = Trunc[u32](i)
        f.blocks[Cast[int](b)].rpo_index = Trunc[u32](i)
    }

    // 2. Cooper-Harvey-Kennedy iterative dominators over RPO.
    var idom := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        idom[bi] = NoBlock
    }
    idom[0] = EntryBlock
    var changed := true
    for changed {
        changed = false
        for i in 1..f.rpo_order.Len() {
            b := f.rpo_order[i]
            bi := Cast[int](b)
            poff := Cast[int](f.blocks[bi].preds_off)
            plen := Cast[int](f.blocks[bi].preds_len)
            var new_idom := NoBlock
            for k in 0..plen {
                p := f.pred_pool[poff + k]
                pi := Cast[int](p)
                if pi < nb && idom[pi] != NoBlock {
                    new_idom = if new_idom == NoBlock { p } else { DomIntersect(idom[..], rpo_idx[..], p, new_idom) }
                }
            }
            if new_idom != NoBlock && new_idom != idom[bi] {
                idom[bi] = new_idom
                changed = true
            }
        }
    }
    for bi in 0..nb {
        f.blocks[bi].idom = idom[bi]
    }

    // 3. Dominator tree children & pre/post timestamps for O(1) `Dominates`.
    var kid_at := a.Slice[u32](nb + 1) else { fail WasmIrError.Oom() }
    var kids := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        d := idom[bi]
        if d != NoBlock && d != Trunc[BlockId](bi) {
            kid_at[Cast[int](d) + 1] += 1
        }
    }
    for bi in 0..nb {
        kid_at[bi + 1] += kid_at[bi]
    }
    var fill := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        fill[bi] = kid_at[bi]
    }
    for bi in 0..nb {
        d := idom[bi]
        if d != NoBlock && d != Trunc[BlockId](bi) {
            pos := Cast[int](fill[Cast[int](d)])
            kids[pos] = Trunc[BlockId](bi)
            fill[Cast[int](d)] += 1
        }
    }
    dfs.Clear()
    dfs.Push(u64(EntryBlock) << 32) else { fail WasmIrError.Oom() }
    var clock: u32 = 0
    f.blocks[0].dom_pre = clock
    clock += 1
    for dfs.Len() > 0 {
        top := dfs[dfs.Len() - 1]
        b := Trunc[BlockId](top >> 32)
        k := Trunc[u32](top)
        lo := kid_at[Cast[int](b)]
        hi := kid_at[Cast[int](b) + 1]
        if lo + k < hi {
            dfs[dfs.Len() - 1] = top +% 1
            c := kids[Cast[int](lo + k)]
            f.blocks[Cast[int](c)].dom_pre = clock
            clock += 1
            dfs.Push(u64(c) << 32) else { fail WasmIrError.Oom() }
            continue
        }
        _ = dfs.Pop()
        f.blocks[Cast[int](b)].dom_post = clock
        clock += 1
    }

    // 4. Natural loop detection (grouped per header so multiple back-edges to one header count once).
    var seen_loop := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var work := List[BlockId].New(a)
    var stamp: u32 = 0
    for i in 0..f.rpo_order.Len() {
        h := f.rpo_order[i]
        hi := Cast[int](h)
        poff := Cast[int](f.blocks[hi].preds_off)
        plen := Cast[int](f.blocks[hi].preds_len)
        work.Clear()
        for k in 0..plen {
            p := f.pred_pool[poff + k]
            if f.Dominates(h, p) {
                work.Push(p) else { fail WasmIrError.Oom() }
            }
        }
        if work.Len() == 0 {
            continue
        }
        f.blocks[hi].is_loop_header = true
        stamp +%= 1
        seen_loop[hi] = stamp
        MarkLoopMember(f, h, h)
        for work.Len() > 0 {
            x := work.Pop() else { break }
            xi := Cast[int](x)
            if seen_loop[xi] == stamp {
                continue
            }
            seen_loop[xi] = stamp
            MarkLoopMember(f, x, h)
            xpoff := Cast[int](f.blocks[xi].preds_off)
            xplen := Cast[int](f.blocks[xi].preds_len)
            for pk in 0..xplen {
                xp := f.pred_pool[xpoff + pk]
                if seen_loop[Cast[int](xp)] != stamp {
                    work.Push(xp) else { fail WasmIrError.Oom() }
                }
            }
        }
    }
}

MarkLoopMember(f: mut Func, blk: BlockId, header: BlockId) {
    bi := Cast[int](blk)
    f.blocks[bi].loop_depth += 1
    cur_h := f.blocks[bi].loop_header
    if cur_h == NoBlock || f.blocks[Cast[int](header)].rpo_index > f.blocks[Cast[int](cur_h)].rpo_index {
        f.blocks[bi].loop_header = header
    }
}

// Redirects every edge targeting `old_target` in block `src`'s terminator to `new_target`.
RedirectTermTarget(f: mut Func, src: BlockId, old_target: BlockId, new_target: BlockId) {
    si := Cast[int](src)
    f.blocks[si].term = match f.blocks[si].term {
        .Jump(target, args_off, args_len) {
            nt := if target == old_target { new_target } else { target }
            Term.Jump(target: nt, args_off: args_off, args_len: args_len)
        }
        .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nt := if then_blk == old_target { new_target } else { then_blk }
            ne := if else_blk == old_target { new_target } else { else_blk }
            Term.BrIf(
                cond: cond,
                then_blk: nt,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: ne,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nt := if then_blk == old_target { new_target } else { then_blk }
            ne := if else_blk == old_target { new_target } else { else_blk }
            Term.BrCmpI32(
                cc: cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: nt,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: ne,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nt := if then_blk == old_target { new_target } else { then_blk }
            ne := if else_blk == old_target { new_target } else { else_blk }
            Term.BrCmpI64(
                cc: cc,
                lhs: lhs,
                rhs: rhs,
                then_blk: nt,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: ne,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrTable(index, jt_id) {
            jti := Cast[int](jt_id)
            off := Cast[int](f.jump_tables[jti].entries_off)
            cnt := Cast[int](f.jump_tables[jti].entries_len)
            for k in 0..cnt {
                if f.jt_entries[off + k].target == old_target {
                    f.jt_entries[off + k].target = new_target
                }
            }
            if f.jump_tables[jti].default_entry.target == old_target {
                f.jump_tables[jti].default_entry.target = new_target
            }
            Term.BrTable(index: index, jt_id: jt_id)
        }
        other { other }
    }
}

/// Inserts a dedicated single-successor preheader block for every natural loop header that lacks one.
/// Recomputes CFG/dominators if any preheader was added.
export InsertLoopPreheaders(a: &Arena, f: mut Func): WasmIrError!bool {
    var headers := List[BlockId].New(a)
    for i in 0..f.rpo_order.Len() {
        b := f.rpo_order[i]
        if b != EntryBlock && f.blocks[Cast[int](b)].is_loop_header {
            headers.Push(b) else { fail WasmIrError.Oom() }
        }
    }
    var inserted := false
    var entry_preds := List[BlockId].New(a)
    var ph_args := List[ValId].New(a)

    for hi_idx in 0..headers.Len() {
        h := headers[hi_idx]
        hi := Cast[int](h)
        entry_preds.Clear()
        poff := Cast[int](f.blocks[hi].preds_off)
        plen := Cast[int](f.blocks[hi].preds_len)
        for k in 0..plen {
            p := f.pred_pool[poff + k]
            if !f.Dominates(h, p) {
                entry_preds.Push(p) else { fail WasmIrError.Oom() }
            }
        }
        if entry_preds.Len() == 0 {
            continue
        }
        if entry_preds.Len() == 1 {
            p := entry_preds[0]
            pi := Cast[int](p)
            if f.blocks[pi].succs_len == 1 && !f.blocks[pi].is_loop_header &&
                f.blocks[pi].loop_depth < f.blocks[hi].loop_depth {
                continue
            }
        }
        // Create a dedicated preheader passing `h`'s block parameters through.
        ph := try f.NewBlock()
        ph_args.Clear()
        h_poff := Cast[int](f.blocks[hi].params_off)
        h_plen := Cast[int](f.blocks[hi].params_len)
        for pk in 0..h_plen {
            ty := f.ValType(f.param_pool[h_poff + pk])
            pv := try f.AddBlockParam(ph, ty)
            ph_args.Push(pv) else { fail WasmIrError.Oom() }
        }
        span := try f.PushArgs(ph_args.Items())
        f.blocks[Cast[int](ph)].term = Term.Jump(target: h, args_off: span.off, args_len: span.len)
        for ep in 0..entry_preds.Len() {
            RedirectTermTarget(f, entry_preds[ep], h, ph)
        }
        inserted = true
    }

    if inserted {
        try ComputeCfg(a, f)
    }
    return inserted
}

/// Finds the dedicated preheader of natural loop header `h`, or returns `NoBlock` if none exists.
export FindLoopPreheader(f: &Func, h: BlockId): BlockId {
    hi := Cast[int](h)
    if !f.blocks[hi].is_loop_header || h == EntryBlock {
        return NoBlock
    }
    var found := NoBlock
    poff := Cast[int](f.blocks[hi].preds_off)
    plen := Cast[int](f.blocks[hi].preds_len)
    for k in 0..plen {
        p := f.pred_pool[poff + k]
        if !f.Dominates(h, p) {
            if found != NoBlock && found != p {
                return NoBlock
            }
            found = p
        }
    }
    if found == NoBlock {
        return NoBlock
    }
    fi := Cast[int](found)
    if f.blocks[fi].succs_len != 1 || f.blocks[fi].is_loop_header ||
        f.blocks[fi].loop_depth >= f.blocks[hi].loop_depth {
        return NoBlock
    }
    return found
}

// Evaluates constant `cc` on 32-bit integers `(a, b)`.
EvalCmpI32(cc: u8, a: u32, b: u32): bool {
    sa := Trunc[i32](a)
    sb := Trunc[i32](b)
    return match cc {
        0 { a == b }
        1 { a != b }
        2 { sa < sb }
        3 { a < b }
        4 { sa > sb }
        5 { a > b }
        6 { sa <= sb }
        7 { a <= b }
        8 { sa >= sb }
        _ { a >= b }
    }
}

// Evaluates constant `cc` on 64-bit integers `(a, b)`.
EvalCmpI64(cc: u8, a: u64, b: u64): bool {
    sa := Trunc[i64](a)
    sb := Trunc[i64](b)
    return match cc {
        0 { a == b }
        1 { a != b }
        2 { sa < sb }
        3 { a < b }
        4 { sa > sb }
        5 { a > b }
        6 { sa <= sb }
        7 { a <= b }
        8 { sa >= sb }
        _ { a >= b }
    }
}

// Returns true iff two `args_pool` spans hold identical `ValId`s.
ArgSpansEqual(f: &Func, off1: u32, len1: u16, off2: u32, len2: u16): bool {
    if len1 != len2 {
        return false
    }
    s1 := Cast[int](off1)
    s2 := Cast[int](off2)
    for k in 0..Cast[int](len1) {
        if f.args_pool[s1 + k] != f.args_pool[s2 + k] {
            return false
        }
    }
    return true
}

// Returns constant `u32` payload if `v` is defined by a live `ConstI32`.
TryConstI32(f: &Func, v: ValId): ?u32 {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        return none
    }
    di := f.values[Cast[int](v)].def_inst
    if di == NoInst {
        return none
    }
    inst := &f.insts[Cast[int](di)]
    if inst.op == IrOp.ConstI32 && (inst.flags & InstFlagDead) == 0 {
        return some(Trunc[u32](inst.imm))
    }
    return none
}

// Returns constant `u64` payload if `v` is defined by a live `ConstI64`.
TryConstI64(f: &Func, v: ValId): ?u64 {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        return none
    }
    di := f.values[Cast[int](v)].def_inst
    if di == NoInst {
        return none
    }
    inst := &f.insts[Cast[int](di)]
    if inst.op == IrOp.ConstI64 && (inst.flags & InstFlagDead) == 0 {
        return some(inst.imm)
    }
    return none
}

/// Simplifies constant branches (`BrIf`, `BrCmp*`, `BrTable` -> `Jump`), folds identical branch arms,
/// prunes unreachable blocks, and merges trivial single-predecessor fallthrough blocks.
export SimplifyCfg(a: &Arena, f: mut Func): WasmIrError!bool {
    var any_changed := false
    for _ in 0..16 {
        var changed := false
        // 1. Fold constant / redundant terminators.
        for bi in 0..f.blocks.Len() {
            if f.blocks[bi].dead {
                continue
            }
            match f.blocks[bi].term {
                .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    if c := TryConstI32(&*f, cond) {
                        if c != 0 {
                            f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                        } else {
                            f.blocks[bi].term = Term.Jump(target: else_blk, args_off: else_args_off, args_len: else_args_len)
                        }
                        changed = true
                    } else if then_blk == else_blk && ArgSpansEqual(&*f, then_args_off, then_args_len, else_args_off, else_args_len) {
                        f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                        changed = true
                    }
                }
                .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    c1 := TryConstI32(&*f, lhs)
                    c2 := TryConstI32(&*f, rhs)
                    if v1 := c1 {
                        if v2 := c2 {
                            if EvalCmpI32(cc, v1, v2) {
                                f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                            } else {
                                f.blocks[bi].term = Term.Jump(target: else_blk, args_off: else_args_off, args_len: else_args_len)
                            }
                            changed = true
                        }
                    } else if then_blk == else_blk && ArgSpansEqual(&*f, then_args_off, then_args_len, else_args_off, else_args_len) {
                        f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                        changed = true
                    }
                }
                .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    c1 := TryConstI64(&*f, lhs)
                    c2 := TryConstI64(&*f, rhs)
                    if v1 := c1 {
                        if v2 := c2 {
                            if EvalCmpI64(cc, v1, v2) {
                                f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                            } else {
                                f.blocks[bi].term = Term.Jump(target: else_blk, args_off: else_args_off, args_len: else_args_len)
                            }
                            changed = true
                        }
                    } else if then_blk == else_blk && ArgSpansEqual(&*f, then_args_off, then_args_len, else_args_off, else_args_len) {
                        f.blocks[bi].term = Term.Jump(target: then_blk, args_off: then_args_off, args_len: then_args_len)
                        changed = true
                    }
                }
                .BrTable(index, jt_id) {
                    if idx := TryConstI32(&*f, index) {
                        jt := f.jump_tables[Cast[int](jt_id)]
                        entry := if idx < jt.entries_len {
                            f.jt_entries[Cast[int](jt.entries_off) + Cast[int](idx)]
                        } else {
                            jt.default_entry
                        }
                        f.blocks[bi].term = Term.Jump(target: entry.target, args_off: entry.args_off, args_len: entry.args_len)
                        changed = true
                    }
                }
                _ {}
            }
        }

        try RebuildEdges(a, f)
        if try PruneUnreachableBlocks(a, f) {
            changed = true
        }

        // 2. Merge single-predecessor fallthrough blocks `A -> B` (`A` ends in `Jump(B, args)`).
        var merged_any := false
        for bi in 0..f.blocks.Len() {
            if f.blocks[bi].dead {
                continue
            }
            match f.blocks[bi].term {
                .Jump(target, args_off, args_len) {
                    ti := Cast[int](target)
                    if target != EntryBlock && ti != bi && !f.blocks[ti].dead && f.blocks[ti].preds_len == 1 {
                        // Bind `B`'s block params to `args`.
                        p_off := Cast[int](f.blocks[ti].params_off)
                        p_len := Cast[int](f.blocks[ti].params_len)
                        a_off := Cast[int](args_off)
                        if p_len == Cast[int](args_len) {
                            for k in 0..p_len {
                                old_p := f.param_pool[p_off + k]
                                arg_v := f.args_pool[a_off + k]
                                f.SetAlias(old_p, arg_v)
                            }
                            var id := f.blocks[ti].first_inst
                            for id != NoInst {
                                nxt := f.insts[Cast[int](id)].next
                                f.MoveInstToBlockEnd(id, Trunc[BlockId](bi))
                                id = nxt
                            }
                            f.blocks[bi].term = f.blocks[ti].term
                            f.blocks[ti].term = Term.None
                            f.blocks[ti].dead = true
                            merged_any = true
                            changed = true
                        }
                    }
                }
                _ {}
            }
        }
        if merged_any {
            f.ApplyAliases()
        }
        if !changed {
            break
        }
        any_changed = true
    }
    try ComputeCfg(a, f)
    return any_changed
}
