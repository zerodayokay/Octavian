// Independent SSA, CFG, Cooper-Harvey-Kennedy dominance, and operand-type verifier for `Func`.
// Verifies every structural, control-flow, block-parameter, dominance, and instruction-signature
// invariant without trusting cached CFG/dominator metadata.

/// Verifies all SSA, CFG, dominance, and operand-type invariants of `f`, failing with a pinpoint
/// `WasmIrError` (`VerifyFailed`) on the first violation.
export VerifyFunc(f: &Func): WasmIrError!void {
    try VerifyFuncIn(f.arena, f)
}

/// Verifies `f` allocating scratch analysis buffers in `a` instead of `f`'s arena.
export VerifyFuncIn(a: &Arena, f: &Func): WasmIrError!void {
    nb := f.blocks.Len()
    nv := f.values.Len()
    ni := f.insts.Len()
    if nb == 0 || f.blocks[0].dead {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: EntryBlock, inst: NoInst, message: "entry block missing or dead")
    }

    // 1. Entry block params must match function signature `param_types`.
    entry_params := f.BlockParams(EntryBlock)
    if entry_params.Len() != f.param_types.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: EntryBlock, inst: NoInst, message: "entry block parameter count mismatches function signature")
    }
    for k in 0..entry_params.Len() {
        pv := entry_params[k]
        if pv == NoVal || Cast[int](pv) >= nv {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: EntryBlock, inst: NoInst, message: "entry block parameter id out of range")
        }
        if f.values[Cast[int](pv)].ty != f.param_types[k] {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: EntryBlock, inst: NoInst, message: "entry block parameter type mismatches function signature")
        }
    }

    // 2. Check all live blocks have valid terminators, valid targets, matching branch-arg counts/types,
    //    and collect independent successor/predecessor edge lists.
    var succ_off := a.Slice[u32](nb + 1) else { fail WasmIrError.Oom() }
    var succ_flat := List[BlockId].New(a)
    var pred_cnt := a.Slice[u32](nb) else { fail WasmIrError.Oom() }

    for bi in 0..nb {
        succ_off[bi] = Trunc[u32](succ_flat.Len())
        if f.blocks[bi].dead {
            continue
        }
        blk_id := Trunc[BlockId](bi)
        try VerifyBlockTermTargets(f, blk_id, mut succ_flat, pred_cnt)
        // Cross-check cached `succs` slice agrees with actual terminator successors.
        got_succs := f.BlockSuccs(blk_id)
        actual_start := Cast[int](succ_off[bi])
        actual_len := succ_flat.Len() - actual_start
        if got_succs.Len() != actual_len {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk_id, inst: NoInst, message: "cached successor count disagrees with terminator")
        }
        for k in 0..actual_len {
            if got_succs[k] != succ_flat[actual_start + k] {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk_id, inst: NoInst, message: "cached successor disagrees with terminator")
            }
        }
    }
    succ_off[nb] = Trunc[u32](succ_flat.Len())

    // Entry block must have 0 predecessors.
    if pred_cnt[0] != 0 {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: EntryBlock, inst: NoInst, message: "entry block has incoming predecessor edge")
    }
    for bi in 0..nb {
        if f.blocks[bi].dead {
            continue
        }
        if f.blocks[bi].preds_len != pred_cnt[bi] {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: Trunc[BlockId](bi), inst: NoInst, message: "cached predecessor count disagrees with CFG")
        }
    }

    // 3. Independent RPO + Cooper-Harvey-Kennedy dominator tree.
    var post := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    var visited := a.Slice[u8](nb) else { fail WasmIrError.Oom() }
    var dfs := List[u64].New(a)
    dfs.Push(u64(EntryBlock) << 32) else { fail WasmIrError.Oom() }
    visited[0] = 1
    var post_cnt := 0
    for dfs.Len() > 0 {
        top := dfs[dfs.Len() - 1]
        b := Trunc[BlockId](top >> 32)
        k := Trunc[u32](top)
        lo := succ_off[Cast[int](b)]
        hi := succ_off[Cast[int](b) + 1]
        if lo + k < hi {
            dfs[dfs.Len() - 1] = top +% 1
            s := succ_flat[Cast[int](lo + k)]
            si := Cast[int](s)
            if visited[si] == 0 {
                visited[si] = 1
                dfs.Push(u64(s) << 32) else { fail WasmIrError.Oom() }
            }
            continue
        }
        _ = dfs.Pop()
        post[post_cnt] = b
        post_cnt += 1
    }

    var rpo := a.Slice[BlockId](post_cnt) else { fail WasmIrError.Oom() }
    var rpo_idx := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        rpo_idx[bi] = NoIndex
    }
    for i in 0..post_cnt {
        b := post[post_cnt - 1 - i]
        rpo[i] = b
        rpo_idx[Cast[int](b)] = Trunc[u32](i)
    }

    // Build independent predecessor lists for reachable blocks.
    var pred_off := a.Slice[u32](nb + 1) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        pred_off[bi + 1] = pred_off[bi] + pred_cnt[bi]
    }
    var pred_flat := a.Slice[BlockId](Cast[int](pred_off[nb])) else { fail WasmIrError.Oom() }
    var pred_fill := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        pred_fill[bi] = pred_off[bi]
    }
    for bi in 0..nb {
        if f.blocks[bi].dead {
            continue
        }
        lo := Cast[int](succ_off[bi])
        hi := Cast[int](succ_off[bi + 1])
        for k in lo..hi {
            t := succ_flat[k]
            ti := Cast[int](t)
            pos := Cast[int](pred_fill[ti])
            pred_flat[pos] = Trunc[BlockId](bi)
            pred_fill[ti] += 1
        }
    }

    // Iterative CHK `idom`.
    var idom := a.Slice[BlockId](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        idom[bi] = NoBlock
    }
    idom[0] = EntryBlock
    var changed := true
    for changed {
        changed = false
        for i in 1..post_cnt {
            b := rpo[i]
            bi := Cast[int](b)
            lo := Cast[int](pred_off[bi])
            hi := Cast[int](pred_off[bi + 1])
            var new_idom := NoBlock
            for k in lo..hi {
                p := pred_flat[k]
                if idom[Cast[int](p)] != NoBlock {
                    new_idom = if new_idom == NoBlock { p } else { DomIntersect(idom[..], rpo_idx[..], p, new_idom) }
                }
            }
            if new_idom != NoBlock && new_idom != idom[bi] {
                idom[bi] = new_idom
                changed = true
            }
        }
    }

    // Pre/post timestamps for independent O(1) dominance check.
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
    var kfill := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        kfill[bi] = kid_at[bi]
    }
    for bi in 0..nb {
        d := idom[bi]
        if d != NoBlock && d != Trunc[BlockId](bi) {
            kids[Cast[int](kfill[Cast[int](d)])] = Trunc[BlockId](bi)
            kfill[Cast[int](d)] += 1
        }
    }
    var dom_pre := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var dom_post := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        dom_pre[bi] = NoIndex
        dom_post[bi] = NoIndex
    }
    dfs.Clear()
    dfs.Push(u64(EntryBlock) << 32) else { fail WasmIrError.Oom() }
    var clock: u32 = 0
    dom_pre[0] = clock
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
            dom_pre[Cast[int](c)] = clock
            clock += 1
            dfs.Push(u64(c) << 32) else { fail WasmIrError.Oom() }
            continue
        }
        _ = dfs.Pop()
        dom_post[Cast[int](b)] = clock
        clock += 1
    }

    // 4. Verify instruction lists, single-definition SSA values, and assign intra-block positions.
    var val_def_seen := a.Slice[u8](nv) else { fail WasmIrError.Oom() }
    var val_pos := a.Slice[u32](nv) else { fail WasmIrError.Oom() }
    var inst_pos := a.Slice[u32](ni) else { fail WasmIrError.Oom() }

    for i in 0..post_cnt {
        b := rpo[i]
        bi := Cast[int](b)
        params := f.BlockParams(b)
        for pk in 0..params.Len() {
            pv := params[pk]
            if pv == NoVal || Cast[int](pv) >= nv {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: NoInst, message: "block parameter ValId out of range")
            }
            vi := Cast[int](pv)
            if val_def_seen[vi] != 0 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: NoInst, message: "duplicate SSA definition for block parameter")
            }
            if f.values[vi].def_block != b || f.values[vi].def_inst != NoInst || f.values[vi].alias != NoVal {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: NoInst, message: "inconsistent ValInfo for block parameter")
            }
            val_def_seen[vi] = 1
            val_pos[vi] = 0
        }

        // Walk instruction linked list verifying prev/next pointers and count.
        var cur := f.blocks[bi].first_inst
        var prev := NoInst
        var count: u32 = 0
        for cur != NoInst {
            ci := Cast[int](cur)
            if ci >= ni {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "instruction id out of range")
            }
            if count > f.blocks[bi].inst_count + 1 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "cycle detected in block instruction list")
            }
            inst := &f.insts[ci]
            if (inst.flags & InstFlagDead) != 0 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "dead instruction still linked in block")
            }
            if inst.block != b || inst.prev != prev {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "broken doubly-linked instruction pointer")
            }
            count += 1
            inst_pos[ci] = count
            // Validate result ValId(s).
            if inst.ty == IrType.Void {
                if inst.result != NoVal || inst.results_extra_len != 0 {
                    fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "void instruction defines a result value")
                }
            } else {
                if inst.result == NoVal || Cast[int](inst.result) >= nv {
                    fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "non-void instruction missing valid result ValId")
                }
                r_cnt := f.InstResultCount(cur)
                for rk in 0..r_cnt {
                    rv := f.InstResultAt(cur, rk)
                    if rv == NoVal || Cast[int](rv) >= nv {
                        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "extra result ValId out of range")
                    }
                    rvi := Cast[int](rv)
                    if val_def_seen[rvi] != 0 {
                        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "duplicate SSA definition for instruction result")
                    }
                    if f.values[rvi].def_block != b || f.values[rvi].def_inst != cur || f.values[rvi].alias != NoVal {
                        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "inconsistent ValInfo for instruction result")
                    }
                    if rk == 0 && f.values[rvi].ty != inst.ty {
                        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: cur, message: "instruction result type mismatches ValInfo")
                    }
                    val_def_seen[rvi] = 1
                    val_pos[rvi] = count
                }
            }
            prev = cur
            cur = inst.next
        }
        if prev != f.blocks[bi].last_inst || count != f.blocks[bi].inst_count {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: NoInst, message: "block last_inst or inst_count mismatch")
        }
    }

    // 5. Verify dominance & operand signatures for every instruction and terminator in reachable blocks.
    for i in 0..post_cnt {
        b := rpo[i]
        bi := Cast[int](b)
        var cur := f.blocks[bi].first_inst
        for cur != NoInst {
            ci := Cast[int](cur)
            pos := inst_pos[ci]
            args := f.InstArgs(cur)
            for ak in 0..args.Len() {
                try VerifyUseDominated(f, args[ak], b, pos, cur, val_def_seen[..], val_pos[..], dom_pre[..], dom_post[..])
            }
            try VerifyInstSignature(f, b, cur)
            cur = f.insts[ci].next
        }
        term_pos := f.blocks[bi].inst_count + 1
        try VerifyTermUses(f, b, term_pos, val_def_seen[..], val_pos[..], dom_pre[..], dom_post[..])
    }
}

// Verifies that `v` is live, unaliased, defined in a reachable block, and strictly dominates `(use_blk, use_pos)`.
VerifyUseDominated(
    f: &Func,
    v: ValId,
    use_blk: BlockId,
    use_pos: u32,
    use_inst: InstId,
    val_def_seen: []u8,
    val_pos: []u32,
    dom_pre: []u32,
    dom_post: []u32,
): WasmIrError!void {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: use_blk, inst: use_inst, message: "operand ValId is NoVal or out of range")
    }
    vi := Cast[int](v)
    if val_def_seen[vi] == 0 {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: use_blk, inst: use_inst, message: "use of undefined or dead SSA value")
    }
    if f.values[vi].alias != NoVal {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: use_blk, inst: use_inst, message: "uncompacted value alias encountered during verify")
    }
    def_blk := f.values[vi].def_block
    if def_blk == use_blk {
        if val_pos[vi] >= use_pos {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: use_blk, inst: use_inst, message: "intra-block use does not follow definition")
        }
        return
    }
    dp := dom_pre[Cast[int](def_blk)]
    up := dom_pre[Cast[int](use_blk)]
    if dp == NoIndex || up == NoIndex || !(dp <= up && dom_post[Cast[int](use_blk)] <= dom_post[Cast[int](def_blk)]) {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: use_blk, inst: use_inst, message: "SSA value definition does not dominate use")
    }
}

// Checks branch target validity, branch arg counts & types, and populates `succ_flat` / `pred_cnt`.
VerifyBlockTermTargets(
    f: &Func,
    blk: BlockId,
    succ_flat: mut List[BlockId],
    pred_cnt: mut []u32,
): WasmIrError!void {
    term := f.blocks[Cast[int](blk)].term
    match term {
        .None {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "live block has Term.None")
        }
        .Trap(trap_kind: _) {}
        .Jump(target, args_off, args_len) {
            try VerifyBranchEdge(f, blk, target, args_off, args_len, succ_flat, pred_cnt)
        }
        .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if f.ValType(cond) != IrType.I32 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "BrIf condition must be I32")
            }
            try VerifyBranchEdge(f, blk, then_blk, then_args_off, then_args_len, succ_flat, pred_cnt)
            try VerifyBranchEdge(f, blk, else_blk, else_args_off, else_args_len, succ_flat, pred_cnt)
        }
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if cc > CmpGeU {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "invalid BrCmpI32 condition code")
            }
            if f.ValType(lhs) != IrType.I32 || f.ValType(rhs) != IrType.I32 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "BrCmpI32 operands must be I32")
            }
            try VerifyBranchEdge(f, blk, then_blk, then_args_off, then_args_len, succ_flat, pred_cnt)
            try VerifyBranchEdge(f, blk, else_blk, else_args_off, else_args_len, succ_flat, pred_cnt)
        }
        .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            if cc > CmpGeU {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "invalid BrCmpI64 condition code")
            }
            if f.ValType(lhs) != IrType.I64 || f.ValType(rhs) != IrType.I64 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "BrCmpI64 operands must be I64")
            }
            try VerifyBranchEdge(f, blk, then_blk, then_args_off, then_args_len, succ_flat, pred_cnt)
            try VerifyBranchEdge(f, blk, else_blk, else_args_off, else_args_len, succ_flat, pred_cnt)
        }
        .BrTable(index, jt_id) {
            if f.ValType(index) != IrType.I32 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "BrTable index must be I32")
            }
            if Cast[int](jt_id) >= f.jump_tables.Len() {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "BrTable jump_table id out of range")
            }
            entries := f.JumpTableEntries(jt_id)
            for k in 0..entries.Len() {
                e := entries[k]
                try VerifyBranchEdge(f, blk, e.target, e.args_off, e.args_len, succ_flat, pred_cnt)
            }
            def_e := f.jump_tables[Cast[int](jt_id)].default_entry
            try VerifyBranchEdge(f, blk, def_e.target, def_e.args_off, def_e.args_len, succ_flat, pred_cnt)
        }
        .Return(vals_off, vals_len) {
            if Cast[int](vals_len) != f.result_types.Len() {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "Return arity mismatches function result count")
            }
            vals := f.ArgSlice(vals_off, vals_len)
            for k in 0..vals.Len() {
                if f.ValType(vals[k]) != f.result_types[k] {
                    fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "Return value type mismatches function signature")
                }
            }
        }
        .ReturnCall(func_idx: _, args_off: _, args_len: _) {}
        .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off: _, args_len: _) {
            if f.ValType(callee) != IrType.I32 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: blk, inst: NoInst, message: "ReturnCallIndirect callee must be I32")
            }
        }
    }
}

VerifyBranchEdge(
    f: &Func,
    src: BlockId,
    target: BlockId,
    args_off: u32,
    args_len: u16,
    succ_flat: mut List[BlockId],
    pred_cnt: mut []u32,
): WasmIrError!void {
    ti := Cast[int](target)
    if ti >= f.blocks.Len() || f.blocks[ti].dead {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: src, inst: NoInst, message: "terminator branches to dead or out-of-range block")
    }
    target_params := f.BlockParams(target)
    if Cast[int](args_len) != target_params.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: src, inst: NoInst, message: "branch argument count mismatches target block params")
    }
    args := f.ArgSlice(args_off, args_len)
    for k in 0..args.Len() {
        if f.ValType(args[k]) != f.ValType(target_params[k]) {
            fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: src, inst: NoInst, message: "branch argument type mismatches target block param")
        }
    }
    succ_flat.Push(target) else { fail WasmIrError.Oom() }
    pred_cnt[ti] += 1
}

VerifyTermUses(
    f: &Func,
    blk: BlockId,
    term_pos: u32,
    val_def_seen: []u8,
    val_pos: []u32,
    dom_pre: []u32,
    dom_post: []u32,
): WasmIrError!void {
    term := f.blocks[Cast[int](blk)].term
    match term {
        .None | .Trap(trap_kind: _) {}
        .Jump(target: _, args_off, args_len) {
            try VerifyArgSpanDominated(f, args_off, args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .BrIf(cond, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            try VerifyUseDominated(f, cond, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, then_args_off, then_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, else_args_off, else_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .BrCmpI32(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            try VerifyUseDominated(f, lhs, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyUseDominated(f, rhs, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, then_args_off, then_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, else_args_off, else_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            try VerifyUseDominated(f, lhs, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyUseDominated(f, rhs, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, then_args_off, then_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, else_args_off, else_args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .BrTable(index, jt_id) {
            try VerifyUseDominated(f, index, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            entries := f.JumpTableEntries(jt_id)
            for k in 0..entries.Len() {
                try VerifyArgSpanDominated(f, entries[k].args_off, entries[k].args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
            }
            def_e := f.jump_tables[Cast[int](jt_id)].default_entry
            try VerifyArgSpanDominated(f, def_e.args_off, def_e.args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .Return(vals_off, vals_len) {
            try VerifyArgSpanDominated(f, vals_off, vals_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .ReturnCall(func_idx: _, args_off, args_len) {
            try VerifyArgSpanDominated(f, args_off, args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
        .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
            try VerifyUseDominated(f, callee, blk, term_pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
            try VerifyArgSpanDominated(f, args_off, args_len, blk, term_pos, val_def_seen, val_pos, dom_pre, dom_post)
        }
    }
}

VerifyArgSpanDominated(
    f: &Func,
    off: u32,
    len: u16,
    blk: BlockId,
    pos: u32,
    val_def_seen: []u8,
    val_pos: []u32,
    dom_pre: []u32,
    dom_post: []u32,
): WasmIrError!void {
    args := f.ArgSlice(off, len)
    for k in 0..args.Len() {
        try VerifyUseDominated(f, args[k], blk, pos, NoInst, val_def_seen, val_pos, dom_pre, dom_post)
    }
}

// Checks exact operand count, operand `IrType`s, result `IrType`, and constant-pool bounds for `inst`.
VerifyInstSignature(f: &Func, b: BlockId, id: InstId): WasmIrError!void {
    inst := &f.insts[Cast[int](id)]
    args := f.InstArgs(id)
    n := args.Len()

    match inst.op {
        .ConstI32 {
            try ExpectSig0(b, id, n, inst.ty, IrType.I32)
        }
        .ConstI64 | .LoadMemBase | .LoadMemSize {
            try ExpectSig0(b, id, n, inst.ty, IrType.I64)
        }
        .ConstF32 {
            try ExpectSig0(b, id, n, inst.ty, IrType.F32)
        }
        .ConstF64 {
            try ExpectSig0(b, id, n, inst.ty, IrType.F64)
        }
        .ConstV128 {
            try ExpectSig0(b, id, n, inst.ty, IrType.V128)
            if inst.imm >= Cast[u64](f.consts128.Len()) {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "ConstV128 pool index out of range")
            }
        }
        .ConstRefNull | .RefFunc {
            try ExpectSig0(b, id, n, inst.ty, IrType.Ref)
        }
        .GlobalGet {
            if n != 0 || inst.ty == IrType.Void {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "GlobalGet expects 0 args and non-void result")
            }
        }
        .GlobalSet {
            if n != 1 || inst.ty != IrType.Void {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "GlobalSet expects 1 arg and Void result")
            }
        }
        .MemorySize | .TableSize {
            try ExpectSig0(b, id, n, inst.ty, IrType.I32)
        }
        .DataDrop | .ElemDrop {
            try ExpectSig0(b, id, n, inst.ty, IrType.Void)
        }
        .BoundsCheck {
            try ExpectSig2(f, b, id, args, IrType.I32, IrType.I64, inst.ty, IrType.Void)
        }
        .MemoryGrow {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.I32)
        }
        .MemoryCopy | .MemoryFill | .MemoryInit | .TableCopy | .TableInit {
            try ExpectSig3(f, b, id, args, IrType.I32, IrType.I32, IrType.I32, inst.ty, IrType.Void)
        }
        .TableGet {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.Ref)
        }
        .TableSet {
            try ExpectSig2(f, b, id, args, IrType.I32, IrType.Ref, inst.ty, IrType.Void)
        }
        .TableGrow {
            try ExpectSig2(f, b, id, args, IrType.Ref, IrType.I32, inst.ty, IrType.I32)
        }
        .TableFill {
            try ExpectSig3(f, b, id, args, IrType.I32, IrType.Ref, IrType.I32, inst.ty, IrType.Void)
        }
        .RefIsNull {
            try ExpectSig1(f, b, id, args, IrType.Ref, inst.ty, IrType.I32)
        }
        .I32Load | .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I32, inst.ty, IrType.I32)
        }
        .I64Load | .I64Load8S | .I64Load8U | .I64Load16S | .I64Load16U | .I64Load32S | .I64Load32U {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I32, inst.ty, IrType.I64)
        }
        .F32Load {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I32, inst.ty, IrType.F32)
        }
        .F64Load {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I32, inst.ty, IrType.F64)
        }
        .I32Store | .I32Store8 | .I32Store16 {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.I32, inst.ty, IrType.Void)
        }
        .I64Store | .I64Store8 | .I64Store16 | .I64Store32 {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.I64, inst.ty, IrType.Void)
        }
        .F32Store {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.F32, inst.ty, IrType.Void)
        }
        .F64Store {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.F64, inst.ty, IrType.Void)
        }
        .AddrAdd {
            try ExpectSig2(f, b, id, args, IrType.I32, IrType.I32, inst.ty, IrType.I32)
        }
        .LoadIndexed {
            if n != 2 || f.ValType(args[0]) != IrType.I64 || f.ValType(args[1]) != IrType.I32 || inst.ty == IrType.Void {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "LoadIndexed expects [I64, I32] -> non-void")
            }
        }
        .StoreIndexed {
            if n != 3 || f.ValType(args[0]) != IrType.I64 || f.ValType(args[1]) != IrType.I32 || inst.ty != IrType.Void {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "StoreIndexed expects [I64, I32, val] -> Void")
            }
        }
        .Call {}
        .CallIndirect {
            if n < 1 || f.ValType(args[0]) != IrType.I32 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "CallIndirect arg 0 (callee) must be I32")
            }
        }
        .Select {
            if n != 3 || f.ValType(args[0]) != IrType.I32 || f.ValType(args[1]) != inst.ty || f.ValType(args[2]) != inst.ty {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "Select expects [I32, T, T] -> T")
            }
        }
        .Copy {
            if n != 1 || f.ValType(args[0]) != inst.ty {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "Copy expects [T] -> T")
            }
        }
        .I32Clz | .I32Ctz | .I32Popcnt | .I32Eqz | .I32Extend8S | .I32Extend16S {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.I32)
        }
        .I32Add | .I32Sub | .I32Mul | .I32DivS | .I32DivU | .I32RemS | .I32RemU |
            .I32And | .I32Or | .I32Xor | .I32Andn | .I32Shl | .I32ShrS | .I32ShrU | .I32Rotl | .I32Rotr |
            .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU | .I32LeS | .I32LeU | .I32GeS | .I32GeU |
            .I32MulHiU | .I32MulHiS {
            try ExpectSig2(f, b, id, args, IrType.I32, IrType.I32, inst.ty, IrType.I32)
        }
        .I64Clz | .I64Ctz | .I64Popcnt | .I64Extend8S | .I64Extend16S | .I64Extend32S {
            try ExpectSig1(f, b, id, args, IrType.I64, inst.ty, IrType.I64)
        }
        .I64Eqz | .I32WrapI64 {
            try ExpectSig1(f, b, id, args, IrType.I64, inst.ty, IrType.I32)
        }
        .I64Add | .I64Sub | .I64Mul | .I64DivS | .I64DivU | .I64RemS | .I64RemU |
            .I64And | .I64Or | .I64Xor | .I64Andn | .I64Shl | .I64ShrS | .I64ShrU | .I64Rotl | .I64Rotr |
            .I64MulHiU | .I64MulHiS {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I64, inst.ty, IrType.I64)
        }
        .I64Eq | .I64Ne | .I64LtS | .I64LtU | .I64GtS | .I64GtU | .I64LeS | .I64LeU | .I64GeS | .I64GeU {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I64, inst.ty, IrType.I32)
        }
        .F32Abs | .F32Neg | .F32Ceil | .F32Floor | .F32Trunc | .F32Nearest | .F32Sqrt {
            try ExpectSig1(f, b, id, args, IrType.F32, inst.ty, IrType.F32)
        }
        .F32Add | .F32Sub | .F32Mul | .F32Div | .F32Min | .F32Max | .F32Copysign {
            try ExpectSig2(f, b, id, args, IrType.F32, IrType.F32, inst.ty, IrType.F32)
        }
        .F32Eq | .F32Ne | .F32Lt | .F32Gt | .F32Le | .F32Ge {
            try ExpectSig2(f, b, id, args, IrType.F32, IrType.F32, inst.ty, IrType.I32)
        }
        .F64Abs | .F64Neg | .F64Ceil | .F64Floor | .F64Trunc | .F64Nearest | .F64Sqrt {
            try ExpectSig1(f, b, id, args, IrType.F64, inst.ty, IrType.F64)
        }
        .F64Add | .F64Sub | .F64Mul | .F64Div | .F64Min | .F64Max | .F64Copysign {
            try ExpectSig2(f, b, id, args, IrType.F64, IrType.F64, inst.ty, IrType.F64)
        }
        .F64Eq | .F64Ne | .F64Lt | .F64Gt | .F64Le | .F64Ge {
            try ExpectSig2(f, b, id, args, IrType.F64, IrType.F64, inst.ty, IrType.I32)
        }
        .I64ExtendI32S | .I64ExtendI32U {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.I64)
        }
        .I32TruncF32S | .I32TruncF32U | .I32TruncSatF32S | .I32TruncSatF32U | .I32ReinterpretF32 {
            try ExpectSig1(f, b, id, args, IrType.F32, inst.ty, IrType.I32)
        }
        .I32TruncF64S | .I32TruncF64U | .I32TruncSatF64S | .I32TruncSatF64U {
            try ExpectSig1(f, b, id, args, IrType.F64, inst.ty, IrType.I32)
        }
        .I64TruncF32S | .I64TruncF32U | .I64TruncSatF32S | .I64TruncSatF32U {
            try ExpectSig1(f, b, id, args, IrType.F32, inst.ty, IrType.I64)
        }
        .I64TruncF64S | .I64TruncF64U | .I64TruncSatF64S | .I64TruncSatF64U | .I64ReinterpretF64 {
            try ExpectSig1(f, b, id, args, IrType.F64, inst.ty, IrType.I64)
        }
        .F32ConvertI32S | .F32ConvertI32U | .F32ReinterpretI32 {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.F32)
        }
        .F32ConvertI64S | .F32ConvertI64U {
            try ExpectSig1(f, b, id, args, IrType.I64, inst.ty, IrType.F32)
        }
        .F32DemoteF64 {
            try ExpectSig1(f, b, id, args, IrType.F64, inst.ty, IrType.F32)
        }
        .F64ConvertI32S | .F64ConvertI32U {
            try ExpectSig1(f, b, id, args, IrType.I32, inst.ty, IrType.F64)
        }
        .F64ConvertI64S | .F64ConvertI64U | .F64ReinterpretI64 {
            try ExpectSig1(f, b, id, args, IrType.I64, inst.ty, IrType.F64)
        }
        .F64PromoteF32 {
            try ExpectSig1(f, b, id, args, IrType.F32, inst.ty, IrType.F64)
        }
        .SimdLoad | .SimdLoadSplat {
            try ExpectSig2(f, b, id, args, IrType.I64, IrType.I32, inst.ty, IrType.V128)
        }
        .SimdStore | .SimdStoreLane {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.V128, inst.ty, IrType.Void)
        }
        .SimdLoadLane {
            try ExpectSig3(f, b, id, args, IrType.I64, IrType.I32, IrType.V128, inst.ty, IrType.V128)
        }
        .SimdSplat {
            if n != 1 || inst.ty != IrType.V128 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "SimdSplat expects 1 scalar arg -> V128")
            }
        }
        .SimdExtractLane {
            if n != 1 || f.ValType(args[0]) != IrType.V128 || inst.ty == IrType.Void || inst.ty == IrType.V128 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "SimdExtractLane expects [V128] -> scalar")
            }
        }
        .SimdReplaceLane {
            if n != 2 || f.ValType(args[0]) != IrType.V128 || inst.ty != IrType.V128 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "SimdReplaceLane expects [V128, scalar] -> V128")
            }
        }
        .SimdShuffle {
            try ExpectSig2(f, b, id, args, IrType.V128, IrType.V128, inst.ty, IrType.V128)
            if inst.imm >= Cast[u64](f.consts128.Len()) {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "SimdShuffle const128_id out of range")
            }
        }
        .SimdUnary {
            try ExpectSig1(f, b, id, args, IrType.V128, inst.ty, IrType.V128)
        }
        .SimdBinary {
            try ExpectSig2(f, b, id, args, IrType.V128, IrType.V128, inst.ty, IrType.V128)
        }
        .SimdTernary {
            try ExpectSig3(f, b, id, args, IrType.V128, IrType.V128, IrType.V128, inst.ty, IrType.V128)
        }
        .SimdShift {
            try ExpectSig2(f, b, id, args, IrType.V128, IrType.I32, inst.ty, IrType.V128)
        }
        .SimdTest {
            try ExpectSig1(f, b, id, args, IrType.V128, inst.ty, IrType.I32)
        }
        .I32LeaScale {
            if inst.ty != IrType.I32 || (n != 1 && n != 2) || f.ValType(args[0]) != IrType.I32 ||
                (n == 2 && f.ValType(args[1]) != IrType.I32) {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "I32LeaScale expects 1 or 2 I32 args -> I32")
            }
            if inst.imm2 != 1 && inst.imm2 != 2 && inst.imm2 != 4 && inst.imm2 != 8 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "I32LeaScale scale must be 1, 2, 4, or 8")
            }
        }
        .I64LeaScale {
            if inst.ty != IrType.I64 || (n != 1 && n != 2) || f.ValType(args[0]) != IrType.I64 ||
                (n == 2 && f.ValType(args[1]) != IrType.I64) {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "I64LeaScale expects 1 or 2 I64 args -> I64")
            }
            if inst.imm2 != 1 && inst.imm2 != 2 && inst.imm2 != 4 && inst.imm2 != 8 {
                fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "I64LeaScale scale must be 1, 2, 4, or 8")
            }
        }
    }
}

ExpectSig0(b: BlockId, id: InstId, n: int, got_ty: IrType, want_ty: IrType): WasmIrError!void {
    if n != 0 || got_ty != want_ty {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "0-arg instruction signature mismatch")
    }
}

ExpectSig1(f: &Func, b: BlockId, id: InstId, args: []ValId, t0: IrType, got_ty: IrType, want_ty: IrType): WasmIrError!void {
    if args.Len() != 1 || f.ValType(args[0]) != t0 || got_ty != want_ty {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "1-arg instruction signature mismatch")
    }
}

ExpectSig2(
    f: &Func,
    b: BlockId,
    id: InstId,
    args: []ValId,
    t0: IrType,
    t1: IrType,
    got_ty: IrType,
    want_ty: IrType,
): WasmIrError!void {
    if args.Len() != 2 || f.ValType(args[0]) != t0 || f.ValType(args[1]) != t1 || got_ty != want_ty {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "2-arg instruction signature mismatch")
    }
}

ExpectSig3(
    f: &Func,
    b: BlockId,
    id: InstId,
    args: []ValId,
    t0: IrType,
    t1: IrType,
    t2: IrType,
    got_ty: IrType,
    want_ty: IrType,
): WasmIrError!void {
    if args.Len() != 3 || f.ValType(args[0]) != t0 || f.ValType(args[1]) != t1 || f.ValType(args[2]) != t2 || got_ty != want_ty {
        fail WasmIrError(kind: WasmIrErrorKind.VerifyFailed, block: b, inst: id, message: "3-arg instruction signature mismatch")
    }
}
