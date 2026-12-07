// Peak O2 Optimization Pipeline Driver (`OptimizeO2`), Compare-and-Branch Fusion,
// Trivial Block-Parameter Simplification, and Demand-Driven Aggressive Dead Code Elimination (ADCE).

import oct_front.wasm

/// Fuses `BrIf(Cmp(a, b))` and `BrIf(I32Eqz(Cmp(a, b)))` into `BrCmpI32` / `BrCmpI64`,
/// and folds `BrIf(I32Eqz(x), then, else)` -> `BrIf(x, else, then)`.
export FuseCompareBranches(f: mut Func): bool {
    var changed := false
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        match f.blocks[bi].term {
            .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                di := f.values[Cast[int](cond)].def_inst
                if di == NoInst || (f.insts[Cast[int](di)].flags & InstFlagDead) != 0 {
                    continue
                }
                op := f.insts[Cast[int](di)].op
                if cmp := OpToCmpCC(op) {
                    args := f.InstArgs(di)
                    if args.Len() == 2 {
                        lhs := args[0]
                        rhs := args[1]
                        if cmp.is_i64 {
                            f.blocks[bi].term = Term.BrCmpI64(
                                cc: cmp.cc,
                                lhs: lhs,
                                rhs: rhs,
                                then_blk: then_blk,
                                then_args_off: then_args_off,
                                then_args_len: then_args_len,
                                else_blk: else_blk,
                                else_args_off: else_args_off,
                                else_args_len: else_args_len,
                            )
                        } else {
                            f.blocks[bi].term = Term.BrCmpI32(
                                cc: cmp.cc,
                                lhs: lhs,
                                rhs: rhs,
                                then_blk: then_blk,
                                then_args_off: then_args_off,
                                then_args_len: then_args_len,
                                else_blk: else_blk,
                                else_args_off: else_args_off,
                                else_args_len: else_args_len,
                            )
                        }
                        changed = true
                    }
                } else if op == IrOp.I32Eqz {
                    eargs := f.InstArgs(di)
                    if eargs.Len() == 1 {
                        inner := eargs[0]
                        idi := f.values[Cast[int](inner)].def_inst
                        var fused := false
                        if idi != NoInst && (f.insts[Cast[int](idi)].flags & InstFlagDead) == 0 {
                            if cmp := OpToCmpCC(f.insts[Cast[int](idi)].op) {
                                cargs := f.InstArgs(idi)
                                if cargs.Len() == 2 {
                                    inv := InvertCmpCC(cmp.cc)
                                    lhs := cargs[0]
                                    rhs := cargs[1]
                                    if cmp.is_i64 {
                                        f.blocks[bi].term = Term.BrCmpI64(
                                            cc: inv,
                                            lhs: lhs,
                                            rhs: rhs,
                                            then_blk: then_blk,
                                            then_args_off: then_args_off,
                                            then_args_len: then_args_len,
                                            else_blk: else_blk,
                                            else_args_off: else_args_off,
                                            else_args_len: else_args_len,
                                        )
                                    } else {
                                        f.blocks[bi].term = Term.BrCmpI32(
                                            cc: inv,
                                            lhs: lhs,
                                            rhs: rhs,
                                            then_blk: then_blk,
                                            then_args_off: then_args_off,
                                            then_args_len: then_args_len,
                                            else_blk: else_blk,
                                            else_args_off: else_args_off,
                                            else_args_len: else_args_len,
                                        )
                                    }
                                    fused = true
                                    changed = true
                                }
                            }
                        }
                        if !fused {
                            f.blocks[bi].term = Term.BrIf(
                                cond: inner,
                                then_blk: else_blk,
                                then_args_off: else_args_off,
                                then_args_len: else_args_len,
                                else_blk: then_blk,
                                else_args_off: then_args_off,
                                else_args_len: then_args_len,
                            )
                            changed = true
                        }
                    }
                }
            }
            _ {}
        }
    }
    return changed
}

// Helper: folds one incoming branch edge `(target, args_off, args_len)` into `param_unique` / `param_conflict`.
AccumulateEdgeParams(
    f: &Func,
    target: BlockId,
    args_off: u32,
    args_len: u16,
    param_unique: mut []ValId,
    param_conflict: mut []u8,
) {
    ti := Cast[int](target)
    if ti == 0 || f.blocks[ti].dead {
        return
    }
    p_off := Cast[int](f.blocks[ti].params_off)
    p_len := Cast[int](f.blocks[ti].params_len)
    if p_len != Cast[int](args_len) {
        return
    }
    a_off := Cast[int](args_off)
    for k in 0..p_len {
        param_v := f.param_pool[p_off + k]
        arg_v := f.args_pool[a_off + k]
        if arg_v == param_v {
            continue
        }
        pvi := Cast[int](param_v)
        if param_conflict[pvi] != 0 {
            continue
        }
        if param_unique[pvi] == NoVal {
            param_unique[pvi] = arg_v
        } else if param_unique[pvi] != arg_v {
            param_conflict[pvi] = 1
        }
    }
}

/// Simplifies trivial SSA block parameters whose non-self incoming branch arguments all agree on a
/// single dominating `ValId` (Braun et al.).
export SimplifyTrivialBlockParams(a: &Arena, f: mut Func): WasmIrError!bool {
    nv := f.values.Len()
    if nv == 0 {
        return false
    }
    var param_unique := a.Slice[ValId](nv) else { fail WasmIrError.Oom() }
    var param_conflict := a.Slice[u8](nv) else { fail WasmIrError.Oom() }
    for vi in 0..nv {
        param_unique[vi] = NoVal
    }

    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        match f.blocks[bi].term {
            .Jump(target, args_off, args_len) {
                AccumulateEdgeParams(&*f, target, args_off, args_len, param_unique, param_conflict)
            }
            .BrIf(cond: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                AccumulateEdgeParams(&*f, then_blk, then_args_off, then_args_len, param_unique, param_conflict)
                AccumulateEdgeParams(&*f, else_blk, else_args_off, else_args_len, param_unique, param_conflict)
            }
            .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                AccumulateEdgeParams(&*f, then_blk, then_args_off, then_args_len, param_unique, param_conflict)
                AccumulateEdgeParams(&*f, else_blk, else_args_off, else_args_len, param_unique, param_conflict)
            }
            .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                AccumulateEdgeParams(&*f, then_blk, then_args_off, then_args_len, param_unique, param_conflict)
                AccumulateEdgeParams(&*f, else_blk, else_args_off, else_args_len, param_unique, param_conflict)
            }
            .BrTable(index: _, jt_id) {
                entries := f.JumpTableEntries(jt_id)
                for k in 0..entries.Len() {
                    e := entries[k]
                    AccumulateEdgeParams(&*f, e.target, e.args_off, e.args_len, param_unique, param_conflict)
                }
                def_e := f.jump_tables[Cast[int](jt_id)].default_entry
                AccumulateEdgeParams(&*f, def_e.target, def_e.args_off, def_e.args_len, param_unique, param_conflict)
            }
            _ {}
        }
    }

    var changed := false
    for ri in 1..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        p_off := Cast[int](f.blocks[bi].params_off)
        p_len := Cast[int](f.blocks[bi].params_len)
        for pk in 0..p_len {
            pv := f.param_pool[p_off + pk]
            pvi := Cast[int](pv)
            if param_conflict[pvi] == 0 && param_unique[pvi] != NoVal {
                u := param_unique[pvi]
                def_b := f.values[Cast[int](u)].def_block
                if def_b != b && f.Dominates(def_b, b) {
                    f.SetAlias(pv, u)
                    changed = true
                }
            }
        }
    }
    if changed {
        f.ApplyAliases()
    }
    return changed
}

// Rewrites an edge's `(args_off, args_len)` keeping only positions where `param_keep` is 1.
CompactEdgeArgs(
    f: mut Func,
    target: BlockId,
    args_off: u32,
    args_len: u16,
    blk_dropped: []u8,
    old_params_off: []u32,
    old_params_len: []u16,
    live_val: []u8,
    scratch: mut List[ValId],
): WasmIrError!(off: u32, len: u16) {
    ti := Cast[int](target)
    if ti == 0 || blk_dropped[ti] == 0 {
        return (off: args_off, len: args_len)
    }
    scratch.Clear()
    p_off := Cast[int](old_params_off[ti])
    p_len := Cast[int](old_params_len[ti])
    a_off := Cast[int](args_off)
    if p_len == Cast[int](args_len) {
        for k in 0..p_len {
            pv := f.param_pool[p_off + k]
            if live_val[Cast[int](pv)] != 0 {
                scratch.Push(f.args_pool[a_off + k]) else { fail WasmIrError.Oom() }
            }
        }
    }
    return try f.PushArgs(scratch.Items())
}

// Records one incoming branch edge `(src_args_off, src_args_len)` onto per-block edge list for demand-driven DCE.
struct IncomingEdgeArgs {
    args_off: u32
    args_len: u16
    next: i32
}

/// Demand-driven Aggressive Dead Code Elimination (ADCE): marks live values from side-effecting,
/// trapping, and terminator-control roots, removes dead pure instructions, and strips dead
/// (including dead loop-carried cycle) block parameters and their branch arguments.
export EliminateDeadCode(a: &Arena, f: mut Func): WasmIrError!bool {
    nb := f.blocks.Len()
    nv := f.values.Len()
    ni := f.insts.Len()
    if nb == 0 {
        return false
    }

    var live_val := a.Slice[u8](nv) else { fail WasmIrError.Oom() }
    var live_inst := a.Slice[u8](ni) else { fail WasmIrError.Oom() }
    var val_work := List[ValId].New(a)

    // Build per-target incoming branch-argument edge lists for demand-driven block-param propagation.
    var edge_head := a.Slice[i32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        edge_head[bi] = -1
    }
    var edges := List[IncomingEdgeArgs].New(a)

    // Helper closure-free push of an incoming edge targeting `dst`.
    for bi in 0..nb {
        if f.blocks[bi].dead {
            continue
        }
        // Seed live instructions with side effects or trap potential.
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            ii := Cast[int](id)
            inst := &f.insts[ii]
            if (inst.flags & (InstFlagSideEffect | InstFlagMayTrap)) != 0 {
                live_inst[ii] = 1
                args := f.InstArgs(id)
                for ak in 0..args.Len() {
                    av := args[ak]
                    if av != NoVal && live_val[Cast[int](av)] == 0 {
                        live_val[Cast[int](av)] = 1
                        val_work.Push(av) else { fail WasmIrError.Oom() }
                    }
                }
            }
            id = inst.next
        }
        // Seed terminator control/return operands and record incoming branch-arg edges.
        match f.blocks[bi].term {
            .None | .Trap(trap_kind: _) {}
            .Jump(target, args_off, args_len) {
                try PushIncomingEdge(mut edges, edge_head, target, args_off, args_len)
            }
            .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                try SeedVal(cond, live_val, mut val_work)
                try PushIncomingEdge(mut edges, edge_head, then_blk, then_args_off, then_args_len)
                try PushIncomingEdge(mut edges, edge_head, else_blk, else_args_off, else_args_len)
            }
            .BrCmpI32(cc: _, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                try SeedVal(lhs, live_val, mut val_work)
                try SeedVal(rhs, live_val, mut val_work)
                try PushIncomingEdge(mut edges, edge_head, then_blk, then_args_off, then_args_len)
                try PushIncomingEdge(mut edges, edge_head, else_blk, else_args_off, else_args_len)
            }
            .BrCmpI64(cc: _, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                try SeedVal(lhs, live_val, mut val_work)
                try SeedVal(rhs, live_val, mut val_work)
                try PushIncomingEdge(mut edges, edge_head, then_blk, then_args_off, then_args_len)
                try PushIncomingEdge(mut edges, edge_head, else_blk, else_args_off, else_args_len)
            }
            .BrTable(index, jt_id) {
                try SeedVal(index, live_val, mut val_work)
                entries := f.JumpTableEntries(jt_id)
                for k in 0..entries.Len() {
                    e := entries[k]
                    try PushIncomingEdge(mut edges, edge_head, e.target, e.args_off, e.args_len)
                }
                def_e := f.jump_tables[Cast[int](jt_id)].default_entry
                try PushIncomingEdge(mut edges, edge_head, def_e.target, def_e.args_off, def_e.args_len)
            }
            .Return(vals_off, vals_len) {
                rvals := f.ArgSlice(vals_off, vals_len)
                for k in 0..rvals.Len() {
                    try SeedVal(rvals[k], live_val, mut val_work)
                }
            }
            .ReturnCall(func_idx: _, args_off, args_len) {
                cvals := f.ArgSlice(args_off, args_len)
                for k in 0..cvals.Len() {
                    try SeedVal(cvals[k], live_val, mut val_work)
                }
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                try SeedVal(callee, live_val, mut val_work)
                cvals := f.ArgSlice(args_off, args_len)
                for k in 0..cvals.Len() {
                    try SeedVal(cvals[k], live_val, mut val_work)
                }
            }
        }
    }

    // Keep all EntryBlock function parameters live (signature ABI contract).
    entry_params := f.BlockParams(EntryBlock)
    for pk in 0..entry_params.Len() {
        live_val[Cast[int](entry_params[pk])] = 1
    }

    // Demand-driven backward worklist propagation.
    for val_work.Len() > 0 {
        v := val_work.Pop() else { break }
        info := f.values[Cast[int](v)]
        if info.def_inst != NoInst {
            di := Cast[int](info.def_inst)
            if live_inst[di] == 0 {
                live_inst[di] = 1
                args := f.InstArgs(info.def_inst)
                for ak in 0..args.Len() {
                    try SeedVal(args[ak], live_val, mut val_work)
                }
            }
        } else if info.def_block != EntryBlock {
            // Block parameter `result_idx` is live -> mark the corresponding branch arg on all incoming edges live.
            k := Cast[int](info.result_idx)
            var ei := edge_head[Cast[int](info.def_block)]
            for ei >= 0 {
                ed := edges[Cast[int](ei)]
                if k < Cast[int](ed.args_len) {
                    av := f.args_pool[Cast[int](ed.args_off) + k]
                    try SeedVal(av, live_val, mut val_work)
                }
                ei = ed.next
            }
        }
    }

    var changed := false

    // 1. Remove dead instructions.
    for bi in 0..nb {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            nxt := f.insts[Cast[int](id)].next
            if live_inst[Cast[int](id)] == 0 {
                f.RemoveInst(id)
                changed = true
            }
            id = nxt
        }
    }

    // 2. Strip unused block parameters from non-entry blocks and compact incoming edge args.
    var blk_dropped := a.Slice[u8](nb) else { fail WasmIrError.Oom() }
    var old_params_off := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var old_params_len := a.Slice[u16](nb) else { fail WasmIrError.Oom() }
    var any_param_dropped := false

    for bi in 1..nb {
        if f.blocks[bi].dead || f.blocks[bi].params_len == 0 {
            continue
        }
        p_off := Cast[int](f.blocks[bi].params_off)
        p_len := Cast[int](f.blocks[bi].params_len)
        var kept_cnt: u16 = 0
        for k in 0..p_len {
            if live_val[Cast[int](f.param_pool[p_off + k])] != 0 {
                kept_cnt += 1
            }
        }
        if kept_cnt < f.blocks[bi].params_len {
            blk_dropped[bi] = 1
            old_params_off[bi] = f.blocks[bi].params_off
            old_params_len[bi] = f.blocks[bi].params_len
            any_param_dropped = true
            changed = true
            // Copy kept params to a fresh slice of `param_pool` so `old_params_off` remains intact while rewriting edges!
            new_off := Trunc[u32](f.param_pool.Len())
            var new_idx: u16 = 0
            for k in 0..p_len {
                pv := f.param_pool[p_off + k]
                if live_val[Cast[int](pv)] != 0 {
                    f.param_pool.Push(pv) else { fail WasmIrError.Oom() }
                    f.values[Cast[int](pv)].result_idx = new_idx
                    new_idx += 1
                }
            }
            f.blocks[bi].params_off = new_off
            f.blocks[bi].params_len = kept_cnt
            f.blocks[bi].params_cap = kept_cnt
        }
    }

    if any_param_dropped {
        var scratch := List[ValId].New(a)
        for bi in 0..nb {
            if f.blocks[bi].dead {
                continue
            }
            f.blocks[bi].term = match f.blocks[bi].term {
                .Jump(target, args_off, args_len) {
                    na := try CompactEdgeArgs(f, target, args_off, args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    Term.Jump(target: target, args_off: na.off, args_len: na.len)
                }
                .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    ta := try CompactEdgeArgs(f, then_blk, then_args_off, then_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    ea := try CompactEdgeArgs(f, else_blk, else_args_off, else_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    Term.BrIf(
                        cond: cond,
                        then_blk: then_blk,
                        then_args_off: ta.off,
                        then_args_len: ta.len,
                        else_blk: else_blk,
                        else_args_off: ea.off,
                        else_args_len: ea.len,
                    )
                }
                .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    ta := try CompactEdgeArgs(f, then_blk, then_args_off, then_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    ea := try CompactEdgeArgs(f, else_blk, else_args_off, else_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    Term.BrCmpI32(
                        cc: cc,
                        lhs: lhs,
                        rhs: rhs,
                        then_blk: then_blk,
                        then_args_off: ta.off,
                        then_args_len: ta.len,
                        else_blk: else_blk,
                        else_args_off: ea.off,
                        else_args_len: ea.len,
                    )
                }
                .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    ta := try CompactEdgeArgs(f, then_blk, then_args_off, then_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    ea := try CompactEdgeArgs(f, else_blk, else_args_off, else_args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    Term.BrCmpI64(
                        cc: cc,
                        lhs: lhs,
                        rhs: rhs,
                        then_blk: then_blk,
                        then_args_off: ta.off,
                        then_args_len: ta.len,
                        else_blk: else_blk,
                        else_args_off: ea.off,
                        else_args_len: ea.len,
                    )
                }
                .BrTable(index, jt_id) {
                    jti := Cast[int](jt_id)
                    off := Cast[int](f.jump_tables[jti].entries_off)
                    cnt := Cast[int](f.jump_tables[jti].entries_len)
                    for k in 0..cnt {
                        e := f.jt_entries[off + k]
                        na := try CompactEdgeArgs(f, e.target, e.args_off, e.args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                        f.jt_entries[off + k] = JumpTableEntry(target: e.target, args_off: na.off, args_len: na.len)
                    }
                    def_e := f.jump_tables[jti].default_entry
                    da := try CompactEdgeArgs(f, def_e.target, def_e.args_off, def_e.args_len, blk_dropped[..], old_params_off[..], old_params_len[..], live_val[..], mut scratch)
                    f.jump_tables[jti].default_entry = JumpTableEntry(target: def_e.target, args_off: da.off, args_len: da.len)
                    Term.BrTable(index: index, jt_id: jt_id)
                }
                other { other }
            }
        }
    }
    return changed
}

SeedVal(v: ValId, live_val: mut []u8, work: mut List[ValId]): WasmIrError!void {
    if v != NoVal && Cast[int](v) < live_val.Len() && live_val[Cast[int](v)] == 0 {
        live_val[Cast[int](v)] = 1
        work.Push(v) else { fail WasmIrError.Oom() }
    }
}

PushIncomingEdge(
    edges: mut List[IncomingEdgeArgs],
    edge_head: mut []i32,
    target: BlockId,
    args_off: u32,
    args_len: u16,
): WasmIrError!void {
    ti := Cast[int](target)
    if ti >= edge_head.Len() {
        return
    }
    idx := Trunc[i32](edges.Len())
    edges.Push(IncomingEdgeArgs(args_off: args_off, args_len: args_len, next: edge_head[ti])) else {
        fail WasmIrError.Oom()
    }
    edge_head[ti] = idx
}

/// Runs the full Helios-Wasm O2 optimization pipeline on `f`:
/// 1. CFG cleanup + dominator/loop analysis
/// 2. Small-callee Wasm inlining
/// 3. Constant folding, algebraic identities, magic-multiply & LeaScale strength reduction, address folding
/// 4. Scoped dominator-tree GVN & `LoadMemBase`/`LoadMemSize`/`GlobalGet` CSE
/// 5. Loop-invariant code motion (LICM) into loop preheaders
/// 6. Bounds-check elimination (BCE) for non-guarded `Compact` mode
/// 7. Trivial block-parameter simplification, compare-branch fusion, ADCE, and final CFG cleanup
export OptimizeO2(
    a: &Arena,
    f: mut Func,
    m: &wasm.WasmModule,
    opts: OptOptions,
): WasmIrError!void {
    // Derive guaranteed minimum bytes for memory 0 from `m` if caller left `opts.mem0_min_bytes == 0`.
    var mem0_min_bytes := opts.mem0_min_bytes
    if mem0_min_bytes == 0 {
        if mt := m.MemTypeOf(0) {
            mem0_min_bytes = u64(mt.limits.min) * 65_536
        }
    }

    // 1. Initial CFG cleanup & dominator/loop tree.
    _ = try SimplifyCfg(a, f)
    if opts.verify_each_pass {
        try VerifyFuncIn(a, &*f)
    }

    // 2. Small-callee intra-module Wasm inlining.
    if opts.enable_inline {
        if try RunInline(a, f, m, opts) {
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    // 3. Constant folding, algebraic simplification, strength reduction, and address-mode folding.
    if opts.enable_fold || opts.enable_strength_red || opts.enable_addr_fold {
        if try RunFoldAndStrengthRed(f, opts) {
            _ = try SimplifyCfg(a, f)
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    // 4. Scoped dominator-tree GVN (deduplicates pure ops, `LoadMemBase`, `LoadMemSize`, `GlobalGet`).
    if opts.enable_gvn {
        if try RunGvn(a, f) {
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    // 5. Loop-invariant code motion into dedicated preheaders (followed by GVN to deduplicate hoisted ops).
    if opts.enable_licm {
        if try RunLicm(a, f) {
            if opts.enable_gvn {
                _ = try RunGvn(a, f)
            }
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    // 6. Bounds-check elimination (non-guarded `Compact` mode).
    if opts.enable_bce && !f.guarded_memory {
        if try RunBce(a, f, mem0_min_bytes) {
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    // 7. Pre-unroll cleanup (strip dead params/insts, fuse compare-branches, merge glue blocks),
    //    pure triangle/diamond if-conversion (`RunIfConvert`), and exact 2x/4x loop unrolling.
    if opts.enable_dce {
        _ = try SimplifyTrivialBlockParams(a, f)
    }
    if opts.enable_fold || opts.enable_strength_red || opts.enable_addr_fold {
        _ = try RunFoldAndStrengthRed(f, opts)
    }
    if opts.enable_br_cmp_fusion {
        _ = FuseCompareBranches(f)
    }
    _ = try SimplifyCfg(a, f)
    if opts.enable_dce {
        _ = try SimplifyTrivialBlockParams(a, f)
        _ = try EliminateDeadCode(a, f)
    }

    if opts.enable_ifconv {
        for _ in 0..2 {
            if !(try RunIfConvert(a, f)) {
                break
            }
            _ = try SimplifyCfg(a, f)
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
            if opts.enable_fold || opts.enable_strength_red || opts.enable_addr_fold {
                _ = try RunFoldAndStrengthRed(f, opts)
            }
            if opts.enable_br_cmp_fusion {
                _ = FuseCompareBranches(f)
            }
            _ = try SimplifyCfg(a, f)
            if opts.enable_dce {
                _ = try SimplifyTrivialBlockParams(a, f)
                _ = try EliminateDeadCode(a, f)
            }
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
        }
    }

    if opts.enable_unroll {
        if try RunUnroll(a, f) {
            _ = try SimplifyCfg(a, f)
            if opts.verify_each_pass {
                try VerifyFuncIn(a, &*f)
            }
            if opts.enable_fold || opts.enable_strength_red || opts.enable_addr_fold {
                _ = try RunFoldAndStrengthRed(f, opts)
            }
            if opts.enable_br_cmp_fusion {
                _ = FuseCompareBranches(f)
            }
            _ = try SimplifyCfg(a, f)
            if opts.enable_dce {
                _ = try SimplifyTrivialBlockParams(a, f)
                _ = try EliminateDeadCode(a, f)
            }
        }
    }

    try ComputeCfg(a, f)
    f.RecomputeUseCounts()
    if opts.verify_each_pass {
        try VerifyFuncIn(a, &*f)
    }
}
