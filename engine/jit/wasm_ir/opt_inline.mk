// Small intra-module Wasm callee inlining directly into the caller's SSA-with-block-parameters graph.
// Prevents recursion via an active call-depth / inlined-callee guard, enforces instruction and block
// budgets, and cleanly remaps values, blocks, 128-bit constants, jump tables, and multi-value returns.

import oct_front.wasm

// Returns true iff `callee` contains any tail-call terminator (`ReturnCall` / `ReturnCallIndirect`).
HasTailCallTerm(callee: &Func): bool {
    for bi in 0..callee.blocks.Len() {
        if callee.blocks[bi].dead {
            continue
        }
        match callee.blocks[bi].term {
            .ReturnCall(func_idx: _, args_off: _, args_len: _) |
                .ReturnCallIndirect(type_idx: _, table_idx: _, callee: _, args_off: _, args_len: _) {
                return true
            }
            _ {}
        }
    }
    return false
}

// Remaps an `args_pool` span from `callee` through `val_map` and pushes it into `caller.args_pool`.
MapCalleeArgs(
    caller: mut Func,
    callee: &Func,
    val_map: []ValId,
    off: u32,
    len: u16,
    scratch: mut List[ValId],
): WasmIrError!(off: u32, len: u16) {
    scratch.Clear()
    src := callee.ArgSlice(off, len)
    for k in 0..src.Len() {
        v := src[k]
        mv := val_map[Cast[int](v)]
        scratch.Push(mv) else { fail WasmIrError.Oom() }
    }
    return try caller.PushArgs(scratch.Items())
}

// Splices `callee`'s SSA graph into `caller` at `call_id` (which sits in `call_blk`), returning `cont_blk`.
SpliceCalleeAtCall(
    a: &Arena,
    caller: mut Func,
    callee: &Func,
    call_blk: BlockId,
    call_id: InstId,
): WasmIrError!BlockId {
    // 1. Copy call arguments before modifying pools.
    var call_args := List[ValId].New(a)
    call_args.Extend(caller.InstArgs(call_id)) else { fail WasmIrError.Oom() }

    // 2. Create continuation block `cont_blk` holding all instructions after `call_id` and `call_blk`'s terminator.
    cont_blk := try caller.NewBlock()
    r_cnt := caller.InstResultCount(call_id)
    for rk in 0..r_cnt {
        old_res := caller.InstResultAt(call_id, rk)
        pv := try caller.AddBlockParam(cont_blk, caller.ValType(old_res))
        caller.SetAlias(old_res, pv)
    }

    // Move all instructions strictly after `call_id` into `cont_blk`.
    var move_id := caller.insts[Cast[int](call_id)].next
    for move_id != NoInst {
        nxt := caller.insts[Cast[int](move_id)].next
        caller.MoveInstToBlockEnd(move_id, cont_blk)
        move_id = nxt
    }
    caller.blocks[Cast[int](cont_blk)].term = caller.blocks[Cast[int](call_blk)].term
    caller.RemoveInst(call_id)

    // 3. Allocate cloned blocks and block-parameter mappings (`callee.EntryBlock` params map to `call_args`).
    nb_c := callee.blocks.Len()
    nv_c := callee.values.Len()
    var blk_map := a.Slice[BlockId](nb_c) else { fail WasmIrError.Oom() }
    var val_map := a.Slice[ValId](nv_c) else { fail WasmIrError.Oom() }
    for bi in 0..nb_c {
        blk_map[bi] = NoBlock
    }
    for vi in 0..nv_c {
        val_map[vi] = NoVal
    }

    // Map `callee.EntryBlock` params directly to `call_args`.
    c_entry_params := callee.BlockParams(EntryBlock)
    if c_entry_params.Len() != call_args.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: call_blk, inst: call_id, message: "inline callee parameter arity mismatch")
    }
    for pk in 0..c_entry_params.Len() {
        val_map[Cast[int](c_entry_params[pk])] = call_args[pk]
    }

    // Allocate caller blocks for every live callee block & clone non-entry block parameters.
    for bi in 0..nb_c {
        if callee.blocks[bi].dead {
            continue
        }
        dst_b := try caller.NewBlock()
        blk_map[bi] = dst_b
        if bi != 0 {
            cparams := callee.BlockParams(Trunc[BlockId](bi))
            for pk in 0..cparams.Len() {
                old_p := cparams[pk]
                new_p := try caller.AddBlockParam(dst_b, callee.ValType(old_p))
                val_map[Cast[int](old_p)] = new_p
            }
        }
    }

    // 4. Clone all 128-bit constants into `caller.consts128`.
    nc128 := callee.consts128.Len()
    var c128_map := a.Slice[Const128Id](nc128) else { fail WasmIrError.Oom() }
    for ci in 0..nc128 {
        c128_map[ci] = try caller.AddConst128(callee.consts128[ci])
    }

    // 5. Clone all live instructions in RPO order so every operand is already mapped in `val_map`.
    var scratch_args := List[ValId].New(a)
    var extra_tys := List[IrType].New(a)
    for ri in 0..callee.rpo_order.Len() {
        cb := callee.rpo_order[ri]
        cbi := Cast[int](cb)
        if callee.blocks[cbi].dead {
            continue
        }
        dst_b := blk_map[cbi]
        var cid := callee.blocks[cbi].first_inst
        for cid != NoInst {
            cinst := &callee.insts[Cast[int](cid)]
            scratch_args.Clear()
            cargs := callee.InstArgs(cid)
            for ak in 0..cargs.Len() {
                scratch_args.Push(val_map[Cast[int](cargs[ak])]) else { fail WasmIrError.Oom() }
            }
            var new_imm := cinst.imm
            if cinst.op == IrOp.ConstV128 || cinst.op == IrOp.SimdShuffle {
                new_imm = u64(c128_map[Cast[int](cinst.imm)])
            }
            extra_tys.Clear()
            c_rcnt := callee.InstResultCount(cid)
            for rk in 1..c_rcnt {
                extra_tys.Push(callee.ValType(callee.InstResultAt(cid, rk))) else { fail WasmIrError.Oom() }
            }
            new_id := try caller.AllocInst(
                dst_b,
                cinst.op,
                cinst.ty,
                cinst.flags,
                scratch_args.Items(),
                new_imm,
                cinst.imm2,
                extra_tys.Items(),
            )
            caller.LinkInstEnd(dst_b, new_id)
            for rk in 0..c_rcnt {
                old_r := callee.InstResultAt(cid, rk)
                val_map[Cast[int](old_r)] = caller.InstResultAt(new_id, rk)
            }
            cid = cinst.next
        }
    }

    // 6. Clone all terminators, rewriting `Return(vals)` -> `Jump(cont_blk, mapped_vals)`.
    var jt_scratch := List[JumpTableEntry].New(a)
    for ri in 0..callee.rpo_order.Len() {
        cb := callee.rpo_order[ri]
        cbi := Cast[int](cb)
        if callee.blocks[cbi].dead {
            continue
        }
        dst_b := blk_map[cbi]
        new_term := match callee.blocks[cbi].term {
            .None { Term.None }
            .Trap(trap_kind) { Term.Trap(trap_kind: trap_kind) }
            .Jump(target, args_off, args_len) {
                ma := try MapCalleeArgs(caller, callee, val_map[..], args_off, args_len, mut scratch_args)
                Term.Jump(target: blk_map[Cast[int](target)], args_off: ma.off, args_len: ma.len)
            }
            .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                ta := try MapCalleeArgs(caller, callee, val_map[..], then_args_off, then_args_len, mut scratch_args)
                ea := try MapCalleeArgs(caller, callee, val_map[..], else_args_off, else_args_len, mut scratch_args)
                Term.BrIf(
                    cond: val_map[Cast[int](cond)],
                    then_blk: blk_map[Cast[int](then_blk)],
                    then_args_off: ta.off,
                    then_args_len: ta.len,
                    else_blk: blk_map[Cast[int](else_blk)],
                    else_args_off: ea.off,
                    else_args_len: ea.len,
                )
            }
            .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                ta := try MapCalleeArgs(caller, callee, val_map[..], then_args_off, then_args_len, mut scratch_args)
                ea := try MapCalleeArgs(caller, callee, val_map[..], else_args_off, else_args_len, mut scratch_args)
                Term.BrCmpI32(
                    cc: cc,
                    lhs: val_map[Cast[int](lhs)],
                    rhs: val_map[Cast[int](rhs)],
                    then_blk: blk_map[Cast[int](then_blk)],
                    then_args_off: ta.off,
                    then_args_len: ta.len,
                    else_blk: blk_map[Cast[int](else_blk)],
                    else_args_off: ea.off,
                    else_args_len: ea.len,
                )
            }
            .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                ta := try MapCalleeArgs(caller, callee, val_map[..], then_args_off, then_args_len, mut scratch_args)
                ea := try MapCalleeArgs(caller, callee, val_map[..], else_args_off, else_args_len, mut scratch_args)
                Term.BrCmpI64(
                    cc: cc,
                    lhs: val_map[Cast[int](lhs)],
                    rhs: val_map[Cast[int](rhs)],
                    then_blk: blk_map[Cast[int](then_blk)],
                    then_args_off: ta.off,
                    then_args_len: ta.len,
                    else_blk: blk_map[Cast[int](else_blk)],
                    else_args_off: ea.off,
                    else_args_len: ea.len,
                )
            }
            .BrTable(index, jt_id) {
                jt_scratch.Clear()
                entries := callee.JumpTableEntries(jt_id)
                for k in 0..entries.Len() {
                    e := entries[k]
                    ea := try MapCalleeArgs(caller, callee, val_map[..], e.args_off, e.args_len, mut scratch_args)
                    jt_scratch.Push(JumpTableEntry(
                        target: blk_map[Cast[int](e.target)],
                        args_off: ea.off,
                        args_len: ea.len,
                    )) else {
                        fail WasmIrError.Oom()
                    }
                }
                def_e := callee.jump_tables[Cast[int](jt_id)].default_entry
                da := try MapCalleeArgs(caller, callee, val_map[..], def_e.args_off, def_e.args_len, mut scratch_args)
                new_def := JumpTableEntry(
                    target: blk_map[Cast[int](def_e.target)],
                    args_off: da.off,
                    args_len: da.len,
                )
                new_jt := try caller.AddJumpTable(jt_scratch.Items(), new_def)
                Term.BrTable(index: val_map[Cast[int](index)], jt_id: new_jt)
            }
            .Return(vals_off, vals_len) {
                ra := try MapCalleeArgs(caller, callee, val_map[..], vals_off, vals_len, mut scratch_args)
                Term.Jump(target: cont_blk, args_off: ra.off, args_len: ra.len)
            }
            .ReturnCall(func_idx, args_off, args_len) {
                ra := try MapCalleeArgs(caller, callee, val_map[..], args_off, args_len, mut scratch_args)
                Term.ReturnCall(func_idx: func_idx, args_off: ra.off, args_len: ra.len)
            }
            .ReturnCallIndirect(type_idx, table_idx, callee: cal_v, args_off, args_len) {
                ra := try MapCalleeArgs(caller, callee, val_map[..], args_off, args_len, mut scratch_args)
                Term.ReturnCallIndirect(
                    type_idx: type_idx,
                    table_idx: table_idx,
                    callee: val_map[Cast[int](cal_v)],
                    args_off: ra.off,
                    args_len: ra.len,
                )
            }
        }
        caller.blocks[Cast[int](dst_b)].term = new_term
    }

    // 7. Wire `call_blk` -> cloned callee entry block.
    caller.blocks[Cast[int](call_blk)].term = Term.Jump(target: blk_map[0], args_off: 0, args_len: 0)
    caller.ApplyAliases()
    return cont_blk
}

// Returns true iff `f` contains at least one live direct self-recursive `IrOp.Call(f.func_idx)`.
HasSelfCall(f: &Func): bool {
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 && inst.op == IrOp.Call && Trunc[u32](inst.imm) == f.func_idx {
                return true
            }
            id = inst.next
        }
    }
    return false
}

// Returns true iff `f` has loops, tail calls, `MemoryGrow`, or `CallIndirect` (excluded from self-inlining).
SelfInlineBlocked(f: &Func): bool {
    if HasTailCallTerm(f) {
        return true
    }
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        if f.blocks[bi].is_loop_header {
            return true
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 &&
                (inst.op == IrOp.MemoryGrow || inst.op == IrOp.CallIndirect) {
                return true
            }
            id = inst.next
        }
    }
    return false
}

// Returns true iff `f` has at least one reachable `Term.Return`.
HasAnyReturnTerm(f: &Func): bool {
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        match f.blocks[bi].term {
            .Return(vals_off: _, vals_len: _) { return true }
            _ {}
        }
    }
    return false
}

// Bounded self-recursion inlining for tiny acyclic recursive functions (e.g. `fib(n)`).
RunSelfInline(
    a: &Arena,
    f: mut Func,
    m: &wasm.WasmModule,
    opts: OptOptions,
): WasmIrError!bool {
    if opts.max_self_inline_depth == 0 || opts.max_self_inline_insts == 0 || opts.max_self_inline_blocks == 0 {
        return false
    }
    if f.func_idx < m.num_imported_funcs || Cast[int](f.defined_func_idx) >= m.codes.Len() {
        return false
    }
    if !HasSelfCall(&*f) || SelfInlineBlocked(&*f) {
        return false
    }
    if f.LiveInstCount() > opts.max_self_inline_insts || f.LiveBlockCount() > opts.max_self_inline_blocks {
        return false
    }

    sb_opts := BuildOptions(
        guarded_memory: f.guarded_memory,
        mem0_max_pages: f.mem0_max_pages,
        enable_inline_hints: false,
        max_insts: opts.max_self_inline_insts * 4 + 64,
        max_blocks: opts.max_self_inline_blocks * 4 + 16,
    )
    var self_callee := BuildFunc(a, m, f.defined_func_idx, sb_opts) else {
        return false
    }
    _ = SimplifyCfg(a, mut self_callee) else {
        return false
    }
    c_insts := self_callee.LiveInstCount()
    c_blks := self_callee.LiveBlockCount()
    if c_insts > opts.max_self_inline_insts || c_blks > opts.max_self_inline_blocks ||
        SelfInlineBlocked(&self_callee) || !HasAnyReturnTerm(&self_callee) {
        return false
    }
    total_cap := if opts.max_self_inline_total_insts < opts.max_func_insts {
        opts.max_self_inline_total_insts
    } else {
        opts.max_func_insts
    }

    var any_inlined := false
    for _ in 0..Cast[int](opts.max_self_inline_depth) {
        var inlined_round := false
        var snap_blks := List[BlockId].New(a)
        snap_blks.Extend(f.rpo_order.Items()) else { fail WasmIrError.Oom() }

        for bi_idx in 0..snap_blks.Len() {
            blk := snap_blks[bi_idx]
            if f.blocks[Cast[int](blk)].dead {
                continue
            }
            var cur_blk := blk
            var id := f.blocks[Cast[int](cur_blk)].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                if f.insts[Cast[int](id)].op != IrOp.Call || Trunc[u32](f.insts[Cast[int](id)].imm) != f.func_idx {
                    id = nxt
                    continue
                }
                if f.LiveInstCount() + c_insts > total_cap ||
                    c_insts > f.max_insts || Cast[u32](f.insts.Len()) > f.max_insts -% c_insts ||
                    c_blks +% 1 > f.max_blocks || Cast[u32](f.blocks.Len()) > f.max_blocks -% (c_blks +% 1) {
                    id = nxt
                    continue
                }
                cont_blk := try SpliceCalleeAtCall(a, f, &self_callee, cur_blk, id)
                inlined_round = true
                any_inlined = true
                // Continue scanning `cont_blk` so sibling self-calls in the same block expand in the same round.
                cur_blk = cont_blk
                id = f.blocks[Cast[int](cur_blk)].first_inst
            }
        }
        if !inlined_round {
            break
        }
        _ = try SimplifyCfg(a, f)
    }
    return any_inlined
}

/// Inlines small non-recursive intra-module Wasm callees directly into `f`, respecting
/// `max_inline_insts`, `max_inline_blocks`, `max_inline_depth`, and `max_func_insts`.
export RunInline(
    a: &Arena,
    f: mut Func,
    m: &wasm.WasmModule,
    opts: OptOptions,
): WasmIrError!bool {
    if opts.max_inline_depth == 0 || opts.max_inline_insts == 0 {
        return false
    }
    var any_inlined := false
    // Track function indices already expanded in this chain to block direct & mutual recursion.
    var forbidden := List[u32].New(a)
    forbidden.Push(f.func_idx) else { fail WasmIrError.Oom() }

    for _ in 0..Cast[int](opts.max_inline_depth) {
        var inlined_round := false
        var added_funcs := List[u32].New(a)

        // Snapshot current RPO blocks so splitting blocks during inlining stays deterministic.
        var snap_blks := List[BlockId].New(a)
        snap_blks.Extend(f.rpo_order.Items()) else { fail WasmIrError.Oom() }

        for bi_idx in 0..snap_blks.Len() {
            blk := snap_blks[bi_idx]
            if f.blocks[Cast[int](blk)].dead {
                continue
            }
            var cur_blk := blk
            var id := f.blocks[Cast[int](cur_blk)].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                if f.insts[Cast[int](id)].op != IrOp.Call {
                    id = nxt
                    continue
                }
                callee_func_idx := Trunc[u32](f.insts[Cast[int](id)].imm)
                if callee_func_idx < m.num_imported_funcs {
                    id = nxt
                    continue
                }
                var is_forbidden := false
                for fi in 0..forbidden.Len() {
                    if forbidden[fi] == callee_func_idx {
                        is_forbidden = true
                        break
                    }
                }
                if is_forbidden {
                    id = nxt
                    continue
                }
                callee_def_idx := callee_func_idx - m.num_imported_funcs
                if Cast[int](callee_def_idx) >= m.codes.Len() {
                    id = nxt
                    continue
                }
                b_opts := BuildOptions(
                    guarded_memory: f.guarded_memory,
                    mem0_max_pages: f.mem0_max_pages,
                    enable_inline_hints: false,
                    max_insts: opts.max_inline_insts * 4 + 64,
                    max_blocks: opts.max_inline_blocks * 4 + 16,
                )
                var callee := BuildFunc(a, m, callee_def_idx, b_opts) else {
                    id = nxt
                    continue
                }
                _ = SimplifyCfg(a, mut callee) else {
                    id = nxt
                    continue
                }
                c_insts := callee.LiveInstCount()
                c_blks := callee.LiveBlockCount()
                if c_insts > opts.max_inline_insts || c_blks > opts.max_inline_blocks || HasTailCallTerm(&callee) {
                    id = nxt
                    continue
                }
                if f.LiveInstCount() + c_insts > opts.max_func_insts ||
                    c_insts > f.max_insts || Cast[u32](f.insts.Len()) > f.max_insts -% c_insts ||
                    c_blks +% 1 > f.max_blocks || Cast[u32](f.blocks.Len()) > f.max_blocks -% (c_blks +% 1) {
                    id = nxt
                    continue
                }
                _ = try SpliceCalleeAtCall(a, f, &callee, cur_blk, id)
                added_funcs.Push(callee_func_idx) else { fail WasmIrError.Oom() }
                inlined_round = true
                any_inlined = true
                // Continuation block now holds remaining instructions of `cur_blk`; stop scanning old block.
                break
            }
        }

        if !inlined_round {
            break
        }
        forbidden.Extend(added_funcs.Items()) else { fail WasmIrError.Oom() }
        _ = try SimplifyCfg(a, f)
    }
    if try RunSelfInline(a, f, m, opts) {
        any_inlined = true
    }
    return any_inlined
}
