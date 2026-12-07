// Pure Triangle & Diamond If-Conversion (`opt_ifconv.mk`) for Helios-Wasm O2 SSA IR.
// Collapses strictly pure, non-trapping, side-effect-free small triangles (`H -> T -> M`, `H -> M`)
// and full diamonds (`H -> T -> M`, `H -> E -> M`) whose differing merge block parameters are GPR
// types (`I32`, `I64`, `Ref`) into branchless `IrOp.Select` (`cmov`) + `Term.Jump(M)` so subsequent
// `SimplifyCfg` merges `M` into `H` and enables 2x/4x loop unrolling (`RunUnroll`) with zero
// speculative loads, stores, divisions, calls, or traps.
// 100% pure safe Mk (zero unsafe).

const MaxIfConvArmInsts: u32 = 4
const MaxIfConvMergeParams: u16 = 4

// Returns true iff `inst` is strictly pure, never traps, has zero side effects, performs no
// memory/global/table/helper access, and defines at most one SSA result.
InstCanSpeculateIfConv(inst: &Inst): bool {
    if (inst.flags & InstFlagDead) != 0 || inst.results_extra_len != 0 {
        return false
    }
    if (inst.flags & InstFlagPure) == 0 {
        return false
    }
    if (inst.flags & (InstFlagMayTrap | InstFlagSideEffect | InstFlagMayGrowMem | InstFlagReadsMem | InstFlagReadsGlobal)) != 0 {
        return false
    }
    return match inst.op {
        .RefFunc |
            .LoadMemBase | .LoadMemSize | .BoundsCheck |
            .GlobalGet | .GlobalSet |
            .MemorySize | .MemoryGrow | .MemoryCopy | .MemoryFill | .MemoryInit | .DataDrop |
            .I32Load | .I64Load | .F32Load | .F64Load |
            .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U |
            .I64Load8S | .I64Load8U | .I64Load16S | .I64Load16U | .I64Load32S | .I64Load32U |
            .I32Store | .I64Store | .F32Store | .F64Store |
            .I32Store8 | .I32Store16 | .I64Store8 | .I64Store16 | .I64Store32 |
            .LoadIndexed | .StoreIndexed |
            .TableGet | .TableSet | .TableSize | .TableGrow | .TableFill | .TableCopy | .TableInit | .ElemDrop |
            .Call | .CallIndirect |
            .I32DivS | .I32DivU | .I32RemS | .I32RemU |
            .I64DivS | .I64DivU | .I64RemS | .I64RemU |
            .I32TruncF32S | .I32TruncF32U | .I32TruncF64S | .I32TruncF64U |
            .I64TruncF32S | .I64TruncF32U | .I64TruncF64S | .I64TruncF64U |
            .SimdLoad | .SimdStore | .SimdLoadSplat | .SimdLoadLane | .SimdStoreLane { false }
        _ { true }
    }
}

// Returns true iff `EmitSelectOp` lowers `IrOp.Select` of `ty` to branchless x86-64 `cmov` (GPR class).
IrTypeSupportsBranchlessSelect(ty: IrType): bool {
    return ty == IrType.I32 || ty == IrType.I64 || ty == IrType.Ref
}

// Marks `outside[v] = 1` if `v` is used in a block distinct from `v.def_block`.
MarkIfConvOutsideUse(f: &Func, v: ValId, use_blk: BlockId, outside: mut []u8) {
    if v == NoVal {
        return
    }
    vi := Cast[int](v)
    if vi < outside.Len() && f.values[vi].def_block != use_blk {
        outside[vi] = 1
    }
}

MarkIfConvOutsideSpan(f: &Func, off: u32, len: u16, use_blk: BlockId, outside: mut []u8) {
    args := f.ArgSlice(off, len)
    for k in 0..args.Len() {
        MarkIfConvOutsideUse(f, args[k], use_blk, outside)
    }
}

// Linear O(N) pre-pass: `outside[v] == 1` iff any live instruction or terminator in any live block
// other than `v.def_block` references `v`.
ComputeOutsideBlockUses(a: &Arena, f: &Func): WasmIrError![]u8 from a {
    nv := f.values.Len()
    var outside := a.Slice[u8](nv) else { fail WasmIrError.Oom() }
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        cur := Trunc[BlockId](bi)
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 {
                args := f.InstArgs(id)
                for ak in 0..args.Len() {
                    MarkIfConvOutsideUse(f, args[ak], cur, outside)
                }
            }
            id = inst.next
        }
        match f.blocks[bi].term {
            .None | .Trap(trap_kind: _) {}
            .Jump(target: _, args_off, args_len) {
                MarkIfConvOutsideSpan(f, args_off, args_len, cur, outside)
            }
            .BrIf(cond, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                MarkIfConvOutsideUse(f, cond, cur, outside)
                MarkIfConvOutsideSpan(f, then_args_off, then_args_len, cur, outside)
                MarkIfConvOutsideSpan(f, else_args_off, else_args_len, cur, outside)
            }
            .BrCmpI32(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                MarkIfConvOutsideUse(f, lhs, cur, outside)
                MarkIfConvOutsideUse(f, rhs, cur, outside)
                MarkIfConvOutsideSpan(f, then_args_off, then_args_len, cur, outside)
                MarkIfConvOutsideSpan(f, else_args_off, else_args_len, cur, outside)
            }
            .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                MarkIfConvOutsideUse(f, lhs, cur, outside)
                MarkIfConvOutsideUse(f, rhs, cur, outside)
                MarkIfConvOutsideSpan(f, then_args_off, then_args_len, cur, outside)
                MarkIfConvOutsideSpan(f, else_args_off, else_args_len, cur, outside)
            }
            .BrTable(index, jt_id) {
                MarkIfConvOutsideUse(f, index, cur, outside)
                if Cast[int](jt_id) < f.jump_tables.Len() {
                    entries := f.JumpTableEntries(jt_id)
                    for k in 0..entries.Len() {
                        MarkIfConvOutsideSpan(f, entries[k].args_off, entries[k].args_len, cur, outside)
                    }
                    de := f.jump_tables[Cast[int](jt_id)].default_entry
                    MarkIfConvOutsideSpan(f, de.args_off, de.args_len, cur, outside)
                }
            }
            .Return(vals_off, vals_len) {
                MarkIfConvOutsideSpan(f, vals_off, vals_len, cur, outside)
            }
            .ReturnCall(func_idx: _, args_off, args_len) {
                MarkIfConvOutsideSpan(f, args_off, args_len, cur, outside)
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                MarkIfConvOutsideUse(f, callee, cur, outside)
                MarkIfConvOutsideSpan(f, args_off, args_len, cur, outside)
            }
        }
    }
    return outside[..]
}

// Extracts unconditional `Term.Jump` target and branch-arg span, or `none`.
TermJumpTarget(term: Term): ?(target: BlockId, off: u32, len: u16) {
    return match term {
        .Jump(target, args_off, args_len) { some((target: target, off: args_off, len: args_len)) }
        _ { none }
    }
}

// Verifies that candidate arm `arm` has sole predecessor `header`, `<= MaxIfConvArmInsts` strictly
// pure non-trapping instructions, and zero values (params or inst results) used outside `arm`.
ArmIsEligibleForIfConv(f: &Func, arm: BlockId, header: BlockId, outside: []u8): bool {
    ai := Cast[int](arm)
    if arm == EntryBlock || arm == header || ai >= f.blocks.Len() || f.blocks[ai].dead {
        return false
    }
    if f.blocks[ai].is_loop_header || f.blocks[ai].preds_len != 1 {
        return false
    }
    preds := f.BlockPreds(arm)
    if preds.Len() != 1 || preds[0] != header {
        return false
    }
    params := f.BlockParams(arm)
    for pk in 0..params.Len() {
        pv := params[pk]
        if pv != NoVal && Cast[int](pv) < outside.Len() && outside[Cast[int](pv)] != 0 {
            return false
        }
    }
    var count: u32 = 0
    var id := f.blocks[ai].first_inst
    for id != NoInst {
        inst := &f.insts[Cast[int](id)]
        if (inst.flags & InstFlagDead) == 0 {
            count += 1
            if count > MaxIfConvArmInsts || !InstCanSpeculateIfConv(inst) {
                return false
            }
            rc := f.InstResultCount(id)
            for rk in 0..rc {
                rv := f.InstResultAt(id, rk)
                if rv != NoVal && Cast[int](rv) < outside.Len() && outside[Cast[int](rv)] != 0 {
                    return false
                }
            }
        }
        id = inst.next
    }
    return true
}

RemapArmVal(v: ValId, arm_params: []ValId, in_args: []ValId): ValId {
    for k in 0..arm_params.Len() {
        if arm_params[k] == v {
            return in_args[k]
        }
    }
    return v
}

// Copies a `ValId` slice from `f` into `out` (clearing `out` first) so subsequent `args_pool` mutations stay safe.
CopyValsInto(src: []ValId, out: mut List[ValId]): WasmIrError!void {
    out.Clear()
    for k in 0..src.Len() {
        out.Push(src[k]) else { fail WasmIrError.Oom() }
    }
}

// Moves all live instructions from `arm` to the end of `dst`, substituting any reference to `arm_params[k]`
// with its incoming branch argument `in_args[k]`.
HoistArmInsts(
    f: mut Func,
    arm: BlockId,
    dst: BlockId,
    arm_params: []ValId,
    in_args: []ValId,
    scratch: mut List[ValId],
): WasmIrError!void {
    var id := f.blocks[Cast[int](arm)].first_inst
    for id != NoInst {
        ii := Cast[int](id)
        nxt := f.insts[ii].next
        if arm_params.Len() > 0 && f.insts[ii].args_len > 0 {
            aoff := Cast[int](f.insts[ii].args_off)
            alen := Cast[int](f.insts[ii].args_len)
            var needs_remap := false
            for ak in 0..alen {
                ov := f.args_pool[aoff + ak]
                if RemapArmVal(ov, arm_params, in_args) != ov {
                    needs_remap = true
                    break
                }
            }
            if needs_remap {
                scratch.Clear()
                for ak in 0..alen {
                    rv := RemapArmVal(f.args_pool[aoff + ak], arm_params, in_args)
                    scratch.Push(rv) else { fail WasmIrError.Oom() }
                }
                span := try f.PushArgs(scratch.Items())
                f.insts[ii].args_off = span.off
                f.insts[ii].args_len = span.len
            }
        }
        f.MoveInstToBlockEnd(id, dst)
        id = nxt
    }
}

// Materializes a boolean `I32` condition `cond_v` for `info` at the end of `h`, avoiding redundant
// comparison / `I32Eqz` instructions when comparing an `I32` against 0 (setting `swap = true` to flip Select arms).
MaterializeIfConvCond(f: mut Func, h: BlockId, info: CondTermInfo): WasmIrError!(cond: ValId, swap: bool) {
    if info.kind == CondTermBrIf {
        v := info.lhs
        if v != NoVal && Cast[int](v) < f.values.Len() {
            di := f.values[Cast[int](v)].def_inst
            if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 &&
                f.insts[Cast[int](di)].op == IrOp.I32Eqz && f.insts[Cast[int](di)].args_len == 1 {
                inner := f.args_pool[Cast[int](f.insts[Cast[int](di)].args_off)]
                return (cond: inner, swap: true)
            }
        }
        return (cond: v, swap: false)
    }
    if info.kind == CondTermBrCmpI32 {
        if info.cc == CmpNe {
            if c := TryConstI32(&*f, info.rhs) {
                if c == 0 {
                    return (cond: info.lhs, swap: false)
                }
            }
            if c := TryConstI32(&*f, info.lhs) {
                if c == 0 {
                    return (cond: info.rhs, swap: false)
                }
            }
        } else if info.cc == CmpEq {
            if c := TryConstI32(&*f, info.rhs) {
                if c == 0 {
                    return (cond: info.lhs, swap: true)
                }
            }
            if c := TryConstI32(&*f, info.lhs) {
                if c == 0 {
                    return (cond: info.rhs, swap: true)
                }
            }
        }
        cmp_op := CmpCCToOp(info.cc, false)
        cargs: [2]ValId = [info.lhs, info.rhs]
        cid := try f.AppendInstFlags(h, cmp_op, IrType.I32, InstFlagPure, cargs[..], 0, 0)
        return (cond: f.insts[Cast[int](cid)].result, swap: false)
    }
    cmp_op := CmpCCToOp(info.cc, true)
    cargs: [2]ValId = [info.lhs, info.rhs]
    cid := try f.AppendInstFlags(h, cmp_op, IrType.I32, InstFlagPure, cargs[..], 0, 0)
    return (cond: f.insts[Cast[int](cid)].result, swap: false)
}

/// Converts eligible pure small triangles (`H -> T -> M`, `H -> M`) and full diamonds
/// (`H -> T -> M`, `H -> E -> M`) in `f` into branchless GPR `IrOp.Select` instructions and
/// `Term.Jump(M)`, recomputing CFG/dominators if any branch was collapsed.
export RunIfConvert(a: &Arena, f: mut Func): WasmIrError!bool {
    if f.rpo_order.Len() < 3 {
        return false
    }
    outside := try ComputeOutsideBlockUses(a, &*f)

    // Snapshot RPO order so block mutations during the scan are deterministic.
    var rpo_snap := List[BlockId].New(a)
    for ri in 0..f.rpo_order.Len() {
        rpo_snap.Push(f.rpo_order[ri]) else { fail WasmIrError.Oom() }
    }

    var t_params := List[ValId].New(a)
    var t_in_args := List[ValId].New(a)
    var e_params := List[ValId].New(a)
    var e_in_args := List[ValId].New(a)
    var t_out := List[ValId].New(a)
    var e_out := List[ValId].New(a)
    var m_types := List[IrType].New(a)
    var merged := List[ValId].New(a)
    var scratch := List[ValId].New(a)

    var any_changed := false
    for ri in 0..rpo_snap.Len() {
        h := rpo_snap[ri]
        hi := Cast[int](h)
        if f.blocks[hi].dead {
            continue
        }
        info := ExtractCondTerm(f.blocks[hi].term) else { continue }
        t := info.then_blk
        e := info.else_blk
        if t == e || t == h || e == h || t == EntryBlock || e == EntryBlock {
            continue
        }
        ti := Cast[int](t)
        ei := Cast[int](e)
        if ti >= f.blocks.Len() || ei >= f.blocks.Len() || f.blocks[ti].dead || f.blocks[ei].dead {
            continue
        }

        // Match Full Diamond, Triangle (then-arm), or Triangle (else-arm).
        var merge_blk := NoBlock
        var hoist_then := false
        var hoist_else := false
        var t_m_off: u32 = 0
        var t_m_len: u16 = 0
        var e_m_off: u32 = 0
        var e_m_len: u16 = 0

        t_ok := ArmIsEligibleForIfConv(&*f, t, h, outside)
        e_ok := ArmIsEligibleForIfConv(&*f, e, h, outside)
        t_jmp := if t_ok { TermJumpTarget(f.blocks[ti].term) } else { none }
        e_jmp := if e_ok { TermJumpTarget(f.blocks[ei].term) } else { none }

        if tj := t_jmp {
            if ej := e_jmp {
                if tj.target == ej.target && tj.target != h && tj.target != t && tj.target != e && tj.target != EntryBlock {
                    merge_blk = tj.target
                    hoist_then = true
                    hoist_else = true
                    t_m_off = tj.off
                    t_m_len = tj.len
                    e_m_off = ej.off
                    e_m_len = ej.len
                }
            }
            if merge_blk == NoBlock && tj.target == e {
                merge_blk = e
                hoist_then = true
                t_m_off = tj.off
                t_m_len = tj.len
                e_m_off = info.else_off
                e_m_len = info.else_len
            }
        }
        if merge_blk == NoBlock {
            if ej := e_jmp {
                if ej.target == t {
                    merge_blk = t
                    hoist_else = true
                    t_m_off = info.then_off
                    t_m_len = info.then_len
                    e_m_off = ej.off
                    e_m_len = ej.len
                }
            }
        }
        if merge_blk == NoBlock {
            continue
        }

        mi := Cast[int](merge_blk)
        if mi >= f.blocks.Len() || f.blocks[mi].dead {
            continue
        }
        m_plen := f.blocks[mi].params_len
        if m_plen > MaxIfConvMergeParams || t_m_len != m_plen || e_m_len != m_plen {
            continue
        }
        if hoist_then && f.blocks[ti].params_len != info.then_len {
            continue
        }
        if hoist_else && f.blocks[ei].params_len != info.else_len {
            continue
        }
        needed_insts: u32 = u32(m_plen) + 1
        if Cast[u32](f.insts.Len()) + needed_insts > f.max_insts {
            continue
        }

        // Snapshot arm params & incoming/outgoing edge args before checking types and mutating `f`.
        t_params.Clear()
        t_in_args.Clear()
        e_params.Clear()
        e_in_args.Clear()
        if hoist_then {
            try CopyValsInto(f.BlockParams(t), mut t_params)
            try CopyValsInto(f.ArgSlice(info.then_off, info.then_len), mut t_in_args)
        }
        if hoist_else {
            try CopyValsInto(f.BlockParams(e), mut e_params)
            try CopyValsInto(f.ArgSlice(info.else_off, info.else_len), mut e_in_args)
        }

        t_out.Clear()
        e_out.Clear()
        m_types.Clear()
        m_params := f.BlockParams(merge_blk)
        t_m_slice := f.ArgSlice(t_m_off, t_m_len)
        e_m_slice := f.ArgSlice(e_m_off, e_m_len)
        var all_select_ok := true
        var any_diff := false
        for k in 0..Cast[int](m_plen) {
            ty := f.ValType(m_params[k])
            tv := if hoist_then { RemapArmVal(t_m_slice[k], t_params.Items(), t_in_args.Items()) } else { t_m_slice[k] }
            ev := if hoist_else { RemapArmVal(e_m_slice[k], e_params.Items(), e_in_args.Items()) } else { e_m_slice[k] }
            if f.ValType(tv) != ty || f.ValType(ev) != ty {
                all_select_ok = false
                break
            }
            if tv != ev {
                if !IrTypeSupportsBranchlessSelect(ty) {
                    all_select_ok = false
                    break
                }
                any_diff = true
            }
            t_out.Push(tv) else { fail WasmIrError.Oom() }
            e_out.Push(ev) else { fail WasmIrError.Oom() }
            m_types.Push(ty) else { fail WasmIrError.Oom() }
        }
        if !all_select_ok {
            continue
        }

        // 1. Hoist strictly pure arm instructions into the end of `H`.
        if hoist_then {
            try HoistArmInsts(f, t, h, t_params.Items(), t_in_args.Items(), mut scratch)
        }
        if hoist_else {
            try HoistArmInsts(f, e, h, e_params.Items(), e_in_args.Items(), mut scratch)
        }

        // 2. Materialize boolean condition (only if at least one merge param differs) and emit GPR `Select`s.
        var cond_v := NoVal
        var swap_sel := false
        if any_diff {
            c_res := try MaterializeIfConvCond(f, h, info)
            cond_v = c_res.cond
            swap_sel = c_res.swap
        }

        merged.Clear()
        for k in 0..Cast[int](m_plen) {
            tv := t_out[k]
            ev := e_out[k]
            if tv == ev {
                merged.Push(tv) else { fail WasmIrError.Oom() }
            } else {
                sel_args: [3]ValId = if swap_sel { [cond_v, ev, tv] } else { [cond_v, tv, ev] }
                sel_id := try f.AppendInstFlags(h, IrOp.Select, m_types[k], InstFlagPure, sel_args[..], 0, 0)
                merged.Push(f.insts[Cast[int](sel_id)].result) else { fail WasmIrError.Oom() }
            }
        }

        // 3. Rewrite `H`'s terminator to `Jump(merge_blk, merged)` and kill hoisted arm block(s).
        m_span := try f.PushArgs(merged.Items())
        f.blocks[hi].term = Term.Jump(target: merge_blk, args_off: m_span.off, args_len: m_span.len)
        if hoist_then {
            f.blocks[ti].term = Term.None
            f.blocks[ti].dead = true
        }
        if hoist_else {
            f.blocks[ei].term = Term.None
            f.blocks[ei].dead = true
        }
        any_changed = true
    }

    if any_changed {
        try ComputeCfg(a, f)
    }
    return any_changed
}
