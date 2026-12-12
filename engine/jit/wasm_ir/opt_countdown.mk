// Why: Testing the same countdown in every unrolled copy wastes branches.
// What: One unsigned trip-count guard for small, pure, bottom-tested loops.
// How: Execute the original iteration first. If the updated counter permits
// a full group, run the remaining copies without exits. Otherwise reuse
// the original branch, including its exact live-out arguments.

// Find a loop parameter fed by its own decrement and tested against zero.
// Checking the updated value preserves the wrapping first step when the
// initial counter is zero. An unrelated countdown cannot justify unrolling.
CountdownValue(f: &Func, block: BlockId, info: CondTermInfo, then_back: bool, back: u32): ?ValId {
    var next := info.lhs
    if info.kind == CondTermBrIf {
        if !then_back { return none }
    } else if info.kind == CondTermBrCmpI32 {
        if info.cc != (if then_back { CmpNe } else { CmpEq }) { return none }
        if (TryConstI32(f, info.rhs) else { 1 }) != 0 {
            if (TryConstI32(f, info.lhs) else { 1 }) != 0 { return none }
            next = info.rhs
        }
    } else {
        return none
    }
    if next == NoVal || int(next) >= f.values.Len() { return none }
    def := f.values[int(next)].def_inst
    if def == NoInst { return none }
    inst := f.insts[int(def)]
    if inst.block != block || (inst.flags & InstFlagDead) != 0 || inst.args_len != 2 {
        return none
    }
    base := f.args_pool[int(inst.args_off)]
    step := TryConstI32(f, f.args_pool[int(inst.args_off) + 1]) else { return none }
    if !(inst.op == IrOp.I32Sub && step == 1) && !(inst.op == IrOp.I32Add && step == (u32(0) -% 1)) {
        return none
    }
    params := f.BlockParams(block)
    for i in 0..params.Len() {
        if params[i] == base && f.args_pool[int(back) + i] == next {
            return some(next)
        }
    }
    return none
}

UnrollCountdown(
    a: &Arena, f: mut Func, header: BlockId, next: ValId, back: u32, factor: u32,
): WasmIrError!void {
    h := int(header)
    old_term := f.blocks[h].term
    n := f.values.Len()
    p := int(f.blocks[h].params_off)
    count := f.blocks[h].params_len
    var mapping := a.Slice[ValId](n) else { fail WasmIrError.Oom() }
    for i in 0..n { mapping[i] = Trunc[ValId](i) }
    var inputs := a.Slice[ValId](int(count)) else { fail WasmIrError.Oom() }
    var args := List[ValId].New(a)
    var extra := List[IrType].New(a)
    body := try f.NewBlock()
    tail := try f.NewBlock()
    reduce := FindReduction(&*f, header, back, next)
    // Map every loop parameter before replacing any of them. A backedge
    // can swap two values or pass an unchanged parameter through the loop.
    for step in 1..factor {
        for k in 0..int(count) {
            inputs[k] = MapUnrollVal(mapping[..], f.args_pool[int(back) + k])
        }
        if step == 1 {
            if acc := reduce {
                zero := try f.AppendInst(body, IrOp.ConstI32, IrType.I32, NoVals, acc.neutral, 0)
                inputs[acc.input] = f.InstResultAt(zero, 0)
            }
        }
        for k in 0..int(count) {
            mapping[int(f.param_pool[p + k])] = inputs[k]
        }
        try CloneLoopBlockInsts(f, header, body, mapping, mut args, mut extra)
    }
    if acc := reduce {
        parts := [acc.result, mapping[int(acc.result)]]
        combined := try f.AppendInst(body, acc.op, IrType.I32, &parts, 0, 0)
        mapping[int(acc.result)] = f.InstResultAt(combined, 0)
    }
    after := try MapUnrollArgSpan(f, mapping[..], back, count, mut args)
    f.blocks[int(body)].term = Term.Jump(target: header, args_off: after.off, args_len: after.len)
    f.blocks[int(tail)].term = old_term
    // At least one iteration must remain after the copies. Only the
    // original header can supply values used outside the loop.
    limit := try f.AppendInst(header, IrOp.ConstI32, IrType.I32, NoVals, u64(factor), 0)
    f.blocks[h].term = Term.BrCmpI32(
        cc: CmpGeU, lhs: next, rhs: f.InstResultAt(limit, 0),
        then_blk: body, then_args_off: 0, then_args_len: 0,
        else_blk: tail, else_args_off: 0, else_args_len: 0,
    )
}

// For a reduction a = a OP v, start the cloned iterations at the identity
// and combine their result with the header's result once. This shortens
// the dependency chain without changing the order of any other operation.
// Only wrapping, associative integer operators can be reassociated.
struct LoopReduction {
    input: int
    result: ValId
    op: IrOp
    neutral: u64
}

FindReduction(f: &Func, header: BlockId, back: u32, next: ValId): ?LoopReduction {
    params := f.BlockParams(header)
    for k in 0..params.Len() {
        result := f.args_pool[int(back) + k]
        if result == next { continue }
        id := f.values[int(result)].def_inst
        if id == NoInst { continue }
        inst := f.insts[int(id)]
        if inst.block != header || inst.args_len != 2 || inst.result != result { continue }
        neutral := match inst.op {
            .I32Add | .I32Xor | .I32Or { u64(0) }
            .I32Mul { u64(1) }
            .I32And { u64(0xFFFF_FFFF) }
            _ { continue }
        }
        param := params[k]
        args := f.InstArgs(id)
        if (args[0] == param) == (args[1] == param) { continue }
        // Another carried value may not depend on the accumulator, either
        // directly on an edge or through any other instruction in the loop.
        var independent := true
        for j in 0..params.Len() {
            arg := f.args_pool[int(back) + j]
            if j != k && (arg == param || arg == result) { independent = false }
        }
        var cur := f.blocks[int(header)].first_inst
        for cur != NoInst && independent {
            if cur != id {
                for arg in f.InstArgs(cur) {
                    if arg == param || arg == result { independent = false }
                }
            }
            cur = f.insts[int(cur)].next
        }
        if independent {
            return some(LoopReduction(input: k, result: result, op: inst.op, neutral: neutral))
        }
    }
    return none
}
