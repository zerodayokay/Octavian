// Loop-Invariant Code Motion (LICM): inserts dedicated loop preheaders and hoists
// loop-invariant pure expressions, `LoadMemBase`/`LoadMemSize` (in non-growing loops),
// and invariant `GlobalGet`s innermost-to-outermost. Never speculatively hoists trapping ops.

/// Hoists loop-invariant safe computations into dedicated loop preheaders across all natural loops.
export RunLicm(a: &Arena, f: mut Func): WasmIrError!bool {
    _ = try InsertLoopPreheaders(a, f)
    nb := f.blocks.Len()
    if nb == 0 || f.rpo_order.Len() == 0 {
        return false
    }

    // Collect natural loop headers sorted innermost-first (descending `loop_depth`, then descending `rpo_index`).
    var headers := List[BlockId].New(a)
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        if b != EntryBlock && f.blocks[Cast[int](b)].is_loop_header {
            headers.Push(b) else { fail WasmIrError.Oom() }
        }
    }
    if headers.Len() == 0 {
        return false
    }
    // Insertion sort by descending `(loop_depth, rpo_index)` (loop counts per function are small).
    for i in 1..headers.Len() {
        key_h := headers[i]
        key_d := f.blocks[Cast[int](key_h)].loop_depth
        key_r := f.blocks[Cast[int](key_h)].rpo_index
        var j := i
        for j > 0 {
            prev_h := headers[j - 1]
            prev_d := f.blocks[Cast[int](prev_h)].loop_depth
            prev_r := f.blocks[Cast[int](prev_h)].rpo_index
            if prev_d > key_d || (prev_d == key_d && prev_r >= key_r) {
                break
            }
            headers[j] = prev_h
            j -= 1
        }
        headers[j] = key_h
    }

    var in_loop := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var loop_blks := List[BlockId].New(a)
    var work := List[BlockId].New(a)
    var stamp: u32 = 0
    var any_hoisted := false

    for hi_idx in 0..headers.Len() {
        h := headers[hi_idx]
        ph := FindLoopPreheader(&*f, h)
        if ph == NoBlock {
            continue
        }

        // Collect all blocks belonging to `h`'s natural loop.
        stamp +%= 1
        loop_blks.Clear()
        work.Clear()
        in_loop[Cast[int](h)] = stamp
        preds := f.BlockPreds(h)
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
        // Order loop blocks in RPO so def-before-use chains hoist in a single sweep.
        for ri in 0..f.rpo_order.Len() {
            b := f.rpo_order[ri]
            if in_loop[Cast[int](b)] == stamp {
                loop_blks.Push(b) else { fail WasmIrError.Oom() }
            }
        }

        // Scan loop body for memory-grow and global-write clobbers.
        var loop_has_grow := false
        var loop_has_gwrite := false
        for li in 0..loop_blks.Len() {
            b := loop_blks[li]
            var id := f.blocks[Cast[int](b)].first_inst
            for id != NoInst {
                inst := &f.insts[Cast[int](id)]
                if (inst.flags & InstFlagMayGrowMem) != 0 {
                    loop_has_grow = true
                }
                if inst.op == IrOp.GlobalSet || inst.op == IrOp.Call || inst.op == IrOp.CallIndirect {
                    loop_has_gwrite = true
                }
                id = inst.next
            }
        }

        // Fixed-point hoist pass over the loop's blocks.
        var moved := true
        for moved {
            moved = false
            for li in 0..loop_blks.Len() {
                b := loop_blks[li]
                var id := f.blocks[Cast[int](b)].first_inst
                for id != NoInst {
                    nxt := f.insts[Cast[int](id)].next
                    if CanHoistInst(&*f, id, ph, in_loop[..], stamp, loop_has_grow, loop_has_gwrite) {
                        f.MoveInstToBlockEnd(id, ph)
                        moved = true
                        any_hoisted = true
                    }
                    id = nxt
                }
            }
        }
    }
    return any_hoisted
}

// Returns true iff instruction `id` is guaranteed trap-free, effect-free relative to the loop,
// and all of its operands are defined outside the loop dominating preheader `ph`.
CanHoistInst(
    f: &Func,
    id: InstId,
    ph: BlockId,
    in_loop: []u32,
    stamp: u32,
    loop_has_grow: bool,
    loop_has_gwrite: bool,
): bool {
    inst := &f.insts[Cast[int](id)]
    // NEVER speculatively hoist trapping, side-effecting, or memory-reading instructions!
    if (inst.flags & (InstFlagMayTrap | InstFlagSideEffect | InstFlagReadsMem)) != 0 {
        return false
    }
    var safe_op := false
    if (inst.flags & InstFlagPure) != 0 {
        safe_op = true
    } else if inst.op == IrOp.LoadMemBase || inst.op == IrOp.LoadMemSize || inst.op == IrOp.MemorySize {
        safe_op = !loop_has_grow
    } else if inst.op == IrOp.GlobalGet {
        safe_op = (inst.flags & InstFlagImmGlobal) != 0 || !loop_has_gwrite
    }
    if !safe_op {
        return false
    }

    // Every operand must be defined outside this loop and dominate `ph`.
    args := f.InstArgs(id)
    for k in 0..args.Len() {
        v := args[k]
        def_b := f.values[Cast[int](v)].def_block
        if in_loop[Cast[int](def_b)] == stamp || !f.Dominates(def_b, ph) {
            return false
        }
    }
    return true
}
