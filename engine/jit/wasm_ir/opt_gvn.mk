// Scoped dominator-tree Global Value Numbering (GVN) and `LoadMemBase`/`LoadMemSize`/`GlobalGet`
// redundancy elimination with exact forward memory-epoch and global-epoch dataflow tracking.

// Computes exact entry memory-epoch (`mem_in[b]`) and mutable-global-epoch (`glob_in[b]`)
// for every reachable block `b` via forward fixed-point dataflow over RPO.
// - Two blocks sharing the same `mem_in` have NO intervening `InstFlagMayGrowMem` on ANY path.
// - Two blocks sharing the same `glob_in` have NO intervening `GlobalSet`/`Call`/`CallIndirect` on ANY path.
ComputeMemGlobalEpochs(
    a: &Arena,
    f: &Func,
): WasmIrError!(mem_in: []u32, glob_in: []u32) from a {
    nb := f.blocks.Len()
    var has_grow := a.Slice[u8](nb) else { fail WasmIrError.Oom() }
    var has_gset := a.Slice[u8](nb) else { fail WasmIrError.Oom() }

    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagMayGrowMem) != 0 {
                has_grow[bi] = 1
            }
            if inst.op == IrOp.GlobalSet || inst.op == IrOp.Call || inst.op == IrOp.CallIndirect {
                has_gset[bi] = 1
            }
            id = inst.next
        }
    }

    mem_in := try SolveEpochDataflow(a, f, has_grow[..])
    glob_in := try SolveEpochDataflow(a, f, has_gset[..])
    return (mem_in: mem_in, glob_in: glob_in)
}

// Generic forward version dataflow: version 0 at entry, `1 + b` leaving a clobbering block `b`,
// `1 + nb + b` at any merge block where predecessors disagree.
SolveEpochDataflow(a: &Arena, f: &Func, clobbers: []u8): WasmIrError![]u32 from a {
    nb := f.blocks.Len()
    unvisited: u32 = 0xFFFF_FFFF
    var in_ver := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    var out_ver := a.Slice[u32](nb) else { fail WasmIrError.Oom() }
    for bi in 0..nb {
        in_ver[bi] = unvisited
        out_ver[bi] = unvisited
    }
    if nb == 0 || f.blocks[0].dead {
        return in_ver[..]
    }
    in_ver[0] = 0
    out_ver[0] = if clobbers[0] != 0 { 1 } else { 0 }

    var changed := true
    for changed {
        changed = false
        for ri in 1..f.rpo_order.Len() {
            b := f.rpo_order[ri]
            bi := Cast[int](b)
            preds := f.BlockPreds(b)
            var joined := unvisited
            var conflict := false
            for pk in 0..preds.Len() {
                pv := out_ver[Cast[int](preds[pk])]
                if pv == unvisited {
                    continue
                }
                if joined == unvisited {
                    joined = pv
                } else if joined != pv {
                    conflict = true
                }
            }
            if joined == unvisited {
                continue
            }
            new_in := if conflict { Trunc[u32](1 + nb + bi) } else { joined }
            new_out := if clobbers[bi] != 0 { Trunc[u32](1 + bi) } else { new_in }
            if new_in != in_ver[bi] || new_out != out_ver[bi] {
                in_ver[bi] = new_in
                out_ver[bi] = new_out
                changed = true
            }
        }
    }
    return in_ver[..]
}

// Canonical GVN expression key (supports 0..3 operands + op/ty/imm/imm2/epoch).
struct GvnKey {
    op_tag: u32
    ty_tag: u8
    nargs: u8
    epoch: u32
    a0: ValId
    a1: ValId
    a2: ValId
    imm2: u32
    imm: u64
}

GvnKey.Hash(&self): u64 {
    var h: u64 = 0x9E37_79B9_7F4A_7C15
    h = (h ^ u64(self.op_tag)) *% 0xBF58_476D_1CE4_E5B9
    h = (h ^ u64(self.ty_tag) ^ (u64(self.nargs) << 8) ^ (u64(self.epoch) << 16)) *% 0x94D0_49BB_1331_11EB
    h = (h ^ (u64(self.a0) | (u64(self.a1) << 32))) *% 0xBF58_476D_1CE4_E5B9
    h = (h ^ (u64(self.a2) | (u64(self.imm2) << 32))) *% 0x94D0_49BB_1331_11EB
    h = (h ^ self.imm) *% 0xBF58_476D_1CE4_E5B9
    return h ^ (h >> 31)
}

GvnKey.Equals(&self, other: &GvnKey): bool {
    return self.op_tag == other.op_tag &&
        self.ty_tag == other.ty_tag &&
        self.nargs == other.nargs &&
        self.epoch == other.epoch &&
        self.a0 == other.a0 &&
        self.a1 == other.a1 &&
        self.a2 == other.a2 &&
        self.imm2 == other.imm2 &&
        self.imm == other.imm
}

// Scoped undo-logged hash-table entry.
struct GvnEntry {
    key: GvnKey
    val: ValId
    prev_entry: i32
}

// Builds a GVN key if instruction `id` is eligible for GVN under `(mem_epoch, glob_epoch)`.
BuildGvnKey(f: &Func, id: InstId, mem_epoch: u32, glob_epoch: u32): ?GvnKey {
    inst := &f.insts[Cast[int](id)]
    if inst.result == NoVal || inst.results_extra_len != 0 {
        return none
    }
    var epoch: u32 = 0
    if inst.op == IrOp.LoadMemBase || inst.op == IrOp.LoadMemSize || inst.op == IrOp.MemorySize {
        epoch = mem_epoch
    } else if inst.op == IrOp.GlobalGet {
        if (inst.flags & InstFlagImmGlobal) == 0 {
            epoch = glob_epoch
        }
    } else if (inst.flags & InstFlagPure) == 0 {
        return none
    }

    args := f.InstArgs(id)
    if args.Len() > 3 {
        return none
    }
    var a0: ValId = if args.Len() >= 1 { f.ResolveVal(args[0]) } else { NoVal }
    var a1: ValId = if args.Len() >= 2 { f.ResolveVal(args[1]) } else { NoVal }
    a2: ValId = if args.Len() >= 3 { f.ResolveVal(args[2]) } else { NoVal }

    // Canonicalize commutative binary operands so `a + b` and `b + a` hash identically.
    if args.Len() == 2 && IsCommutative(inst.op) && a1 < a0 {
        tmp := a0
        a0 = a1
        a1 = tmp
    }
    return some(GvnKey(
        op_tag: OpTag(inst.op),
        ty_tag: inst.ty.Tag(),
        nargs: Trunc[u8](args.Len()),
        epoch: epoch,
        a0: a0,
        a1: a1,
        a2: a2,
        imm2: inst.imm2,
        imm: inst.imm,
    ))
}

/// Runs scoped dominator-tree Global Value Numbering (GVN) over `f`, deduplicating pure
/// expressions, immutable `GlobalGet`, and epoch-consistent `LoadMemBase`/`LoadMemSize`/mutable
/// `GlobalGet` across dominating blocks while strictly respecting `MayGrowMem` and `GlobalSet`/`Call` barriers.
export RunGvn(a: &Arena, f: mut Func): WasmIrError!bool {
    nb := f.blocks.Len()
    if nb == 0 || f.rpo_order.Len() == 0 {
        return false
    }

    epochs := try ComputeMemGlobalEpochs(a, &*f)

    // Build dominator-tree child adjacency list from `Block.idom`.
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

    // Scoped hash-bucket table with O(1) rollback per dominator-tree frame.
    var num_buckets: int = 256
    for num_buckets < f.insts.Len() * 2 && num_buckets < 65_536 {
        num_buckets = num_buckets * 2
    }
    bucket_mask := Trunc[u64](num_buckets - 1)
    var buckets := a.Slice[i32](num_buckets) else { fail WasmIrError.Oom() }
    for i in 0..num_buckets {
        buckets[i] = -1
    }
    var entries := List[GvnEntry].New(a)
    var undo_buckets := List[u32].New(a)

    // Explicit DFS stack over dominator tree: `(blk, next_child_idx, undo_mark)`.
    var stk_blk := List[BlockId].New(a)
    var stk_kid := List[u32].New(a)
    var stk_mark := List[u32].New(a)

    // Fresh local epoch generator above `1 + 2 * nb` so intra-block clobbers never collide with CFG epochs.
    var next_local_epoch: u32 = Trunc[u32](1 + 2 * nb + 1)
    var changed := false

    stk_blk.Push(EntryBlock) else { fail WasmIrError.Oom() }
    stk_kid.Push(0) else { fail WasmIrError.Oom() }
    stk_mark.Push(0) else { fail WasmIrError.Oom() }

    for stk_blk.Len() > 0 {
        top := stk_blk.Len() - 1
        b := stk_blk[top]
        k := stk_kid[top]
        bi := Cast[int](b)

        // First visit to `b`: scan its instructions and populate scoped table.
        if k == 0 {
            stk_mark[top] = Trunc[u32](undo_buckets.Len())
            var cur_mem_ep := epochs.mem_in[bi]
            var cur_glob_ep := epochs.glob_in[bi]
            var id := f.blocks[bi].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                inst_flags := f.insts[Cast[int](id)].flags
                inst_op := f.insts[Cast[int](id)].op
                if key := BuildGvnKey(&*f, id, cur_mem_ep, cur_glob_ep) {
                    bkt := Cast[int](key.Hash() & bucket_mask)
                    var hit := NoVal
                    var cur_e := buckets[bkt]
                    for cur_e >= 0 {
                        ent := &entries[Cast[int](cur_e)]
                        if ent.key.Equals(&key) {
                            hit = ent.val
                            break
                        }
                        cur_e = ent.prev_entry
                    }
                    if hit != NoVal {
                        rv := f.insts[Cast[int](id)].result
                        f.SetAlias(rv, hit)
                        f.RemoveInst(id)
                        changed = true
                    } else {
                        new_idx := Trunc[i32](entries.Len())
                        entries.Push(GvnEntry(
                            key: key,
                            val: f.insts[Cast[int](id)].result,
                            prev_entry: buckets[bkt],
                        )) else {
                            fail WasmIrError.Oom()
                        }
                        buckets[bkt] = new_idx
                        undo_buckets.Push(Trunc[u32](bkt)) else { fail WasmIrError.Oom() }
                    }
                }
                // Advance intra-block epochs on memory-grow or global-write barriers.
                if (inst_flags & InstFlagMayGrowMem) != 0 {
                    cur_mem_ep = next_local_epoch
                    next_local_epoch +%= 1
                }
                if inst_op == IrOp.GlobalSet || inst_op == IrOp.Call || inst_op == IrOp.CallIndirect {
                    cur_glob_ep = next_local_epoch
                    next_local_epoch +%= 1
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

        // Leaving `b`: unwind scoped GVN entries added in `b` in LIFO order.
        mark := Cast[int](stk_mark[top])
        for undo_buckets.Len() > mark {
            bkt := Cast[int](undo_buckets.Pop() else { break })
            head := buckets[bkt]
            if head >= 0 {
                buckets[bkt] = entries[Cast[int](head)].prev_entry
            }
        }
        _ = stk_blk.Pop()
        _ = stk_kid.Pop()
        _ = stk_mark.Pop()
    }

    if changed {
        f.ApplyAliases()
    }
    return changed
}
