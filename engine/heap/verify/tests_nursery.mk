// Why: verifies Cheney nursery copying, promotion/aging, remembered-set rebuilding, carded-store line scanning, stress modes, adaptive sizing, and single-pass verification.
// What: tests for nursery copying, `tiny-reserve` dirty-block fallback, `CardArrays` dirty-line scanning, stress flags, `NurseryBlocks` sizing, and `CheckWalkAndRememberedWithUnswept`.
// How: builds synthetic heaps with strings, objects, and large element arrays, runs nursery collections, and validates invariants with `walk` and `CheckRemembered`.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import walk
import word

/// The thin string's layout (01 T11) as `halo` repeats it, and an elements store of value words counted at byte 8.
const TThin: u16 = 135
const TElems: u16 = 210
const ObjBytes: u64 = 32

/// Registers the thin layout and the elements store beside `NewKit`'s.
RegisterGcTypes(types: mut trusted.InstanceTypeTable): vm.Error!void {
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    var thin := TypeDesc(TThin, 3, internal, 0, trusted.FieldKindRaw)
    thin.field_kinds = [trusted.FieldKindRaw, trusted.FieldKindRef32Hi, trusted.FieldKindRaw, 0, 0, 0, 0, 0]
    try types.Register(thin)
    var elems := TypeDesc(TElems, 1, internal, 0, trusted.FieldKindRaw)
    elems.var_count_offset = 8
    elems.var_unit = 8
    elems.var_kind = trusted.VarElements
    try types.Register(elems)
}

/// The agent's pieces a test drives, borrowed per call.
view struct Gc {
    a: &Arena
    c: &cage.Cage
    tbl: &vm.ReservationTable
    pool: &trusted.TrustedPool
    bt: mut trusted.BlockTable
    chunks: mut halo.ChunkPool
    old: mut halo.OldAllocator
    bctx: mut barrier.BarrierContext
    agent_cx: mut cx.Cx
    layouts: halo.Layouts
    vs: mut stack.VmStack
    ct: &trusted.CodeTable
    src: mut TestSource
    trem: mut halo.TrustedRemembered
    n: mut halo.Nursery
    cycle: mut halo.OldCycle
    large: mut halo.LargeAllocator
    shapes: &trusted.ShapeTable
    types: &trusted.InstanceTypeTable
    /// A helper's step failed; the tests assert it stays false (the asserts stay in test blocks, CS12).
    failed: bool
}

/// A nursery cell of `bytes` through the collecting allocator, word 0 alone written.
Gc.Alloc(mut self, bytes: u64, shape: u32, gc: u8): u32 {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    idx := self.n.Alloc(self.a, mut p, mut r, bytes, shape, 0, gc) else {
        self.failed = true
        return 0
    }
    return idx
}

/// A safepoint of the agent (`nursery-every-safepoint`); true when it collected.
Gc.Safepoint(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.Safepoint(self.a, mut p, mut r)
}

/// A collection that may refuse (CT6.3): true when it ran.
Gc.TryCollect(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    _ = self.n.Collect(self.a, mut p, mut r) else {
        return false
    }
    return true
}

/// One nursery collection, then HV1's walk and the generational check, both clean.
Gc.Collect(mut self): halo.CollectStats {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    stats := self.n.Collect(self.a, mut p, mut r) else {
        self.failed = true
        return NoStats()
    }
    if stats.unsized != 0 || (self.agent_cx.flags & cx.FlagIntegrity) != 0 || !self.HeapOk() {
        self.failed = true
    }
    return stats
}

/// HV1 after a collection: the cell walk and the generational check.
Gc.HeapOk(&self): bool {
    hooks := cx.NoVerifyHooks
    v := walk.HeapView(c: self.c, bt: &*self.bt, shapes: self.shapes, types: self.types, open_top: self.n.OpenTop(&*self.agent_cx), open_block: self.n.OpenBlock())
    rep := walk.Walk(self.a, &v, &hooks) else {
        return false
    }
    gr := CheckRemembered(self.a, self.c, &*self.bt, self.layouts, &*self.bctx) else {
        return false
    }
    return rep.Ok() && gr.Ok()
}

/// A 32-byte nursery object through the collecting allocator, word 1 empty, both slots `undefined`.
Gc.Obj(mut self, shape: u32, gc: u8): u32 {
    idx := self.Alloc(ObjBytes, shape, gc)
    if !self.bt.CellInitWord1(self.c, idx, ObjBytes, 0, 0) || !self.bt.CellStoreValue(self.c, idx, ObjBytes, 16, word.Undefined) || !self.bt.CellStoreValue(self.c, idx, ObjBytes, 24, word.Undefined) {
        self.failed = true
    }
    return idx
}

/// Slot `k` (0 or 1) of object `o`.
Gc.Slot(&self, o: u32, k: u64): word.Value {
    return self.bt.CellLoadValue(self.c, o, ObjBytes, 16 +% 8 *% k)
}

/// Sets slot `k` of nursery object `o` (an initializing store: no barrier, BR4).
Gc.SetSlot(mut self, o: u32, k: u64, w: word.Value) {
    if !self.bt.CellStoreValue(self.c, o, ObjBytes, 16 +% 8 *% k, w) {
        self.failed = true
    }
}

/// The object the VM-stack root cell at `fp`'s cell `k` names.
Gc.Root(&self, fp: u64, k: u64): u32 {
    return word.RefIndex(self.vs.ReadFrameCell(fp, k))
}

/// The stats of a collection that did not run.
NoStats(): halo.CollectStats {
    return halo.CollectStats(copied: 0, promoted: 0, pinned: 0, thin_shortcuts: 0, survived_bytes: 0, from_blocks: 0, to_blocks: 0, unsized: 0, traced: 0)
}

Obj(idx: u32): word.Value {
    return word.EncodeObjectUnchecked(idx)
}

State(bt: &trusted.BlockTable, idx: u32): u8 {
    return bt.LoadState(idx >> 12)
}

test "L2-03 NU3: Cheney copy with forwarding, aging, promotion, death; HV1's forwarded and remembered checks after each" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    fn_idx := try ct.AllocRayFunction(0, 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // A and B name each other; D is unreachable. The VM stack roots A, and a handle roots B.
    xa := g.Obj(shape, 0)
    xb := g.Obj(shape, 0)
    xd := g.Obj(shape, 0)
    g.SetSlot(xa, 0, Obj(xb))
    g.SetSlot(xb, 0, Obj(xa))
    g.SetSlot(xd, 1, Obj(xa))
    cells: [3]word.Value = [Obj(xa), word.Undefined, word.Undefined]
    fp := PushFrame(mut *g.vs, mut *g.agent_cx, fn_idx, 0, true, cells[..])
    g.src.words[0] = Obj(xb)
    g.agent_cx.pending = Obj(xb)
    from_block := xa >> 12

    // First collection: A and B are copied into a survivor block with `aged` (NU3), the roots and the copies' fields
    // rewritten (CT3.5, O6), D is not copied, and from-space is freed.
    s1 := g.Collect()
    Assert(s1.copied == 2 && s1.promoted == 0 && s1.survived_bytes == 2 * ObjBytes && s1.from_blocks == 1)
    a1 := g.Root(fp, stack.CellCallee)
    b1 := word.RefIndex(g.src.words[0])
    Assert(a1 != xa && b1 != xb && (a1 >> 12) != from_block && State(&*g.bt, a1) == trusted.BlockStateNursery)
    Assert(State(&*g.bt, xa) == trusted.BlockStateFree)
    Assert(word.RefIndex(g.Slot(a1, 0)) == b1 && word.RefIndex(g.Slot(b1, 0)) == a1)
    // `cx.pending` is a root rewritten in place (RT1), and the source's rewrite hook ran once (RT1).
    Assert(word.RefIndex(g.agent_cx.pending) == b1 && g.src.rewrites == 1 && !g.failed)
    Assert((g.bt.CellLoadGc(g.c, a1, ObjBytes) & cage.GcAged) != 0 && g.bt.CellLoadShapeId(g.c, a1, ObjBytes) == shape)
    Assert(g.n.CollectionCount() == 1 && g.n.BlockCount() == 1)

    // A cell allocated after the collection shares the survivor block, open for the mutator, and is young.
    xe := g.Obj(shape, 0)
    Assert((xe >> 12) == (a1 >> 12) && (g.bt.CellLoadGc(g.c, xe, ObjBytes) & cage.GcAged) == 0)
    g.SetSlot(a1, 1, Obj(xe))

    // Second collection: A and B, aged, are promoted into old space with `barrier` (NU3); E is copied and aged; A, now
    // old, names E in the nursery, so it is remembered (NU3's last clause), which the generational check confirms.
    s2 := g.Collect()
    Assert(s2.promoted == 2 && s2.copied == 1)
    a2 := g.Root(fp, stack.CellCallee)
    b2 := word.RefIndex(g.src.words[0])
    e2 := word.RefIndex(g.Slot(a2, 1))
    Assert(State(&*g.bt, a2) == trusted.BlockStateOldPrivate && State(&*g.bt, b2) == trusted.BlockStateOldPrivate && g.bt.HasStartBit(a2))
    Assert(State(&*g.bt, e2) == trusted.BlockStateNursery && word.RefIndex(g.Slot(b2, 0)) == a2)
    gc_a := g.bt.CellLoadGc(g.c, a2, ObjBytes)
    Assert((gc_a & cage.GcRemembered) != 0 && (gc_a & cage.GcAged) == 0 && g.bctx.RememberedLen() == 1 && g.bctx.GetRemembered(0) == a2)
    Assert((g.bt.CellLoadGc(g.c, b2, ObjBytes) & cage.GcBarrier) != 0)

    // Third: E is promoted too; A no longer names the nursery, so NU4 drops it from the remembered set and gives it
    // `barrier` back.
    s3 := g.Collect()
    Assert(s3.promoted == 1 && s3.copied == 0 && g.n.BlockCount() == 0)
    a3 := g.Root(fp, stack.CellCallee)
    gc_a3 := g.bt.CellLoadGc(g.c, a3, ObjBytes)
    Assert(a3 == a2 && (gc_a3 & cage.GcRemembered) == 0 && (gc_a3 & cage.GcBarrier) != 0 && g.bctx.RememberedLen() == 0)

    // HV1's seeded corruptions: an old cell naming a nursery cell without the barrier is reported unremembered, and a
    // `forwarded` bit outside a collection is reported by the walk.
    xf := g.Obj(shape, 0)
    Assert(g.bt.CellStoreValue(g.c, a3, ObjBytes, 24, Obj(xf)))
    gr := try CheckRemembered(&a, &c, &*g.bt, g.layouts, &*g.bctx)
    Assert(gr.failures == 1 && gr.first == a3 && gr.why == Unremembered.BitClear)
    Assert(g.bt.CellStoreValue(g.c, a3, ObjBytes, 24, word.Undefined))
    _ = g.bt.CellFetchOrGc(g.c, xf, ObjBytes, cage.GcForwarded)
    hooks := cx.NoVerifyHooks
    v := walk.HeapView(c: &c, bt: &*g.bt, shapes: &shapes, types: &types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    bad := try walk.Walk(&a, &v, &hooks)
    Assert(bad.fault == walk.Fault.Forwarded && bad.at == xf)
    _ = g.bt.CellFetchAndGc(g.c, xf, ObjBytes, 0xFF ^ cage.GcForwarded)
    Assert(g.HeapOk() && !g.failed)
}

test "L2-03 NU4 and BR3: the remembered set rebuilt; tiny-reserve's dirty-block fallback; pinned in-place promotion; thin short-cut" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    // CT6.3's tiny reserve: a 1-entry remembered set (BR3).
    var bctx := try barrier.BarrierContext.NewWithCaps(&a, &pool, 1, 1, 1, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    o1 := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, ObjBytes, shape, 0, none)
    o2 := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, ObjBytes, shape, 0, none)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)
    for o in [o1, o2] {
        g.SetSlot(o, 0, word.Undefined)
        g.SetSlot(o, 1, word.Undefined)
    }
    // The realm word 7 and trusted word 10 of the source hold the old cells (roots of a full collection only).
    g.src.words[7] = Obj(o1)
    g.src.words[10] = Obj(o2)

    // Two old cells take nursery references through the barrier: the first fills the 1-entry list, the second takes
    // BR3's fallback (`remembered`, the block's dirty flag, the overflow flag).
    x := g.Obj(shape, 0)
    y := g.Obj(shape, 0)
    Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, o1, ObjBytes, 16, Obj(x)))
    Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, o2, ObjBytes, 16, Obj(y)))
    Assert(g.bctx.RememberedLen() == 1 && g.bctx.HasOverflow() && (g.bt.LoadStateFlags(o2 >> 12).flags & trusted.BlockFlagDirty) != 0)
    Assert(g.HeapOk())

    // A pinned nursery object P naming a young Q, and a thin string T over a young flat F, rooted by handles (T11).
    p := g.Obj(shape, cage.GcPinned)
    q := g.Obj(shape, 0)
    g.SetSlot(p, 0, Obj(q))
    f := g.Obj(shape, 0)
    t := g.Alloc(ObjBytes, u32(TThin), 0)
    Assert(g.bt.CellStoreValue(g.c, t, ObjBytes, 8, 0) && g.bt.CellStoreRef32(g.c, t, ObjBytes, 20, f) && g.bt.CellStoreValue(g.c, t, ObjBytes, 24, 32))
    g.src.words[1] = Obj(p)
    g.src.words[2] = word.EncodeStringUnchecked(t)
    // A trusted word naming a young Z, listed by the runtime path that stored it (RT1's trusted remembered list).
    z := g.Obj(shape, 0)
    g.src.words[11] = Obj(z)
    g.trem.Add(TestTrustedRange, 2)
    p_block := p >> 12

    // The collection forwards both old cells' fields through the list and the dirty block, and NU4 re-remembers both
    // (the list holds one again; the other overflows into a dirty block again), which the generational check accepts.
    s := g.Collect()
    x1 := word.RefIndex(g.Slot(o1, 0))
    y1 := word.RefIndex(g.Slot(o2, 0))
    Assert(x1 != x && y1 != y && State(&*g.bt, x1) == trusted.BlockStateNursery && State(&*g.bt, y1) == trusted.BlockStateNursery)
    Assert((g.bt.CellLoadGc(g.c, o1, ObjBytes) & cage.GcRemembered) != 0 && (g.bt.CellLoadGc(g.c, o2, ObjBytes) & cage.GcRemembered) != 0)
    Assert(g.bctx.RememberedLen() == 1)
    // The pinned object kept its index; its block is old-private now, with P's start bit and `barrier`; P names Q's
    // copy, so P is remembered too (in the dirty-block fallback, the list being full), which clears its `barrier`
    // again (BR2 (c)).
    Assert(word.RefIndex(g.src.words[1]) == p && State(&*g.bt, p) == trusted.BlockStateOldPrivate && (p >> 12) == p_block && g.bt.HasStartBit(p))
    gc_p := g.bt.CellLoadGc(g.c, p, ObjBytes)
    Assert((gc_p & cage.GcRemembered) != 0 && (gc_p & cage.GcBarrier) == 0 && s.pinned == 1)
    Assert(State(&*g.bt, word.RefIndex(g.Slot(p, 0))) == trusted.BlockStateNursery)
    // The thin string was short-cut: the handle names F's copy, keeping its string tag, and T was not copied.
    Assert(s.thin_shortcuts == 1 && word.IsString(g.src.words[2]) && word.RefIndex(g.src.words[2]) != t && g.bt.CellLoadShapeId(g.c, word.RefIndex(g.src.words[2]), ObjBytes) == shape)
    Assert(s.copied == 5 && s.promoted == 0)
    // The listed trusted word was forwarded to Z's survivor and stays listed (NU4's rebuild of the list).
    z1 := word.RefIndex(g.src.words[11])
    Assert(z1 != z && State(&*g.bt, z1) == trusted.BlockStateNursery && g.trem.Len() == 1 && !g.failed)

    // Next collection: everything young is promoted, so NU4 drops every remembered cell and the trusted words stay
    // unscanned (a nursery collection reaches them only through the trusted remembered list, RT1).
    s2 := g.Collect()
    Assert(s2.promoted == 5 && g.bctx.RememberedLen() == 0 && g.trem.Len() == 0)
    Assert(State(&*g.bt, word.RefIndex(g.src.words[11])) == trusted.BlockStateOldPrivate)
    for o in [o1, o2, p] {
        gc_o := g.bt.CellLoadGc(g.c, o, ObjBytes)
        Assert((gc_o & cage.GcRemembered) == 0 && (gc_o & cage.GcBarrier) != 0)
    }
    Assert(word.RefIndex(g.src.words[7]) == o1 && word.RefIndex(g.src.words[10]) == o2 && !g.failed)
}

test "L2-03 BR6: young references in a 1 MiB store are scanned by their dirty lines only" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var large := halo.LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)

    // A 1 MiB store of 131070 value words (zero bits: the double +0, a valid value).
    bytes: u64 = 1_048_576
    count := Trunc[u32]((bytes -% 16) >> 3)
    l := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, bytes, u32(TElems), 0, false, none)
    Assert(bt.CellStoreRef32(&c, l, bytes, 8, count))
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)
    g.src.words[8] = Obj(l)
    x := g.Obj(shape, 0)
    y := g.Obj(shape, 0)
    near: u64 = 16 + 8 * 10
    far: u64 = bytes - 8 * 3
    Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, l, bytes, near, Obj(x)))
    Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, l, bytes, far, Obj(y)))
    Assert(g.bctx.HasCards(l) && g.bctx.RememberedLen() == 1)

    // The collection scans the two dirty 256-byte lines (64 value words at most) and the two copies (four fields
    // each), never the store's other 131000-odd words (BR6's check).
    s := g.Collect()
    Assert(s.copied == 2 && s.traced <= 64 + 8)
    x1 := word.RefIndex(g.bt.CellLoadValue(g.c, l, bytes, near))
    y1 := word.RefIndex(g.bt.CellLoadValue(g.c, l, bytes, far))
    Assert(x1 != x && y1 != y && State(&*g.bt, x1) == trusted.BlockStateNursery)
    // The store keeps `barrier` (BR6), is listed again and its two lines are dirty again: a second collection visits
    // them alone and promotes both.
    Assert((g.bt.CellLoadGc(g.c, l, bytes) & cage.GcBarrier) != 0 && g.bctx.RememberedLen() == 1)
    s2 := g.Collect()
    Assert(s2.promoted == 2 && s2.traced <= 64 + 8 && g.bctx.RememberedLen() == 0 && !g.failed)
}

/// Allocates `count` objects through the collecting allocator under the agent's stress word, each naming the previous
/// head, the head rooted in the VM-stack cell at `fp` (re-read after each allocation, which may move it). Returns the whole
/// chain's length as walked from the root at the end.
Gc.Chain(mut self, fp: u64, shape: u32, count: int): int {
    for _ in 0..count {
        o := self.Obj(shape, 0)
        self.SetSlot(o, 0, self.vs.ReadFrameCell(fp, stack.CellCallee))
        self.vs.WriteFrameCell(fp, stack.CellCallee, Obj(o))
    }
    var len := 0
    var w := self.vs.ReadFrameCell(fp, stack.CellCallee)
    for word.IsReference(w) && len <= 100_000 {
        len += 1
        w = self.Slot(word.RefIndex(w), 0)
    }
    return len
}

test "L2-03 HV2: gc-every-alloc, gc-every-n, evacuate-all, nursery-every-safepoint and barrier-slow collect, with HV1 clean" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    fn_idx := try ct.AllocRayFunction(0, 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)
    cells: [3]word.Value = [word.Undefined, word.Undefined, word.Undefined]
    fp := PushFrame(mut *g.vs, mut *g.agent_cx, fn_idx, 0, true, cells[..])

    // gc-every-alloc: every allocation collects first; the chain survives 50 moves of its head.
    g.agent_cx.stress = halo.StressGcEveryAlloc
    Assert(g.Chain(fp, shape, 50) == 50 && g.n.CollectionCount() == 50)
    Assert(g.HeapOk())

    // gc-every-n: one collection per 64 allocations.
    g.agent_cx.stress = halo.StressGcEveryN
    before := g.n.CollectionCount()
    Assert(g.Chain(fp, shape, 200) == 250)
    Assert(g.n.CollectionCount() - before == 3)
    Assert(g.HeapOk())

    // evacuate-all with gc-every-alloc: survivors skip aging, so the head is in old space after each collection.
    g.agent_cx.stress = halo.StressGcEveryAlloc | halo.StressEvacuateAll
    Assert(g.Chain(fp, shape, 20) == 270)
    o := g.Obj(shape, 0)
    _ = o
    Assert(State(&*g.bt, g.Root(fp, stack.CellCallee)) == trusted.BlockStateOldPrivate)
    Assert(g.HeapOk())

    // nursery-every-safepoint: a safepoint collects; without the bit it does not.
    g.agent_cx.stress = halo.StressNurseryEverySafepoint
    Assert(g.Safepoint())
    g.agent_cx.stress = 0
    Assert(!g.Safepoint())
    // A collection entered at a safepoint leaves a `gc-every-alloc` agent's limit at its cursor too: each of the next
    // allocations collects.
    g.agent_cx.stress = halo.StressGcEveryAlloc | halo.StressNurseryEverySafepoint
    Assert(g.Safepoint())
    at_safepoint := g.n.CollectionCount()
    for k in 1..4 {
        _ = g.Obj(shape, 0)
        Assert(g.n.CollectionCount() == at_safepoint +% Cast[u32](k))
    }

    // barrier-slow: new cells get `barrier`, survivors keep it, and the heap stays clean.
    g.agent_cx.stress = barrier.StressBarrierSlow | halo.StressGcEveryN
    Assert(g.Chain(fp, shape, 70) == 340)
    Assert((g.bt.CellLoadGc(g.c, g.Root(fp, stack.CellCallee), ObjBytes) & cage.GcBarrier) != 0)
    Assert(g.HeapOk())

    // CT6.3: inside the barrier's no-collect window a collection refuses and moves nothing.
    g.agent_cx.stress = 0
    g.agent_cx.flags = g.agent_cx.flags | cx.FlagNoCollect
    head := g.Root(fp, stack.CellCallee)
    Assert(!g.TryCollect() && g.Root(fp, stack.CellCallee) == head)
    g.agent_cx.flags = g.agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagNoCollect)
    Assert(!g.failed)
}

test "L2-03 NU1: a full nursery collects at its capacity; sizes adapt by survival within 8..512; --nursery fixes one" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    fn_idx := try ct.AllocRayFunction(0, 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)
    cells: [3]word.Value = [word.Undefined, word.Undefined, word.Undefined]
    fp := PushFrame(mut *g.vs, mut *g.agent_cx, fn_idx, 0, true, cells[..])

    // NU1's adaptation: from 8 blocks toward the 32-block default while survival is low, ...
    Assert(g.n.CapacityBlocks() == 8)
    _ = g.Obj(shape, 0)
    Assert(g.TryCollect() && g.n.CapacityBlocks() == 16)
    _ = g.Obj(shape, 0)
    Assert(g.TryCollect() && g.n.CapacityBlocks() == 32)
    // ... past it when survivors exceed 10% of the condemned bytes (200 live cells of one block), ...
    Assert(g.Chain(fp, shape, 200) == 200)
    Assert(g.TryCollect() && g.n.CapacityBlocks() == 64)
    // ... and back toward the default when under 1% survive (the chain dropped, three blocks of dead cells).
    g.vs.WriteFrameCell(fp, stack.CellCallee, word.Undefined)
    for _ in 0..3000 {
        _ = g.Obj(shape, 0)
    }
    Assert(g.TryCollect() && g.n.CapacityBlocks() == 32)

    // `--nursery=8` (FixCapacity): allocation past 8 blocks of dead cells collects at the capacity, the nursery never
    // holds more, and the size no longer adapts.
    g.n.FixCapacity(8)
    before := g.n.CollectionCount()
    var most := 0
    for i in 0..20_000 {
        _ = g.Obj(shape, 0)
        if (i & 255) == 0 && g.n.BlockCount() > most {
            most = g.n.BlockCount()
        }
    }
    Assert(g.n.CollectionCount() - before >= 2 && most <= 8 && g.n.CapacityBlocks() == 8)
    // A fixed size is held to NU1's bounds.
    g.n.FixCapacity(4)
    Assert(g.n.CapacityBlocks() == 8)
    g.n.FixCapacity(4096)
    Assert(g.n.CapacityBlocks() == 512 && g.HeapOk() && !g.failed)
}

test "HV1 single-pass: CheckWalkAndRememberedWithUnswept matches WalkWithUnswept and CheckRememberedWithUnswept on clean, dirty, BitClear, NotListed, and unswept heaps" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.NewWithCaps(&a, &pool, 16, 16, 16, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    var olds: [12]u32 = [0; 12]
    for i in 0..12 {
        idx := try g.old.AllocOld(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, ObjBytes, shape, 0, none)
        olds[i] = idx
        g.SetSlot(idx, 0, word.Undefined)
        g.SetSlot(idx, 1, word.Undefined)
    }
    y := g.Obj(shape, 0)
    hooks := cx.NoVerifyHooks

    // 1. Clean heap with <= 8 remembered entries.
    for i in 0..3 {
        Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, olds[i], ObjBytes, 16, Obj(y)))
    }
    v1 := walk.HeapView(c: g.c, bt: &*g.bt, shapes: g.shapes, types: g.types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    r1 := try CheckWalkAndRememberedWithUnswept(&a, &v1, &hooks, &hooks, &*g.bctx, none)
    w1 := try walk.WalkWithUnswept(&a, &v1, &hooks, &hooks, none)
    g1 := try CheckRememberedWithUnswept(&a, g.c, &*g.bt, g.layouts, &*g.bctx, none)
    Assert(r1.walk_report.Ok() && r1.gen_report.Ok())
    Assert(r1.walk_report.cells == w1.cells && r1.gen_report.young_cells == g1.young_cells && g1.young_cells == 3)

    // 2. > 8 remembered entries (exercises Map path for non_dirty_young).
    for i in 3..11 {
        Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, olds[i], ObjBytes, 16, Obj(y)))
    }
    v2a := walk.HeapView(c: g.c, bt: &*g.bt, shapes: g.shapes, types: g.types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    r2 := try CheckWalkAndRememberedWithUnswept(&a, &v2a, &hooks, &hooks, &*g.bctx, none)
    g2 := try CheckRememberedWithUnswept(&a, g.c, &*g.bt, g.layouts, &*g.bctx, none)
    Assert(r2.walk_report.Ok() && r2.gen_report.Ok() && r2.gen_report.young_cells == g2.young_cells && g2.young_cells == 11)

    // 3. Seeded Unremembered.BitClear on olds[11].
    Assert(g.bt.CellStoreValue(g.c, olds[11], ObjBytes, 16, Obj(y)))
    v3 := walk.HeapView(c: g.c, bt: &*g.bt, shapes: g.shapes, types: g.types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    r3 := try CheckWalkAndRememberedWithUnswept(&a, &v3, &hooks, &hooks, &*g.bctx, none)
    g3 := try CheckRememberedWithUnswept(&a, g.c, &*g.bt, g.layouts, &*g.bctx, none)
    Assert(!r3.gen_report.Ok() && r3.gen_report.why == Unremembered.BitClear && r3.gen_report.first == olds[11])
    Assert(g3.why == r3.gen_report.why && g3.first == r3.gen_report.first && g3.failures == r3.gen_report.failures)

    // 4. Seeded Unremembered.NotListed on olds[11] (remembered bit set in non-dirty block, unlisted).
    _ = g.bt.CellFetchOrGc(g.c, olds[11], ObjBytes, cage.GcRemembered)
    v4 := walk.HeapView(c: g.c, bt: &*g.bt, shapes: g.shapes, types: g.types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    r4 := try CheckWalkAndRememberedWithUnswept(&a, &v4, &hooks, &hooks, &*g.bctx, none)
    g4 := try CheckRememberedWithUnswept(&a, g.c, &*g.bt, g.layouts, &*g.bctx, none)
    Assert(!r4.gen_report.Ok() && r4.gen_report.why == Unremembered.NotListed && r4.gen_report.first == olds[11])
    Assert(g4.why == r4.gen_report.why && g4.first == r4.gen_report.first && g4.failures == r4.gen_report.failures)
    _ = g.bt.CellFetchAndGc(g.c, olds[11], ObjBytes, 0xFF ^ cage.GcRemembered)
    Assert(g.bt.CellStoreValue(g.c, olds[11], ObjBytes, 16, word.Undefined))

    // 5. Unswept block with an unmarked dead cell holding a reclaimed non-null target is skipped cleanly.
    dead_blk := try g.chunks.AcquireBlock(g.c, g.tbl, g.pool, mut *g.bt, trusted.BlockStateOldPrivate, 1, 0, none)
    dead_cell := dead_blk *% trusted.GranulesPerBlock
    Assert(g.bt.SetStartBit(dead_cell) && g.bt.CellInitWord0(g.c, dead_cell, ObjBytes, shape, 0, 0, 0) && g.bt.CellInitWord1(g.c, dead_cell, ObjBytes, 0, 0))
    Assert(g.bt.CellStoreValue(g.c, dead_cell, ObjBytes, 16, word.EncodeObjectUnchecked(dead_cell +% 4)) && g.bt.CellStoreValue(g.c, dead_cell, ObjBytes, 24, word.Undefined))
    var unswept := Map[u32, bool].New(&a)
    try unswept.Set(dead_blk, true)
    v2 := walk.HeapView(c: g.c, bt: &*g.bt, shapes: g.shapes, types: g.types, open_top: g.n.OpenTop(&*g.agent_cx), open_block: g.n.OpenBlock())
    r5 := try CheckWalkAndRememberedWithUnswept(&a, &v2, &hooks, &hooks, &*g.bctx, some(&unswept))
    w5 := try walk.WalkWithUnswept(&a, &v2, &hooks, &hooks, some(&unswept))
    g5 := try CheckRememberedWithUnswept(&a, g.c, &*g.bt, g.layouts, &*g.bctx, some(&unswept))
    Assert(r5.walk_report.Ok() && r5.gen_report.Ok() && w5.Ok() && g5.Ok())
    Assert(r5.walk_report.cells == w5.cells && r5.gen_report.young_cells == g5.young_cells && !g.failed)
}
