// Why: verifies that corrupt variable-cell counts in the nursery fail closed without out-of-bounds reads during evacuation or verification.
// What: tests for `CollectKept` fail-closed evacuation and `CheckRemembered` / `CheckMarked` / `ScanRemembered` bounds safety.
// How: plants oversized element/byte counts near the end of nursery and old blocks and asserts integrity flagging without panicking or over-reading.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

/// One nursery collection whose outcome the test inspects: no HV1 check, the integrity flag left for the caller.
Gc.CollectKept(mut self): halo.CollectStats {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    stats := self.n.Collect(self.a, mut p, mut r) else {
        self.failed = true
        return NoStats()
    }
    return stats
}

/// An elements cell (`TElems`) of `bytes` through the collecting allocator: its true count and `undefined` elements.
Gc.Elems(mut self, bytes: u64): u32 {
    idx := self.Alloc(bytes, u32(TElems), 0)
    if !self.bt.CellStoreRef32(self.c, idx, bytes, 8, Trunc[u32]((bytes -% 16) >> 3)) {
        self.failed = true
    }
    var off: u64 = 16
    for off < bytes {
        if !self.bt.CellStoreValue(self.c, idx, bytes, off, word.Undefined) {
            self.failed = true
        }
        off = off +% 8
    }
    return idx
}

/// The integrity flag (BR2 (d)'s route: the next safepoint ends the agent).
Gc.Broken(&self): bool {
    return (self.agent_cx.flags & cx.FlagIntegrity) != 0
}

test "H3c NU3 HV4: a nursery cell whose count lies is refused by the evacuation, which fails closed inside the survivor block" (sys: &System) {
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
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // The first block: a live object A at its start, a big elements cell B (to claim more than a block), dead
    // objects, and a 32-byte elements cell E ending exactly at the block's end. The second: dead objects, two 8-byte
    // cells, and a 16-byte cell T in its last two granules; then one object in a third block, so a read past T lands
    // in committed memory and a lost bound shows as an assert, not a fault.
    xa := g.Obj(shape, 0)
    Assert((xa & (trusted.GranulesPerBlock -% 1)) == 0)
    xb := g.Elems(64)
    for _ in 0..1020 {
        _ = g.Obj(shape, 0)
    }
    xe := g.Elems(32)
    Assert(xe +% 4 == xa +% trusted.GranulesPerBlock && g.n.BlockCount() == 1 && !g.failed)
    for _ in 0..1023 {
        _ = g.Obj(shape, 0)
    }
    _ = g.Alloc(8, kit.ShapeFor(8), 0)
    _ = g.Alloc(8, kit.ShapeFor(8), 0)
    xt := g.Alloc(16, kit.ShapeFor(16), 0)
    Assert((xt & (trusted.GranulesPerBlock -% 1)) == trusted.GranulesPerBlock -% 2 && g.n.BlockCount() == 2)
    // Its word 0's bytes 4 to 7, which a thin read of T would take as its target, are nonzero.
    x3 := g.Obj(shape, 0)
    Assert(g.bt.CellInitWord0(g.c, x3, ObjBytes, shape, 0x11, 0, 0))
    Assert(x3 == xt +% 2 && g.n.BlockCount() == 3 && !g.failed)
    g.src.words[0] = Obj(xa)
    g.src.words[1] = Obj(xb)
    g.src.words[2] = Obj(xe)
    g.src.words[3] = Obj(xt)

    // The lies: E one unit past the block's end, B more than a whole block (the fresh-block path's case), T a thin
    // string (32 bytes in its 16), whose target the short-cut would read past the block.
    Assert(g.bt.CellStoreRef32(g.c, xe, 32, 8, 3))
    Assert(g.bt.CellStoreRef32(g.c, xb, 64, 8, 5000))
    Assert(g.bt.CellStoreShapeId(g.c, xt, 16, u32(TThin)))
    s := g.CollectKept()

    // A alone is copied, into one survivor block whose cursor stands right after it; B, E and T are refused (one
    // `unsized` each, no thin short-cut), left unforwarded at their indexes, and their roots still name them; the flag
    // is set, so from-space stays allocated under those roots.
    Assert(!g.failed && s.copied == 1 && s.promoted == 0 && s.unsized == 3 && s.thin_shortcuts == 0 && s.to_blocks == 1 && g.Broken())
    a1 := word.RefIndex(g.src.words[0])
    Assert(a1 != xa && g.n.OpenTop(&*g.agent_cx) == a1 +% 4 && g.n.BlockCount() == 1)
    Assert(word.RefIndex(g.src.words[1]) == xb && word.RefIndex(g.src.words[2]) == xe && word.RefIndex(g.src.words[3]) == xt)
    Assert((g.bt.CellLoadGc(g.c, xe, cage.CellHeaderBytes) & cage.GcForwarded) == 0 && (g.bt.CellLoadGc(g.c, xb, cage.CellHeaderBytes) & cage.GcForwarded) == 0)
    Assert(g.bt.LoadState(xa >> 12) == trusted.BlockStateNursery)
}

test "H3c HV1 HV4: the generational check, the reachability oracle and the remembered-set scan over an old cell whose count lies" (sys: &System) {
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
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // An old elements cell O of 6 elements, the first naming nursery object Y; the source roots O.
    xy := g.Obj(shape, 0)
    xo := g.old.AllocOld(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, 64, u32(TElems), 0, none) else {
        Assert(false)
        return
    }
    Assert(g.bt.CellStoreRef32(g.c, xo, 64, 8, 6))
    var off: u64 = 16
    for off < 64 {
        Assert(g.bt.CellStoreValue(g.c, xo, 64, off, word.Undefined))
        off = off +% 8
    }
    Assert(g.bt.CellStoreValue(g.c, xo, 64, 16, Obj(xy)))
    g.src.words[0] = Obj(xo)
    room := halo.OldLimit(&*g.bt, xo) -% xo
    var oi := OracleInput[TestSource](c: g.c, bt: &*g.bt, layouts: g.layouts, agent_cx: mut *g.agent_cx, vs: mut *g.vs, code_table: g.ct, source: mut *g.src)

    // The true count: the generational check finds O's nursery reference (unremembered), the oracle reaches O
    // (unmarked, no marking ran) and Y.
    gr := try CheckRemembered(&a, g.c, &*g.bt, g.layouts, &*g.bctx)
    Assert(gr.young_cells == 1 && gr.failures == 1 && gr.first == xo && gr.why == Unremembered.BitClear)
    mr := try CheckMarked(&a, mut oi, 1)
    Assert(mr.reachable_old == 1 && mr.reachable_young == 1 && mr.first == xo && mr.why == Unmarked.MarkClear)

    // A count one unit past O's block: the generational check cannot size O, so it reads none of its fields (its
    // nursery reference is not found); the oracle reports O unsizable and follows nothing from it.
    Assert(g.bt.CellStoreRef32(g.c, xo, 64, 8, room -% 1))
    gr2 := try CheckRemembered(&a, g.c, &*g.bt, g.layouts, &*g.bctx)
    Assert(gr2.young_cells == 0 && gr2.failures == 0)
    mr2 := try CheckMarked(&a, mut oi, 1)
    Assert(mr2.reachable_old == 0 && mr2.reachable_young == 0 && mr2.failures == 1 && mr2.first == xo && mr2.why == Unmarked.Unsizable)

    // The remembered-set scan of a nursery collection: O remembered by the barrier's slow path with its true count,
    // then the lie; the scanner refuses O as corrupt and the collection fails closed.
    Assert(g.bt.CellStoreRef32(g.c, xo, 64, 8, 6))
    barrier.BarrierSlow(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, xo, 64, xy, 16)
    Assert(g.bctx.RememberedLen() == 1 && g.bctx.GetRemembered(0) == xo)
    Assert(g.bt.CellStoreRef32(g.c, xo, 64, 8, room -% 1))
    s := g.CollectKept()
    Assert(!g.failed && s.unsized == 1 && s.copied == 0 && g.Broken())
}
