// Why: verifies that once a collection sets `FlagIntegrity` after a bounds failure, subsequent collections never run and allocations fail with `OutOfMemory`.
// What: test for fail-closed integrity latching across subsequent `Collect` and slow-path `AllocSmall` calls.
// How: triggers a corrupt-count evacuation failure, validates that the refused cell stays unforwarded, and asserts later collections and allocations refuse.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

test "H3c NU3 HV4 L-415 R5: after a refused cell, no later collection runs, and the next slow-path allocation fails" (sys: &System) {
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

    // The first block: a live object X, an elements cell R whose first element names X, dead objects, and a 16-byte
    // object S in the block's last two granules. One object Y in the next block, so a read past S lands in committed
    // memory and a lost bound shows as an assert, not a fault.
    xx := g.Obj(shape, 0)
    xr := g.Elems(32)
    Assert(g.bt.CellStoreValue(g.c, xr, 32, 16, Obj(xx)))
    for _ in 0..1021 {
        _ = g.Obj(shape, 0)
    }
    _ = g.Alloc(16, kit.ShapeFor(16), 0)
    xs := g.Alloc(16, kit.ShapeFor(16), 0)
    Assert((xs & (trusted.GranulesPerBlock -% 1)) == trusted.GranulesPerBlock -% 2 && g.n.BlockCount() == 1)
    xy := g.Obj(shape, 0)
    Assert(g.n.BlockCount() == 2 && !g.failed)
    g.src.words[0] = Obj(xx)
    g.src.words[1] = Obj(xr)
    g.src.words[2] = Obj(xs)

    // The lies: R's count one unit past its block's end; S's shape id forged to a 32-byte object's, whose two inline
    // slots run 16 bytes past the block.
    room := ((xr | (trusted.GranulesPerBlock -% 1)) +% 1) -% xr
    Assert(g.bt.CellStoreRef32(g.c, xr, 32, 8, room -% 1) && g.bt.CellStoreShapeId(g.c, xs, 16, shape))

    // The broken collection: X is copied and left a whole forwarding stub (its copy's index, then `forwarded`); R and
    // S are refused, unforwarded, still named by their roots; R's element still names X's stub; from-space is kept.
    s1 := g.CollectKept()
    Assert(!g.failed && s1.copied == 1 && s1.unsized == 2 && g.Broken())
    x1 := word.RefIndex(g.src.words[0])
    Assert(x1 != xx && word.RefIndex(g.src.words[1]) == xr && word.RefIndex(g.src.words[2]) == xs)
    Assert((g.bt.CellLoadGc(g.c, xx, cage.CellHeaderBytes) & cage.GcForwarded) != 0 && g.bt.CellLoadShapeId(g.c, xx, cage.CellHeaderBytes) == x1)
    Assert((g.bt.CellLoadGc(g.c, xr, cage.CellHeaderBytes) & cage.GcForwarded) == 0 && (g.bt.CellLoadGc(g.c, xs, cage.CellHeaderBytes) & cage.GcForwarded) == 0)
    Assert(word.RefIndex(g.bt.CellLoadValue(g.c, xr, 32, 16)) == xx)
    Assert(State(&*g.bt, xx) == trusted.BlockStateNursery && State(&*g.bt, xy) == trusted.BlockStateNursery)

    // No later collection runs on the flagged agent, so none frees the block X's stub forwards into:
    // a collection is refused, every root and R's element keep what the broken collection left, and X's copy stays
    // in its survivor block (otherwise a second collection could promote X's copy and free that block, leaving
    // R's element naming a stub that forwards into a free block).
    Assert(!g.TryCollect() && !g.failed && g.Broken())
    Assert(word.RefIndex(g.src.words[0]) == x1 && word.RefIndex(g.src.words[1]) == xr && word.RefIndex(g.src.words[2]) == xs)
    Assert(word.RefIndex(g.bt.CellLoadValue(g.c, xr, 32, 16)) == xx && g.bt.CellLoadShapeId(g.c, xx, cage.CellHeaderBytes) == x1)
    Assert(State(&*g.bt, x1) == trusted.BlockStateNursery && State(&*g.bt, xr) == trusted.BlockStateNursery && State(&*g.bt, xy) == trusted.BlockStateNursery)
    Assert(g.n.CollectionCount() == 1)
    // The safepoint's run of a due collection refuses too, and stops asking.
    g.agent_cx.collect_due = 1
    Assert(g.RunDue().IsNone() && g.agent_cx.collect_due == 0 && g.n.CollectionCount() == 1)
    // The agent ends at its next allocation slow path: the collecting allocator and the request path both fail with
    // OutOfMemory (BR2 (d)), the cursor held at its top so the allocation cannot bump.
    g.agent_cx.alloc_limit = g.agent_cx.alloc_top
    Assert(g.Alloc(32, shape, 0) == 0 && g.failed)
    g.agent_cx.alloc_limit = g.agent_cx.alloc_top
    var refused := false
    _ = g.n.Request(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut *g.agent_cx, 32, false) else {
        refused = true
    }
    Assert(refused)
    Assert(g.n.CollectionCount() == 1)
}

/// The safepoint's due-collection run (`Nursery.RunDue`) over the test's parts.
Gc.RunDue(mut self): ?halo.CollectStats {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.RunDue(self.a, mut p, mut r)
}
