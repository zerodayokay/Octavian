// Why: verifies that private large cells receive `GcBarrier` on allocation and remember nursery references stored into them.
// What: test for `AllocLarge` + `WriteBarrierValue` preserving and rewriting a young referent across nursery collection.
// How: allocates a large old cell, stores a nursery reference into it, triggers nursery evacuation, and asserts survival and updated reference.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

test "L-414 Q5 BR3: a young object stored into a private large cell is remembered and survives with the field rewritten" (sys: &System) {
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

    // A 16 KiB private elements store of `undefined`s, the agent's own large cell, held by a realm word (a root of
    // full collections only: a nursery collection reaches its field through the remembered set alone).
    bytes: u64 = 16_384
    l := try g.large.AllocLarge(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, bytes, u32(TElems), 0, false, none)
    Assert(g.bt.CellStoreRef32(g.c, l, bytes, 8, Trunc[u32]((bytes -% 16) >> 3)))
    var off: u64 = 16
    for off < bytes {
        Assert(g.bt.CellStoreValue(g.c, l, bytes, off, word.Undefined))
        off = off +% 8
    }
    gc0 := g.bt.CellLoadGc(g.c, l, cage.CellHeaderBytes)
    Assert((gc0 & cage.GcBarrier) != 0 && (gc0 & cage.GcLarge) != 0 && (gc0 & cage.GcPinned) != 0)
    g.src.words[7] = Obj(l)

    // A young object stored into one of its fields takes the barrier's slow path, which lists the store and dirties
    // the field's card line.
    field: u64 = 16 + 8 * 100
    x := g.Obj(shape, 0)
    Assert(barrier.WriteBarrierValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, l, bytes, field, Obj(x)))
    Assert(g.bctx.HasCards(l) && g.bctx.RememberedLen() == 1)
    Assert(g.HeapOk())

    // The collection copies the object and rewrites the field; the store is remembered again (it still names a
    // young cell), which the generational check accepts.
    s := g.Collect()
    x1 := word.RefIndex(g.bt.CellLoadValue(g.c, l, bytes, field))
    Assert(!g.failed && s.copied == 1 && x1 != x && State(&*g.bt, x1) == trusted.BlockStateNursery)
    Assert(g.bctx.HasCards(l) && g.bctx.RememberedLen() == 1)
    // The next one promotes it; the store keeps `barrier` (BR6) and is no longer listed.
    s2 := g.Collect()
    x2 := word.RefIndex(g.bt.CellLoadValue(g.c, l, bytes, field))
    Assert(!g.failed && s2.promoted == 1 && State(&*g.bt, x2) == trusted.BlockStateOldPrivate)
    gc2 := g.bt.CellLoadGc(g.c, l, cage.CellHeaderBytes)
    Assert((gc2 & cage.GcBarrier) != 0 && g.bctx.RememberedLen() == 0 && word.RefIndex(g.src.words[7]) == l)
}
