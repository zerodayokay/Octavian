// Why: exercises and times full-capacity nursery copy and promotion over live 32-byte objects as a copier workload.
// What: workload test copying and promoting a 2 MiB (16 MiB in release) nursery of live objects.
// How: chains live 32-byte cells to fill the nursery, triggers collection to copy into survivors, then runs a second collection to promote.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import std.build
import trusted
import tuning
import word

/// The nursery the workload fills: 512 blocks in a release build, 64 in the gate's debug build.
WorkloadBlocks(): u32 {
    return if build.Profile == build.ProfileKind.Release { tuning.NurseryMaxBlocks } else { 64 }
}

/// The objects the workload chains: 1,023.4 32-byte cells per block, a full nursery but for the last block's tail
/// (524,000 cells in 512 blocks).
WorkloadCells(): int {
    return Cast[int](WorkloadBlocks()) * 524_000 / 512
}

test "L2-03 NU3: the nursery workload (2 MiB, 16 MiB in release), a full nursery of live objects copied, then promoted" (sys: &System) {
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
    blocks := WorkloadBlocks()
    cells := WorkloadCells()
    g.n.FixCapacity(blocks)

    // One chain through slot 0, rooted by handle 0: every object lives.
    for _ in 0..cells {
        o := g.Obj(shape, 0)
        g.SetSlot(o, 0, g.src.words[0])
        g.src.words[0] = Obj(o)
    }
    Assert(g.n.CollectionCount() == 0 && g.n.BlockCount() == Cast[int](blocks) && !g.failed)

    // The first collection copies all of it into survivor blocks; the second promotes all of it.
    s1 := g.Collect()
    Assert(s1.copied == Trunc[u32](cells) && s1.promoted == 0 && s1.unsized == 0)
    s2 := g.Collect()
    Assert(s2.promoted == Trunc[u32](cells) && s2.copied == 0 && s2.unsized == 0)
    var len := 0
    var w := g.src.words[0]
    for word.IsReference(w) && len <= cells {
        len += 1
        w = g.Slot(word.RefIndex(w), 0)
    }
    Assert(len == cells && !g.failed)
}
