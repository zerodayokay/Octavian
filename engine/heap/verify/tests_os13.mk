// Why: verifies that old-space final pauses bounce back to marking at most `MaxFinalRetries` times when helpers are active.
// What: test for `MaxFinalRetries` bounded final-pause retry logic in `halo`.
// How: simulates an active marking helper announcing itself via cycle phase words across five pause attempts.

import barrier
import cage
import cx
import halo
import oct_base.sync
import oct_platform.vm
import stack
import trusted
import word

test "L2-08 OS13: a busy helper sends the final pause back to marking at most four times, then the cycle ends" (sys: &System) {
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

    keep := g.OldObj(ObjBytes, shape)
    g.src.words[0] = Obj(keep)
    var s := sync.EngineSync.New()
    for _ in 0..2 {
        Assert(g.StartOld() && g.cycle.FinalRetries() == 0)
        _ = g.MarkSome(0xFFFF_FFFF_FFFF_FFFF)
        // A helper inside a packet: each final pause goes back to marking and counts a retry.
        g.cycle.Phases().Enter(mut s)
        for k in 0..Cast[int](halo.MaxFinalRetries) {
            Assert(!g.FinishOld() && g.cycle.Phase() == halo.PhaseMarking)
            Assert(g.cycle.FinalRetries() == Cast[u32](k + 1))
        }
        // The packet ends: the next final pause finishes marking, and the cycle ends with HV1 clean.
        g.cycle.Phases().Exit(mut s)
        Assert(g.FinishOld() && g.cycle.FinalRetries() == halo.MaxFinalRetries)
        Assert(g.Oracle().Ok())
        g.SweepAll()
        Assert(g.cycle.Phase() == halo.PhaseIdle && g.HeapOk())
    }
    Assert(g.cycle.Markings() == 2 && !g.failed)
}
