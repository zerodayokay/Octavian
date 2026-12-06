// Why: shape segment recycling after agent teardown must reclaim ShapeSpace, ShapeStore, and FeedbackBytes without truncating live visits.
// What: tests verifying segment/store/feedback recycling across 300 agent lifecycles and safe skipping of recycled mid-table segments during VisitAgentKeys.
// How: repeatedly creates and frees agent shape sets and checks LiveSegmentCount, StoreRetained, and FeedbackBytes.LiveRuns.

import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

struct KeyCollectVisitor {
    count: u32
    saw_target: bool
    target: u32
}

impl AgentKeyVisitor for KeyCollectVisitor {
    Key(mut self, key: u32) {
        self.count = self.count +% 1
        if key == self.target {
            self.saw_target = true
        }
    }
}

RunOneAgentShapeRound(ss: &ShapeSpace, pool: &trusted.TrustedPool, ts_base: u64, owner: u32): vm.Error!void {
    var acx := cx.NewCx()
    var talloc := trusted.AgentTrustedAlloc.New(pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1234, u64(owner), mut acx)
    defer state.Release(mut acx)
    var ag := try AgentShapes.New(&talloc, &state, owner)
    defer ag.Release()

    proto := word.EncodeObjectUnchecked(500 +% owner)
    aroot := try ss.GetOrCreateRootShape(some(&ag), MakeRootShapeKey(InstanceOrdinary, proto, 4, 0, 0, owner))
    c1 := try ss.Transition(some(&ag), aroot, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 100), false)
    c2 := try ss.Transition(some(&ag), c1, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 101), false)
    // Add a second child to c1 to force a hash EdgeTable allocation in ShapeStore too.
    _ = try ss.Transition(some(&ag), c1, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 102), false)
    _ = c2
}

test "O02 ShapeSpace FreeAgentShapes recycles segments, ShapeStore blocks, and FeedbackBytes across 300 agents" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = cta.Release()
    }
    // Only 4 segments max (4096 shapes) to prove recycling across 300 distinct agents!
    var ss := try ShapeSpace.New(&pool, &cta, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    cluster_root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    _ = try ss.AddDataProperty(cluster_root, 10, AttrDefaultData)
    base_segs := ss.LiveSegmentCount()
    base_store := ss.StoreRetained()
    base_fb := ss.Feedback().LiveRuns()

    for round in 1..301 {
        owner := Trunc[u32](Cast[u64](round))
        try RunOneAgentShapeRound(&ss, &pool, ts_base, owner)

        freed := ss.FreeAgentShapes(owner)
        Assert(freed == 4)
        _ = ss.ReleaseRetiredShapes()
        Assert(ss.LiveSegmentCount() == base_segs)
    }

    Assert(ss.LiveSegmentCount() == base_segs)
    Assert(ss.StoreRetained().blocks == base_store.blocks)
    Assert(ss.StoreRetained().bytes == base_store.bytes)
    Assert(ss.Feedback().LiveRuns() == base_fb)
}

test "O02 VisitAgentKeys and FreeAgentShapes skip recycled mid-table segments without truncating" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = cta.Release()
    }
    var ss := try ShapeSpace.New(&pool, &cta, 8192, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    // Segment 0: cluster, Segment 1: owner 1, Segment 2: owner 2.
    _ = try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))

    var cx1 := cx.NewCx()
    var ta1 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = ta1.Release()
    }
    var st1 := try halo.AgentObjectState.New(&ta1, ts_base, 11, 1, mut cx1)
    defer st1.Release(mut cx1)
    var ag1 := try AgentShapes.New(&ta1, &st1, 1)
    defer ag1.Release()

    var cx2 := cx.NewCx()
    var ta2 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = ta2.Release()
    }
    var st2 := try halo.AgentObjectState.New(&ta2, ts_base, 22, 2, mut cx2)
    defer st2.Release(mut cx2)
    var ag2 := try AgentShapes.New(&ta2, &st2, 2)
    defer ag2.Release()

    r1 := try ss.GetOrCreateRootShape(some(&ag1), MakeRootShapeKey(InstanceOrdinary, word.EncodeObjectUnchecked(601), 4, 0, 0, 1))
    _ = try ss.Transition(some(&ag1), r1, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 701), false)

    r2 := try ss.GetOrCreateRootShape(some(&ag2), MakeRootShapeKey(InstanceOrdinary, word.EncodeObjectUnchecked(602), 4, 0, 0, 2))
    _ = try ss.Transition(some(&ag2), r2, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 702), false)

    // Free owner 1 -> segment 1 becomes recycled (SegmentOwner == none) BETWEEN segment 0 and segment 2!
    Assert(ss.FreeAgentShapes(1) == 2)
    Assert(ss.Table().SegmentOwner(r1).IsNone())
    Assert(ss.Table().SegmentOwner(r2).Must() == 2)

    // VisitAgentKeys(2) MUST skip recycled segment 1 and still find key 702 in segment 2!
    var vis := KeyCollectVisitor(count: 0, saw_target: false, target: 702)
    ss.VisitAgentKeys[KeyCollectVisitor](2, mut vis)
    Assert(vis.saw_target && vis.count == 1)

    // FreeAgentShapes(2) MUST also skip recycled segment 1 and free owner 2's shapes in segment 2!
    Assert(ss.FreeAgentShapes(2) == 2)
    Assert(ss.Table().SegmentOwner(r2).IsNone())
    Assert(ss.LiveSegmentCount() == 1)
}
