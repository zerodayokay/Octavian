// Why: ShapeTable must recycle emptied 1024-slot owner segments across sequential owners and reclaim all ShapeStore and feedback resources on retirement.
// What: regression tests verifying segment recycling across 500 owners and full reclamation of DescArray, EdgeTable, OwnKeyTable, and feedback runs.
// How: allocates and retires shapes across 500 distinct owners in a 4-segment table and asserts zero retained ShapeStore blocks and exact feedback-run callbacks.

import oct_platform.vm

struct CountFeedbackReclaimer {
    freed_runs: u32
    freed_len_sum: u32
}

impl RetiredFeedbackReclaimer for CountFeedbackReclaimer {
    FreeFeedbackRun(mut self, base: u32, len: u32) {
        _ = base
        self.freed_runs = self.freed_runs +% 1
        self.freed_len_sum = self.freed_len_sum +% len
    }
}

test "O02 ShapeTable recycles empty 1024-slot segments across 500 sequential owners on 4-segment table" (sys: &System) {
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()

    // Keep one cluster shape live in segment 0.
    c0 := try st.AllocShape(TestRecord(0))
    Assert(st.LiveSegmentCount() == 1)

    // 500 sequential distinct owners on a 4-segment table would OOM at owner 4 without segment recycling!
    for round in 1..501 {
        owner := Trunc[u32](Cast[u64](round))
        s1 := try st.AllocShape(TestRecord(owner))
        s2 := try st.AllocShape(TestRecord(owner))
        Assert(st.SegmentOwner(s1).Must() == owner && st.SegmentOwner(s2).Must() == owner)
        Assert(st.LiveSegmentCount() == 2)
        Assert(st.FreeShape(s1) && st.FreeShape(s2))
        Assert(st.ReleaseRetiredShapes() == 2)
        Assert(st.LiveSegmentCount() == 1)
        Assert(st.SegmentOwner(s1).IsNone())
    }
    Assert(st.LiveSegmentCount() == 1)
    Assert(st.SegmentCount() == 2)
    Assert(st.RefExact(c0).IsSome())
}

test "O02 ReleaseRetiredShapesWithStore reclaims DescArray, EdgeTable, OwnKeyTable, and feedback runs" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var ts := try TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    defer {
        census := cta.Release()
        Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    }
    store := ShapeStore.New(&cta)
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()

    var reclaimer := CountFeedbackReclaimer(freed_runs: 0, freed_len_sum: 0)

    // Build a shared descriptor chain (2 shapes sharing 1 DescArray), a hash EdgeTable, and an OwnKeyTable.
    d := try DescArray.NewCopy(&store, 8, NoDescArray, 0)
    Assert(d.TryAppend(0, 101))
    d.Retain()
    Assert(d.TryAppend(1, 102))

    var r1 := TestRecord(1)
    r1.prop_count = 1
    r1.descriptors = d
    r1.field_feedback = 17
    id1 := try st.AllocShape(r1)

    var r2 := TestRecord(1)
    r2.prop_count = 2
    r2.parent = id1
    r2.descriptors = d
    r2.field_feedback = 17
    id2 := try st.AllocShape(r2)

    // Promote id1's transitions to a hash EdgeTable (2 children).
    e1 := ShapeEdge(kind: 1, attrs: 7, key: 101)
    e2 := ShapeEdge(kind: 1, attrs: 7, key: 102)
    id3 := try st.AllocShape(ChildRecord(id1, e2))
    try st.AddTransition(&store, id1, e1, id2)
    try st.AddTransition(&store, id1, e2, id3)
    Assert(st.HasTransitionTable(id1))

    // Publish an OwnKeyTable on id2.
    hashes: [2]u32 = [11, 22]
    okt := try OwnKeyTable.Build(&store, d, 2, hashes[..])
    Assert(st.Ref(id2).PublishOwnKeys(okt))
    Assert(store.Retained().blocks == 3)

    // Free id1 first: EdgeTable frees, DescArray refcount drops 2 -> 1 (feedback NOT freed yet).
    Assert(st.FreeShape(id1))
    Assert(st.ReleaseRetiredShapesWithStore[CountFeedbackReclaimer](&store, mut reclaimer) == 1)
    Assert(store.Retained().blocks == 2 && reclaimer.freed_runs == 0)

    // Free id2 and id3: OwnKeyTable frees, DescArray refcount drops 1 -> 0 (DescArray + feedback run freed), segment recycled!
    Assert(st.FreeShape(id2) && st.FreeShape(id3))
    Assert(st.ReleaseRetiredShapesWithStore[CountFeedbackReclaimer](&store, mut reclaimer) == 2)
    Assert(store.Retained().blocks == 0 && store.Retained().bytes == 0)
    Assert(reclaimer.freed_runs == 1 && reclaimer.freed_len_sum == 8)
    Assert(st.LiveSegmentCount() == 0)
}
