// Why: WalkIdTable node IDs and allocation sampling must remain accurate across nursery collections, evacuations, sweeps, and block boundary closures.
// What: unit tests covering WalkIdTable attach/rewrite/prune lifecycles and Nursery allocation sampling accuracy and zero-overhead disablement.
// How: runs allocations, nursery scavenges, full evacuations, and mixed/private sweeps while tracking WalkIdTable stability and sampling statistics.

import barrier
import cage
import cx
import oct_base.sync
import oct_platform.vm
import roots
import stack
import trusted
import word

// Heap-walk ID and allocation sampling tests:
// - HW2: WalkIdTable unit behavior, nursery survival/pruning, StressEvacuateAll rewriting, sweep pruning.
// - HW4: Allocation sampling slow path (AL3) statistical accuracy, CloseCursorBlock compatibility, zero disabled interference.

struct HwTestSource {
    objs: mut List[word.Value]
}

impl RootSource for HwTestSource {
    RangeCount(&self): u32 {
        return 1
    }

    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Handles
    }

    RangeLen(&self, r: u32): u32 {
        _ = r
        return Trunc[u32](Cast[u64](self.objs.Len()))
    }

    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](RootIndex(n))
        return if i < self.objs.Len() { self.objs.Items()[i] } else { word.Undefined }
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        i := Cast[int](RootIndex(n))
        if i < self.objs.Len() {
            self.objs.ItemsMut()[i] = w
        }
    }

    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

HwSampleObserver(ctx: uint, c: &cx.Cx, sample: &AllocSample) {
    // INVARIANT TEST: test-only allocation sampling callback assertion.
    Assert(ctx == 0x5A11_7E57 && sample.size_bytes > 0 && sample.sampled_bytes > 0 && sample.lumen_fp == c.lumen_fp && sample.vm_sp == c.vm_sp && sample.entry_top == c.entry_top)
}

HwSampleStackObserver(ctx: uint, c: &cx.Cx) {
    // INVARIANT TEST: test-only allocation sampling stack hook assertion.
    Assert(ctx == 0x5A11_7E57 && c.entry_top >= Trunc[uint](c.vm_sp))
}

test "L8-04 HW2 WalkIdTable attach/assign/remove/evacuate lifecycle" (sys: &System) {
    var ids := WalkIdTable.New(sys.arena)
    defer ids.Close()

    Assert(!ids.IsAttached() && ids.Len() == 0 && ids.Get(100) == 0)
    ids.Attach()
    Assert(ids.IsAttached())

    // Index 0 (null region) never gets a cell node ID.
    Assert((try ids.GetOrAssign(0)) == 0)

    id1 := try ids.GetOrAssign(100)
    id2 := try ids.GetOrAssign(104)
    id1_again := try ids.GetOrAssign(100)
    Assert(id1 >= FirstCellNodeId && (id1 & 1) == 1)
    Assert(id2 >= FirstCellNodeId && (id2 & 1) == 1 && id2 != id1)
    Assert(id1_again == id1)
    Assert(ids.Len() == 2)
    Assert(ids.Get(100) == id1 && ids.Get(104) == id2)

    // Remove drops a single dead cell; RemoveBlock clears everything in that block.
    ids.Remove(100)
    Assert(ids.Get(100) == 0 && ids.Get(104) == id2 && ids.Len() == 1)

    _ = try ids.GetOrAssign(4096 + 8)
    _ = try ids.GetOrAssign(4096 + 16)
    _ = try ids.GetOrAssign(8192 + 8)
    Assert(ids.Len() == 4)
    ids.RemoveBlock(1)
    Assert(ids.Get(4096 + 8) == 0 && ids.Get(4096 + 16) == 0)
    Assert(ids.Get(104) == id2 && ids.Get(8192 + 8) != 0 && ids.Len() == 2)

    next_before_detach := ids.NextId()
    ids.Detach()
    Assert(!ids.IsAttached() && ids.Len() == 0 && ids.NextId() == next_before_detach && next_before_detach > FirstCellNodeId)
}

test "L8-04 HW2 surviving node IDs persist across nursery collect and StressEvacuateAll" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    cycle.AttachWalkIds()
    Assert(cycle.WalkIdsAttached())

    // 1. Place two cells in nursery: one rooted (`nursery_live`), one dead (`nursery_dead`).
    nursery_live := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, cage.ObjectHeaderBytes, caps[0], 0, 0, none)
    nursery_dead := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, cage.ObjectHeaderBytes, caps[0], 0, 0, none)
    id_nursery_live := try cycle.WalkIdsMut().GetOrAssign(nursery_live)
    id_nursery_dead := try cycle.WalkIdsMut().GetOrAssign(nursery_dead)
    Assert(id_nursery_dead != 0 && id_nursery_dead != id_nursery_live)

    // 2. Also place two cells in old space: one rooted (`old_live`), one unreferenced (`old_dead`).
    old_live := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, cage.ObjectHeaderBytes, caps[0], 0, none)
    old_dead := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, cage.ObjectHeaderBytes, caps[0], 0, none)
    id_old_live := try cycle.WalkIdsMut().GetOrAssign(old_live)
    id_old_dead := try cycle.WalkIdsMut().GetOrAssign(old_dead)

    var root_objs := List[word.Value].New(sys.arena)
    defer {
        _ = root_objs.Done()
    }
    try root_objs.Push(word.EncodeObjectUnchecked(nursery_live))
    try root_objs.Push(word.EncodeObjectUnchecked(old_live))
    var src := HwTestSource(objs: mut root_objs)

    // Force promotion of nursery survivor so nursery_live moves out of nursery into old space.
    agent_cx.stress = StressEvacuateAll
    var parts := NurseryParts(
        c: &c,
        tbl: &tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        old: mut old,
        bctx: mut bctx,
        agent_cx: mut agent_cx,
        layouts: Layouts(shapes: &shapes, types: &types),
        state: none,
        cycle: mut cycle,
        large: mut large,
    )
    var nroots := NurseryRoots[HwTestSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    _ = try n.Collect(sys.arena, mut parts, mut nroots)

    promoted_idx := word.RefIndex(nroots.source.objs.Items()[0])
    Assert(promoted_idx != nursery_live)
    Assert(parts.cycle.WalkIds().Get(promoted_idx) == id_nursery_live)
    Assert(parts.cycle.WalkIds().Get(nursery_live) == 0)
    Assert(parts.cycle.WalkIds().Get(nursery_dead) == 0)

    // Trigger full old-space evacuation (`StressEvacuateAll`) so old_live and promoted_idx move blocks.
    Assert(n.RunOldCycle(sys.arena, mut parts, mut nroots))
    evac_promoted := word.RefIndex(nroots.source.objs.Items()[0])
    evac_old_live := word.RefIndex(nroots.source.objs.Items()[1])
    Assert(evac_promoted != promoted_idx)
    Assert(evac_old_live != old_live)
    Assert(parts.cycle.WalkIds().Get(evac_promoted) == id_nursery_live)
    Assert(parts.cycle.WalkIds().Get(evac_old_live) == id_old_live)
    Assert(parts.cycle.WalkIds().Get(promoted_idx) == 0)
    Assert(parts.cycle.WalkIds().Get(old_live) == 0)
    Assert(parts.cycle.WalkIds().Get(old_dead) == 0)
    Assert(id_old_dead != 0 && parts.cycle.WalkIds().Len() == 2)
}

test "L8-04 HW4 allocation sampling bounds, CloseCursorBlock safety, and disabled zero-interference" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.lumen_fp = 0x1234_0000
    agent_cx.vm_sp = 0x1000_0040
    agent_cx.entry_top = 0x1000_0200

    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }

    // Phase 1: Disabled -> 0 samples, alloc_limit stays at open block end.
    Assert(!n.SamplingEnabled())
    _ = try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, 16, 0, 0, none)
    Assert(agent_cx.alloc_limit == Trunc[uint](c.ObjBase() +% u64(n.open +% 1) *% cage.BlockSize))
    for _ in 0..512 {
        if BumpChecked(mut agent_cx, 32).IsNone() {
            _ = n.Request(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, false) else {
                Assert(false)
                return
            }
        }
    }
    Assert(n.SamplingStats().samples == 0)

    // Phase 2: Enable sampling with mean interval = 4096 bytes over N = 262,144 bytes (8192 cells * 32B).
    mean_interval: u64 = 4096
    Assert(n.EnableSamplingWithSeed(&c, mut agent_cx, mean_interval, 0x9E37_79B9_7F4A_7C15, 0x5A11_7E57, some(HwSampleObserver), some(HwSampleStackObserver)))
    Assert(n.SamplingEnabled())
    Assert(agent_cx.alloc_limit <= Trunc[uint](c.ObjBase() +% u64(n.open +% 1) *% cage.BlockSize))

    var total_allocs: int = 0
    for total_allocs < 8192 {
        if BumpChecked(mut agent_cx, 32).IsNone() {
            got := n.Request(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, false) else {
                Assert(false)
                return
            }
            Assert(got.IsSome())
        }
        total_allocs += 1
    }

    // Also test safepoint CloseCursorBlock + subsequent Nursery.AllocCell + Nursery.DisableSampling.
    n.RestoreCursorLimit(&c, mut agent_cx)
    Assert(CloseCursorBlock(&c, mut bt, &agent_cx, n.open))
    n.SyncSampleCursor(&c, mut agent_cx)
    _ = try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 64, 17, 0, 0, none)
    n.RestoreCursorLimit(&c, mut agent_cx)
    Assert(CloseCursorBlock(&c, mut bt, &agent_cx, n.open))
    n.SyncSampleCursor(&c, mut agent_cx)

    stats := n.SamplingStats()
    // Expected samples = 262,208 / 4096 ~= 64. Allow generous >4-sigma Poisson bounds [35, 100].
    Assert(stats.samples >= 35 && stats.samples <= 100)
    Assert(stats.sampled_bytes > 0)
    Assert(stats.total_bytes >= 262_144)

    // Phase 3: Disable sampling -> alloc_limit returns to full block_end and no new samples arrive.
    samples_before_disable := stats.samples
    n.DisableSampling(&c, mut agent_cx)
    Assert(!n.SamplingEnabled())
    _ = try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, 18, 0, 0, none)
    Assert(agent_cx.alloc_limit == Trunc[uint](c.ObjBase() +% u64(n.open +% 1) *% cage.BlockSize))
    Assert(n.SamplingStats().samples == samples_before_disable)
}

test "L8-04 HW4 regression: large refill past mean_interval, StressGc conservation, and u64::MAX interval" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)
    sid_512 := caps[61]
    sid_2048 := caps[253]
    sid_64 := caps[5]

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    agent_cx.lumen_fp = 0x2222_0000
    agent_cx.vm_sp = 0x2000_0040
    agent_cx.entry_top = 0x2000_0200

    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }

    // mean_interval == 0 must be rejected.
    Assert(!n.EnableSampling(&c, mut agent_cx, 0, 0x5A11_7E57, some(HwSampleObserver), none))
    Assert(!n.SamplingEnabled())

    // Regression 1: size_bytes > mean_interval across block boundaries must never fail BumpChecked after Refill.
    Assert(n.EnableSamplingWithSeed(&c, mut agent_cx, 128, 777, 0x5A11_7E57, some(HwSampleObserver), some(HwSampleStackObserver)))
    for k in 0..64 {
        sz: u64 = if (k & 1) == 0 { 512 } else { 2048 }
        sid: u32 = if (k & 1) == 0 { sid_512 } else { sid_2048 }
        idx := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, sz, sid, 0, 0, none)
        hdr := bt.ReadCell(&c, idx, cage.CellHeaderBytes).Must()
        Assert(hdr.U32(cage.OffShapeId) == sid)
    }

    // Regression 2: StressGcEveryAlloc with Nursery.Alloc preserves sampled_bytes + in_flight == total_bytes.
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()
    var root_objs := List[word.Value].New(sys.arena)
    defer {
        _ = root_objs.Done()
    }
    var src := HwTestSource(objs: mut root_objs)
    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var nroots := NurseryRoots[HwTestSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)

    n.Attach(parts.c, mut *parts.agent_cx)
    parts.agent_cx.lumen_fp = 0
    parts.agent_cx.vm_sp = 0
    parts.agent_cx.entry_top = 0
    parts.agent_cx.stress = StressGcEveryAlloc
    ClampForStress(mut *parts.agent_cx)
    Assert(n.EnableSamplingWithSeed(parts.c, mut *parts.agent_cx, 256, 999, 0x5A11_7E57, some(HwSampleObserver), none))
    for _ in 0..80 {
        cell := try n.Alloc(sys.arena, mut parts, mut nroots, 64, sid_64, 0, 0)
        _ = parts.bt.CellStoreValue(parts.c, cell, 64, 24, word.BoxInt32(42))
    }
    st_stress := n.SamplingStats()
    Assert(st_stress.samples >= 5 && st_stress.total_bytes >= 80 * 64)
    in_flight := n.sampling.cur_interval -% n.sampling.remaining
    Assert(st_stress.sampled_bytes +% in_flight == st_stress.total_bytes)

    // Regression 3: huge mean_interval (u64::MAX) clamps cleanly without float-to-int UB and keeps fast path open.
    parts.agent_cx.stress = 0
    Assert(n.EnableSamplingWithSeed(parts.c, mut *parts.agent_cx, 0xFFFF_FFFF_FFFF_FFFF, 12345, 0x5A11_7E57, some(HwSampleObserver), none))
    Assert(n.sampling.remaining >= 1)
    _ = try n.Alloc(sys.arena, mut parts, mut nroots, 512, sid_512, 0, 0)
    // Next allocation with StressGcEveryAlloc flushes the fast-path bytes cleanly through Collect/RecordStep.
    parts.agent_cx.stress = StressGcEveryAlloc
    ClampForStress(mut *parts.agent_cx)
    _ = try n.Alloc(sys.arena, mut parts, mut nroots, 512, sid_512, 0, 0)
    st_huge := n.SamplingStats()
    Assert(st_huge.total_bytes >= 1024 && st_huge.sampled_bytes +% (n.sampling.cur_interval -% n.sampling.remaining) == st_huge.total_bytes)
}

test "L8-04 HW2 regression: SweepBlock hole-line recycling prunes WalkIdTable and never reuses stale ID" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)
    sid_256 := caps[29]

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    // Fill >16 KiB live lines (66 x 256B) in the same block so KeepCandidates routes it to SweepBlock
    // rather than evacuation, then place dead cells (`pad_dead` in spill line, `hole_dead` in hole line).
    var root_objs := List[word.Value].New(sys.arena)
    defer {
        _ = root_objs.Done()
    }
    var live_cell: u32 = 0
    for j in 0..66 {
        lc := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, sid_256, 0, none)
        if j == 0 {
            live_cell = lc
        }
        try root_objs.Push(word.EncodeObjectUnchecked(lc))
    }
    pad_dead := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, sid_256, 0, none)
    hole_dead := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, sid_256, 0, none)
    Assert((live_cell >> 12) == (hole_dead >> 12))
    var src := HwTestSource(objs: mut root_objs)

    cycle.WalkIdsMut().Attach()
    id_live := try cycle.WalkIdsMut().GetOrAssign(live_cell)
    _ = try cycle.WalkIdsMut().GetOrAssign(pad_dead)
    id_hole_dead := try cycle.WalkIdsMut().GetOrAssign(hole_dead)
    Assert(cycle.WalkIds().Len() == 3)

    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var nroots := NurseryRoots[HwTestSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)

    // Sweep without EvacuateAll so block becomes Recyclable and hole lines call ClearLineStartBits.
    Assert(n.RunOldCycle(sys.arena, mut parts, mut nroots))
    Assert(parts.cycle.WalkIds().Get(live_cell) == id_live)
    Assert(parts.cycle.WalkIds().Get(pad_dead) == 0)
    Assert(parts.cycle.WalkIds().Get(hole_dead) == 0)
    Assert(parts.cycle.WalkIds().Len() == 1)

    // Allocate into recycled holes: lands in the swept block's holes and never collides with `id_hole_dead`!
    reused := try parts.old.PlaceOld(parts.c, parts.tbl, parts.pool, mut *parts.bt, mut *parts.chunks, &*parts.agent_cx, 256, sid_256, 0, none)
    Assert((reused >> 12) == (hole_dead >> 12))
    id_reused := try parts.cycle.WalkIdsMut().GetOrAssign(reused)
    Assert(id_reused != id_hole_dead && id_reused > id_hole_dead)

    // Also verify PruneDead drops entries whose start bit was cleared externally (e.g. PublicGC sweep).
    _ = parts.bt.ClearStartBit(reused)
    parts.cycle.WalkIdsMut().PruneDead(&*parts.bt)
    Assert(parts.cycle.WalkIds().Get(reused) == 0 && parts.cycle.WalkIds().Len() == 1)

    // Detach clears entries while keeping next_id strictly monotonic on re-Attach.
    prev_next := parts.cycle.WalkIds().NextId()
    parts.cycle.WalkIdsMut().Detach()
    Assert(!parts.cycle.WalkIds().IsAttached() && parts.cycle.WalkIds().Len() == 0 && parts.cycle.WalkIds().NextId() == prev_next)
    parts.cycle.WalkIdsMut().Attach()
    Assert(try parts.cycle.WalkIdsMut().GetOrAssign(live_cell) == prev_next)
}

test "L8-04 HW2 regression: SweepMixedPublicCellsWithIds prunes swept GcPublic cells from WalkIdTable" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)
    sid_256 := caps[29]
    layouts := Layouts(shapes: &shapes, types: &types)

    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, 1024)
    defer cycle.Release()
    cycle.AttachPublicGC(&pub_gc, 1)
    var s := sync.EngineSync.New()
    _ = pub_gc.proto.Join(mut s, 1)

    priv_keep := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, sid_256, 0, none)
    pub_dead := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, sid_256, 0, none)
    Assert((priv_keep >> 12) == (pub_dead >> 12))

    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = ag_blk.Free()
    }
    var ag := ag_blk.Split()
    var hp := roots.Heap.Of(mut ag)
    entries: [1]PublishEntry = [PublishEntry(idx: pub_dead, size_bytes: 256, is_string: false, is_slice: false, slice_parent: 0)]
    committed := CommitPublishBitsInCycle(&hp, &c, mut bt, mut cycle.pub_starts, entries[..], false, some(&pub_gc), 0)
    Assert(committed == 1 && bt.LoadState(pub_dead >> 12) == trusted.BlockStateMixed)

    cycle.WalkIdsMut().Attach()
    id_priv := try cycle.WalkIdsMut().GetOrAssign(priv_keep)
    id_pub_dead := try cycle.WalkIdsMut().GetOrAssign(pub_dead)
    Assert(id_priv != 0 && id_pub_dead != 0 && cycle.WalkIds().Len() == 2)

    c_num := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c_num != 0)
    _ = pub_gc.DrainWorklistStep(&c, &bt, layouts, Unbounded)
    pub_gc.proto.EnterSweep(mut s)
    cleared := SweepMixedPublicCellsWithIds(&c, mut bt, layouts, mut cycle.pub_starts, &pub_gc, cycle.owner, mut cycle.walk_ids)
    pub_gc.proto.FinishCycle(mut s)
    Assert(cleared == 1)
    Assert(cycle.WalkIds().Get(pub_dead) == 0)
    Assert(cycle.WalkIds().Get(priv_keep) == id_priv)
    Assert(cycle.WalkIds().Len() == 1)
}
