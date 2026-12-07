import barrier
import cage
import cx
import oct_platform.vm
import stack
import trusted
import word

// regression tests:
// 1. Nursery.AdaptForPause survival-dominated guard (>= 256 KiB or per_mille > 50) and 16x working floor.
// 2. Large-triggered OldCycle fast-finish marking/sweeping in 1 safepoint keeping large_live_after small.
// 3. LargeAllocator bounded committed free-run cache: reuse, split, coalescing without domino decommit,
// budget cap enforcement, fragmentation eviction, ReleaseUnused, ReleasePrivate, and header safety.

view struct W3cRoots {
    items: List[word.Value]
}

W3cRoots.Done(self) {
    W3cRoots(items) := self
    _ = items.Done()
}

impl RootSource for W3cRoots {
    RangeCount(&self): u32 {
        return 1
    }

    RangeLen(&self, r: u32): u32 {
        return if r == 0 { Trunc[u32](Cast[u64](self.items.Len())) } else { 0 }
    }

    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Globals
    }

    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](RootIndex(n))
        return if i < self.items.Len() { self.items.Items()[i] } else { word.Undefined }
    }

    StoreRoot(mut self, n: u32, v: word.Value) {
        i := Cast[int](RootIndex(n))
        if i < self.items.Len() {
            self.items.ItemsMut()[i] = v
        }
    }

    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

test "W3C Nursery.AdaptForPause holds capacity on 650 KB live survival and guards >= 256 KiB or > 50 per-mille" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var n := Nursery.New(&a, 1)
    defer n.Forget()

    // Grow nursery capacity 64 -> 128 -> 256 -> 512 blocks.
    n.Adapt(u64(64) * cage.BlockSize, 64)
    n.Adapt(u64(128) * cage.BlockSize, 128)
    Assert(n.CapacityBlocks() == 256)

    // keys.json working set: ~650 KB (~21 blocks) live in a 256-block nursery (per_mille = 81) taking 1.8-3.0 ms.
    // Must NOT collapse capacity back down to 84 blocks!
    n.AdaptForPause(1_800_000, 650 * 1024, 81)
    Assert(n.CapacityBlocks() == 256 && n.PauseShrinkCount() == 0)
    n.AdaptForPause(3_000_000, 650 * 1024, 81)
    Assert(n.CapacityBlocks() == 256 && n.PauseShrinkCount() == 0)

    // Even at 512 blocks where 650 KB is only 40 per-mille (<= 50), survived_bytes >= 256 KiB guards against shrinking.
    n.Adapt(u64(256) * cage.BlockSize, 256)
    Assert(n.CapacityBlocks() == 512)
    n.AdaptForPause(2_500_000, 650 * 1024, 40)
    Assert(n.CapacityBlocks() == 512 && n.PauseShrinkCount() == 0)
    n.AdaptForPause(2_500_000, NurserySurvivalGuardBytes, 15)
    Assert(n.CapacityBlocks() == 512 && n.PauseShrinkCount() == 0)

    // Even with tiny survived_bytes (< 256 KiB), per_mille > 50 holds capacity to prevent oscillation with Adapt.
    n.AdaptForPause(2_500_000, 64 * 1024, NurserySurvivalGuardPerMille +% 1)
    Assert(n.CapacityBlocks() == 512 && n.PauseShrinkCount() == 0)

    // Low-survival pause (< 256 KiB AND <= 50 per-mille) shrinks cleanly and respects 16 * survived_blocks floor.
    // 7 blocks (224 KiB < 256 KiB), per_mille = 14 -> 512 >> 2 = 128 > 16 * 7 = 112 -> shrinks to 128.
    n.AdaptForPause(3_000_000, u64(7) * cage.BlockSize, 14)
    Assert(n.CapacityBlocks() == 128 && n.PauseShrinkCount() == 1)
    // Another severe spike (128 >> 2 = 32) clamps to 16 * 7 = 112 blocks!
    n.AdaptForPause(3_000_000, u64(7) * cage.BlockSize, 45)
    Assert(n.CapacityBlocks() == 112 && n.PauseShrinkCount() == 2)
}

test "W3C LargeAllocator committed free-run cache: reuse, split, no domino decommit, budget cap, eviction, ReleaseUnused" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(16_384, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var agent_cx := cx.NewCx()

    // 1. Allocate 8 x 504 KiB (126 pages each = 1008 pages in chunk 1, leaving [1008..1024) 16 pages uncommitted).
    run_sz: u64 = 126 * LargePageBytes
    var idxs: [8]u32 = [0; 8]
    for i in 0..8 {
        idxs[i] = try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, run_sz, 701, 0, false, none)
        // Write non-zero sentinel into word 1 and body to verify fresh header initialization upon reuse.
        Assert(bt.CellStoreValue(&c, idxs[i], run_sz, 8, 0xDEAD_BEEF_CAFE_BABE))
        Assert(bt.CellStoreValue(&c, idxs[i], run_sz, 16, 0x1122_3344_5566_7788))
    }
    Assert(large.ChunksAcquired() == 1 && large.CommittedFreeBytes() == 0 && large.DecommittedPages() == 0)

    // Free in reverse order (starting with [882..1008) adjacent to uncommitted tail [1008..1024)):
    // Must coalesce all 8 into one committed [0..1008) run with ZERO domino decommits!
    var rev := 7
    for rev >= 0 {
        Assert(large.FreeLarge(&c, &tbl, mut bt, idxs[rev], none))
        rev -= 1
    }
    Assert(large.LiveCount() == 0 && large.DecommittedPages() == 0)
    Assert(large.CommittedFreeBytes() == 8 * run_sz)

    // Reallocate 8 x 504 KiB: must hit committed cache (0 decommits, 0 new chunks, fresh words 0 & 1!).
    for i in 0..8 {
        idx := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, run_sz, 702 +% Cast[u32](i), 0x03, false, none)
        Assert(bt.CellLoadShapeId(&c, idx, run_sz) == 702 +% Cast[u32](i))
        Assert(bt.CellLoadValue(&c, idx, run_sz, 8) == 0)
        Assert(bt.HasStartBit(idx) && bt.LoadLargeRun(idx) == 126)
        idxs[i] = idx
    }
    Assert(large.ChunksAcquired() == 1 && large.DecommittedPages() == 0 && large.CommittedFreeBytes() == 0)

    // 2. Budget cap test: allocate 24 x 504 KiB (12,096 KiB > LargeCommittedCacheMaxBytes = 10 MiB) across 3 chunks and free all.
    // Checking the budget BEFORE coalescing ensures over-budget frees decommit ONLY the incoming run without evicting
    // already-cached warm neighbors (keeping CommittedFreeBytes near LargeCommittedCacheMaxBytes!).
    var more: [16]u32 = [0; 16]
    for i in 0..16 {
        more[i] = try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, run_sz, 720, 0, false, none)
    }
    Assert(large.ChunksAcquired() == 3)
    for i in 0..8 {
        Assert(large.FreeLarge(&c, &tbl, mut bt, idxs[i], none))
    }
    for i in 0..16 {
        Assert(large.FreeLarge(&c, &tbl, mut bt, more[i], none))
    }
    Assert(large.LiveCount() == 0)
    Assert(large.CommittedFreeBytes() <= LargeCommittedCacheMaxBytes)
    Assert(large.CommittedFreeBytes() == 20 * run_sz)
    Assert(large.DecommittedPages() == 4 * 126)

    // 3. ReleaseUnused decommits all cached committed runs and restores exact 0 accounting.
    rel := large.ReleaseUnused(&c, &tbl, mut bt, none)
    Assert(rel > 0 && large.CommittedFreeBytes() == 0)

    // 4. Fragmentation eviction test: split chunk 1 into [0..504) committed + [504..1024) uncommitted,
    // then request 3 MiB (768 pages): must evict+coalesce and reuse an existing chunk without opening chunk 4!
    chunks_before := large.ChunksAcquired()
    half_sz: u64 = 504 * LargePageBytes
    h1 := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, half_sz, 730, 0, false, none)
    Assert(large.FreeLarge(&c, &tbl, mut bt, h1, none))
    Assert(large.CommittedFreeBytes() == half_sz)
    big_req: u64 = 768 * LargePageBytes
    b_idx := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, big_req, 731, 0, false, none)
    Assert(large.ChunksAcquired() == chunks_before)
    Assert(large.FreeLarge(&c, &tbl, mut bt, b_idx, none))

    // 5. ReleasePrivate tears down all remaining committed private free runs cleanly.
    Assert(large.CommittedFreeBytes() > 0)
    large.ReleasePrivate(&c, &tbl, mut bt, none)
    Assert(large.CommittedFreeBytes() == 0 && large.LiveCount() == 0)
}

test "W3C OldCycle large-triggered cycle drains fast in one safepoint and sweeps dead large cells immediately" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(16_384, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var lg := LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var cyc := try OldCycle.New(&a, &pool, 1, 1, 4096)
    defer cyc.Release()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var n := Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    n.Attach(&c, mut agent_cx)
    var src := W3cRoots(items: List[word.Value].New(&a))
    defer src.Done()

    // Seed 64 live nursery objects rooted in src + 1 live rooted large cell (512 KiB).
    obj_sid := caps[2]
    obj_sz: u64 = 32
    for _ in 0..64 {
        oi := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, obj_sz, obj_sid, 0, 0, none)
        Assert(c.InitWord1(n.OpenBounds(&agent_cx), oi, obj_sz, 0, 0))
        Assert(c.InitValueSlot(n.OpenBounds(&agent_cx), oi, obj_sz, 16, word.BoxInt32(7)))
        Assert(c.InitValueSlot(n.OpenBounds(&agent_cx), oi, obj_sz, 24, word.Undefined))
        try src.items.Push(word.EncodeObjectUnchecked(oi))
    }
    lg_sz: u64 = 512 * 1024
    lg_shape := u32(TBoundsFirst +% 4)
    live_lg := try lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, lg_sz, lg_shape, 0, false, none)
    Assert(bt.CellStoreRef32(&c, live_lg, lg_sz, 8, Trunc[u32](lg_sz -% 16)))
    try src.items.Push(word.EncodeObjectUnchecked(live_lg))

    // Allocate 17 dead large cells (17 * 512 KiB = 8.5 MiB > LargeTriggerMinBytes = 8 MiB).
    for _ in 0..17 {
        dead_lg := try lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, lg_sz, lg_shape, 0, false, none)
        Assert(bt.CellStoreRef32(&c, dead_lg, lg_sz, 8, Trunc[u32](lg_sz -% 16)))
    }
    Assert(lg.LiveCount() == 18)
    Assert(cyc.DueWithLarge(&old, some(&lg), 0))

    // One single DriveOldSpace call must promote nursery, drain marking with LargeAssistCells, sweep all 17 dead
    // large cells, and finish small sweep cleanly back to PhaseIdle!
    layouts := Layouts(shapes: &shapes, types: &types)
    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx,
        agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cyc, large: mut lg,
    )
    var roots := NurseryRoots[W3cRoots](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    Assert(n.DriveOldSpace(&a, mut parts, mut roots))
    Assert(cyc.Phase() == PhaseIdle)
    Assert(!cyc.LargeTriggered())
    Assert(cyc.Stats().freed_large == 17)
    Assert(lg.LiveCount() == 1 && lg.LiveBytes() == lg_sz)
    Assert(cyc.LargeLiveAfter() == lg_sz)
    Assert(bt.HasStartBit(live_lg))
    Assert(lg.CommittedFreeBytes() > 0 && lg.CommittedFreeBytes() <= LargeCommittedCacheMaxBytes)
}

test "W3C B1: coalesced sub-64KiB private large runs enforce LargeCommittedCacheMaxBytes and AL6 decommit" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(16_384, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1

    // Allocate 1,000 x 12 KiB (3-page, < LargeDecommitPages = 16) private large cells (~11.7 MiB > 10 MiB cap).
    small_sz: u64 = 3 * LargePageBytes
    var idxs := List[u32].New(&a)
    defer {
        _ = idxs.Done()
    }
    for _ in 0..1000 {
        idx := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, small_sz, 740, 0, false, none)
        try idxs.Push(idx)
    }
    Assert(large.LiveCount() == 1000)

    // Free all 1,000 cells: coalescing adjacent 3-page runs past 64 KiB must enforce LargeCommittedCacheMaxBytes
    // and decommit excess pages rather than leaving all ~11.7 MiB committed forever.
    for i in 0..1000 {
        Assert(large.FreeLarge(&c, &tbl, mut bt, idxs.Items()[i], none))
    }
    Assert(large.LiveCount() == 0)
    Assert(large.CommittedFreeBytes() <= LargeCommittedCacheMaxBytes)
    Assert(large.DecommittedPages() > 0)
}
