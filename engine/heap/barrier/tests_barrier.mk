// Why: verifies write-barrier fast paths, SATB logging, evacuation recording, generational remembering, range barriers, and visibility checks.
// What: tests covering `WriteBarrierValue`, `WriteBarrierRef32`, initializing-store elision, `BarrierRangeValue`, `BarrierRangeRef32`, and mixed-block visibility backstops.
// How: constructs synthetic cages, block tables, and `BarrierContext` instances over test arenas and exercises both fast and slow paths.

import cage
import cx
import oct_platform.vm
import trusted
import word

const GranulesPerBlock: u32 = 4096

BoxObj(idx: u32): word.Value {
    return word.EncodeObjectUnchecked(idx)
}

test "BR1 BR2 BR3 fast path SATB marking generational evacuation and H9 backstop" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut res_tbl)

    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var bt := trusted.BlockTable.New(1024, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    bt.EnsureChunkMeta(&pool, 1) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }

    // Commit 5 blocks in chunk 1 (128..132):
    // 128: OldPrivate, 129: Nursery, 130: OldPrivate (evac candidate), 131: Public, 132: Mixed.
    c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 5) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(bt.TryTransitionState(128, trusted.BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(129, trusted.BlockStateNursery, 1, 0))
    Assert(bt.TryTransitionState(130, trusted.BlockStateOldPrivate, 1, trusted.BlockFlagEvacCandidate))
    Assert(bt.TryTransitionState(131, trusted.BlockStatePublic, 0, 0))
    Assert(bt.TryTransitionState(132, trusted.BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(132, trusted.BlockStateMixed, 1, 0))

    old_idx: u32 = 128 *% GranulesPerBlock
    nur_idx: u32 = 129 *% GranulesPerBlock
    evac_idx: u32 = 130 *% GranulesPerBlock
    pub_idx: u32 = 131 *% GranulesPerBlock
    mix_idx: u32 = 132 *% GranulesPerBlock
    old_sz: u64 = 64

    Assert(bt.SetStartBit(old_idx))
    Assert(bt.SetStartBit(nur_idx))
    Assert(bt.SetStartBit(evac_idx))
    Assert(bt.SetStartBit(pub_idx))
    Assert(bt.SetStartBit(mix_idx))

    Assert(bt.CellInitWord0(&c, old_idx, old_sz, 10, 0, 0, 0))
    Assert(bt.CellInitWord0(&c, pub_idx, old_sz, 10, 0, cage.GcPublic | cage.GcBarrier, 0))
    Assert(bt.CellInitWord0(&c, mix_idx, old_sz, 10, 0, cage.GcBarrier, 0))

    var agent_cx := cx.NewCx()
    var bctx := BarrierContext.NewWithCaps(&a, &pool, 2, 2, 2, mut agent_cx) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }

    // 1. BR1 fast path when barrier_state == 0 and GcBarrier == 0: zero slow calls.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, BoxObj(evac_idx)))
    Assert(WriteBarrierRef32(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 24, evac_idx))
    Assert(bctx.SlowCallCount() == 0)
    Assert(word.RefIndex(bt.CellLoadValue(&c, old_idx, old_sz, 16)) == evac_idx)
    Assert(bt.CellLoadRef32(&c, old_idx, old_sz, 24) == evac_idx)

    // 2. BR1 SATB marking logs overwritten references (both Value and Ref32) even when cleared to Int32 / 0.
    agent_cx.barrier_state = BarrierStatePrivateMark
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, word.BoxInt32(42)))
    Assert(WriteBarrierRef32(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 24, 0))
    Assert(bctx.SatbTotalLogged() == 2)
    Assert(bctx.SlowCallCount() == 0)

    // Public marking cycle bit also triggers SATB logging.
    agent_cx.barrier_state = BarrierStatePublicMark
    bctx.SetPublicCycle(true)
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, BoxObj(old_idx)))
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, word.BoxInt32(7)))
    Assert(bctx.SatbTotalLogged() == 3)

    // Drain SATB and verify both logged refs are recovered cleanly.
    var logged := List[u32].New(&a)
    drained := bctx.DrainSatbInto(mut agent_cx, mut logged).Must()
    Assert(drained == 3)
    Assert(logged.Items()[0] == evac_idx)
    Assert(logged.Items()[1] == evac_idx)
    Assert(logged.Items()[2] == old_idx)

    // Offset 8 (a no-word-1 layout's first internal word) logs its old reference while marking and stores.
    agent_cx.barrier_state = BarrierStatePrivateMark
    bctx.SetPublicCycle(false)
    logged_before := bctx.SatbTotalLogged()
    Assert(bt.CellStoreValue(&c, old_idx, old_sz, 8, BoxObj(evac_idx)))
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 8, word.BoxInt32(1)))
    Assert(bctx.SatbTotalLogged() == logged_before +% 1 && bt.CellLoadValue(&c, old_idx, old_sz, 8) == word.BoxInt32(1))
    Assert(bt.CellStoreValue(&c, old_idx, old_sz, 8, 0))

    // 3. BR1 + BR3 SATB buffer flush + rescan fallback when 2-buffer pool overflows.
    agent_cx.barrier_state = BarrierStatePrivateMark
    bctx.SetPublicCycle(false)
    var fill_i: u32 = 0
    for fill_i < (trusted.DefaultSatbBufferEntries *% 2) +% 1 {
        Assert(bt.CellStoreValue(&c, old_idx, old_sz, 16, BoxObj(old_idx)))
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, word.BoxInt32(0)))
        fill_i = fill_i +% 1
    }
    Assert(bctx.SatbFlushCount() >= 2)
    Assert(bctx.SatbRescanFallbackCount() >= 1)
    Assert((bt.GetDesc(128).flags & trusted.BlockFlagRescan) != 0)
    agent_cx.barrier_state = BarrierStateIdle

    // 4. BR2 (c) generational barrier: OldPrivate cell with GcBarrier stores nursery ref -> remembered once & GcBarrier cleared!
    _ = bt.CellFetchOrGc(&c, old_idx, old_sz, cage.GcBarrier)
    prev_slow := bctx.SlowCallCount()
    // Word 0 is refused before the slow path: nothing is remembered for a store that fails.
    Assert(!WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 0, BoxObj(nur_idx)))
    Assert(bctx.SlowCallCount() == prev_slow && bctx.RememberedCount() == 0)
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert(bctx.SlowCallCount() == prev_slow +% 1)
    Assert(bctx.RememberedCount() == 1)
    Assert(bctx.RememberedLen() == 1)
    Assert(bctx.GetRemembered(0) == old_idx)
    old_gc := bt.CellLoadGc(&c, old_idx, old_sz)
    Assert((old_gc & cage.GcRemembered) != 0)
    Assert((old_gc & cage.GcBarrier) == 0)

    // Second nursery store on the already-remembered cell sees clear GcBarrier -> fast path!
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert(bctx.SlowCallCount() == prev_slow +% 1)

    // 5. BR2 (b) evacuation candidate slot recording + BR3 overflow clearing BlockFlagEvacCandidate.
    Assert(WriteBarrierRef32(&c, mut bt, mut bctx, mut agent_cx, mix_idx, old_sz, 24, evac_idx))
    Assert(bctx.EvacCount() == 1)
    ev0 := bctx.GetEvacSlot(0)
    Assert(ev0.obj_idx == mix_idx && ev0.field_off == 24)
    Assert(WriteBarrierRef32(&c, mut bt, mut bctx, mut agent_cx, mix_idx, old_sz, 28, evac_idx))
    Assert(bctx.EvacCount() == 2)
    // Capacity is 2, so 3rd evac write clears BlockFlagEvacCandidate.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, mix_idx, old_sz, 32, BoxObj(evac_idx)))
    Assert((bt.GetDesc(130).flags & trusted.BlockFlagEvacCandidate) == 0)

    // 6. BR3 tiny-reserve remembered-set overflow sets overflow_flag and BlockFlagDirty.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, mix_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert(bctx.RememberedCount() == 2)
    Assert(bt.TryTransitionState(132, trusted.BlockStatePublic, 0, 0) || true)
    // Add another OldPrivate cell (128 + 8 granules) and overflow capacity 2.
    old2_idx := old_idx +% 8
    Assert(bt.SetStartBit(old2_idx))
    Assert(bt.CellInitWord0(&c, old2_idx, old_sz, 10, 0, cage.GcBarrier, 0))
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old2_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert(bctx.HasOverflow())
    Assert((bt.GetDesc(128).flags & trusted.BlockFlagDirty) != 0)
    bctx.ClearOverflow()
    Assert(!bctx.HasOverflow())

    // 7. BR2 (d) H9 visibility backstop: disabled -> no FlagIntegrity; enabled -> public storing private sets FlagIntegrity.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert((agent_cx.flags & cx.FlagIntegrity) == 0)
    bctx.SetBackstop(true)
    // Storing public ref into public cell is allowed even with backstop enabled.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, old_sz, 16, BoxObj(pub_idx)))
    Assert((agent_cx.flags & cx.FlagIntegrity) == 0)
    // Storing private ref into public cell triggers FlagIntegrity!
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, old_sz, 16, BoxObj(nur_idx)))
    Assert((agent_cx.flags & cx.FlagIntegrity) != 0)
    Assert(bctx.VisibilityViolations() == 1)
    // Storing a reference into a BlockStateFree block into a public cell also triggers FlagIntegrity!
    agent_cx.flags = 0
    free_idx: u32 = 133 *% GranulesPerBlock
    Assert(bt.GetDescForIndex(free_idx).state == trusted.BlockStateFree)
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, old_sz, 24, BoxObj(free_idx)))
    Assert((agent_cx.flags & cx.FlagIntegrity) != 0)
    Assert(bctx.VisibilityViolations() == 2)

    bctx.Release()
    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "BR4 initializing store elision nursery and old cells" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut res_tbl)

    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var bt := trusted.BlockTable.New(1024, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    bt.EnsureChunkMeta(&pool, 1) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 2) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(bt.TryTransitionState(128, trusted.BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(129, trusted.BlockStateNursery, 1, 0))

    old_idx: u32 = 128 *% GranulesPerBlock
    nur_idx: u32 = 129 *% GranulesPerBlock
    cell_sz: u64 = 64
    Assert(bt.SetStartBit(old_idx))
    Assert(bt.SetStartBit(nur_idx))

    // Initialize nursery cell via BR4 InitValueNoBarrier / InitRef32NoBarrier (even while marking!).
    bounds := cage.NurseryBounds(start_index: nur_idx, top_index: nur_idx +% 8, limit_index: nur_idx +% GranulesPerBlock)
    Assert(c.InitWord0(bounds, nur_idx, cell_sz, 11, 0, 0, 0))
    Assert(c.InitWord1(bounds, nur_idx, cell_sz, 0, 0))
    Assert(InitValueNoBarrier(&c, bounds, nur_idx, cell_sz, 16, word.BoxInt32(99)))
    Assert(InitRef32NoBarrier(&c, bounds, nur_idx, cell_sz, 24, old_idx))
    Assert(word.UnboxInt32(c.LoadValueSlot(bounds, nur_idx, cell_sz, 16)) == 99)
    Assert(c.LoadRef32(bounds, nur_idx, cell_sz, 24) == old_idx)

    // Pre-seed stale reference words in old_idx to verify BR4 InitOld* elides SATB read when marking is active!
    Assert(bt.CellInitWord0(&c, old_idx, cell_sz, 11, 0, cage.GcBarrier, 0))
    Assert(bt.CellInitValue(&c, old_idx, cell_sz, 16, BoxObj(nur_idx)))
    Assert(bt.CellStoreRef32(&c, old_idx, cell_sz, 24, nur_idx))

    var agent_cx := cx.NewCx()
    {
        var bctx := BarrierContext.New(&a, &pool, mut agent_cx) else {
            Assert(false)
            bt.Release(&pool)
            pool.Close()
            _ = ts.Teardown(mut res_tbl)
            return
        }
        defer bctx.Release()
        agent_cx.barrier_state = BarrierStatePrivateMark

        // InitOldValueBarrier / InitOldRef32Barrier must NOT SATB-log stale old bytes, while still remembering nursery targets!
        Assert(InitOldValueBarrier(&c, mut bt, mut bctx, mut agent_cx, old_idx, cell_sz, 16, BoxObj(nur_idx)))
        Assert(bctx.SatbTotalLogged() == 0)
        Assert(bctx.RememberedLen() == 1)
        Assert(bctx.GetRemembered(0) == old_idx)

        // Second InitOldRef32Barrier sees GcBarrier cleared -> no extra slow call and no SATB log.
        prev_slow := bctx.SlowCallCount()
        Assert(InitOldRef32Barrier(&c, mut bt, mut bctx, mut agent_cx, old_idx, cell_sz, 24, nur_idx))
        Assert(bctx.SatbTotalLogged() == 0)
        Assert(bctx.SlowCallCount() == prev_slow)
    }
    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "BR8 BarrierRangeValue and BarrierRangeRef32 overlap SATB evac and remembered set" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut res_tbl)

    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var bt := trusted.BlockTable.New(1024, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    bt.EnsureChunkMeta(&pool, 1) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 4) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(bt.TryTransitionState(128, trusted.BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(129, trusted.BlockStateNursery, 1, 0))
    Assert(bt.TryTransitionState(130, trusted.BlockStateOldPrivate, 1, trusted.BlockFlagEvacCandidate))

    old_idx: u32 = 128 *% GranulesPerBlock
    nur_idx: u32 = 129 *% GranulesPerBlock
    evac_idx: u32 = 130 *% GranulesPerBlock
    cell_sz: u64 = 128

    Assert(bt.SetStartBit(old_idx))
    Assert(bt.SetStartBit(nur_idx))
    Assert(bt.SetStartBit(evac_idx))
    Assert(bt.CellInitWord0(&c, old_idx, cell_sz, 12, 0, cage.GcBarrier, 0))

    var agent_cx := cx.NewCx()
    var bctx := BarrierContext.New(&a, &pool, mut agent_cx) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }

    // Seed 6 value slots [16..56]: slots 0..3 hold nur_idx, evac_idx, Int(10), Int(20); slots 4..5 hold old_idx, evac_idx.
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 16, BoxObj(nur_idx)))
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 24, BoxObj(evac_idx)))
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 32, word.BoxInt32(10)))
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 40, word.BoxInt32(20)))
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 48, BoxObj(old_idx)))
    Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 56, BoxObj(evac_idx)))

    // Marking active: backward overlapping copy of 4 words from off 16 -> off 32 overwrites slots [32,40,48,56].
    // Overwritten refs in [32..56] are old_idx (at 48) and evac_idx (at 56), so 2 SATB logs expected!
    // Moved data brings nur_idx and evac_idx into [32,40], recording evac slot once and remembering old_idx once!
    agent_cx.barrier_state = BarrierStatePrivateMark
    Assert(BarrierRangeValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, cell_sz, 16, 32, 4))
    Assert(word.RefIndex(bt.CellLoadValue(&c, old_idx, cell_sz, 32)) == nur_idx)
    Assert(word.RefIndex(bt.CellLoadValue(&c, old_idx, cell_sz, 40)) == evac_idx)
    Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 48)) == 10)
    Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 56)) == 20)
    Assert(bctx.SatbTotalLogged() == 2)
    Assert(bctx.EvacCount() == 1)
    Assert(bctx.RememberedLen() == 1)

    // Forward overlapping copy of 4 words from off 32 -> off 24 overwrites [24,32,40,48] (holding evac, nur, evac, 10 -> 3 refs).
    Assert(BarrierRangeValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, cell_sz, 32, 24, 4))
    Assert(word.RefIndex(bt.CellLoadValue(&c, old_idx, cell_sz, 24)) == nur_idx)
    Assert(word.RefIndex(bt.CellLoadValue(&c, old_idx, cell_sz, 32)) == evac_idx)
    Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 40)) == 10)
    Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 48)) == 20)
    Assert(bctx.SatbTotalLogged() == 5)

    // Non-overlapping BarrierRangeRef32 on cell old_idx + 16 granules (off 16..32 -> 40..56).
    old_r32 := old_idx +% 16
    Assert(bt.SetStartBit(old_r32))
    Assert(bt.CellInitWord0(&c, old_r32, cell_sz, 13, 0, cage.GcBarrier, 0))
    Assert(bt.CellStoreRef32(&c, old_r32, cell_sz, 16, nur_idx))
    Assert(bt.CellStoreRef32(&c, old_r32, cell_sz, 20, evac_idx))
    Assert(bt.CellStoreRef32(&c, old_r32, cell_sz, 40, old_idx))
    Assert(bt.CellStoreRef32(&c, old_r32, cell_sz, 44, 0))

    Assert(BarrierRangeRef32(&c, mut bt, mut bctx, mut agent_cx, old_r32, cell_sz, 16, 40, 2))
    Assert(bt.CellLoadRef32(&c, old_r32, cell_sz, 40) == nur_idx)
    Assert(bt.CellLoadRef32(&c, old_r32, cell_sz, 44) == evac_idx)
    Assert(bctx.SatbTotalLogged() == 6)
    Assert(bctx.RememberedLen() == 2)
    Assert(bctx.EvacCount() >= 2)

    // H9's backstop through the range loop (BR8 step 4, V8's per-referent read): a public cell that receives a public
    // reference by a move counts nothing; one that receives a nursery reference sets FlagIntegrity and counts once.
    pub_idx: u32 = 131 *% GranulesPerBlock
    Assert(bt.TryTransitionState(131, trusted.BlockStatePublic, 0, 0))
    Assert(bt.SetStartBit(pub_idx))
    Assert(bt.CellInitWord0(&c, pub_idx, cell_sz, 14, 0, cage.GcBarrier, 0))
    Assert(bt.CellStoreValue(&c, pub_idx, cell_sz, 16, BoxObj(pub_idx)))
    Assert(bt.CellStoreValue(&c, pub_idx, cell_sz, 24, BoxObj(nur_idx)))
    bctx.SetBackstop(true)
    Assert(BarrierRangeValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, cell_sz, 16, 32, 1))
    Assert((agent_cx.flags & cx.FlagIntegrity) == 0 && bctx.VisibilityViolations() == 0)
    Assert(BarrierRangeValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, cell_sz, 24, 40, 1))
    Assert((agent_cx.flags & cx.FlagIntegrity) != 0 && bctx.VisibilityViolations() == 1)
    bctx.SetBackstop(false)

    // Invalid alignment / out-of-bounds range cleanly rejected.
    Assert(!BarrierRangeValue(&c, mut bt, mut bctx, mut agent_cx, old_idx, cell_sz, 12, 32, 2))
    Assert(!BarrierRangeRef32(&c, mut bt, mut bctx, mut agent_cx, old_r32, cell_sz, 18, 40, 2))
    Assert(!BarrierRangeRef32(&c, mut bt, mut bctx, mut agent_cx, old_r32, cell_sz, 120, 40, 4))

    bctx.Release()
    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "L6-01 BR2 (d) H9 backstop handles BlockStateMixed public and private cells" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut res_tbl)
    try c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 4)
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    try bt.EnsureChunkMeta(&pool, 1)

    mix_pub: u32 = 130 *% GranulesPerBlock
    mix_priv: u32 = mix_pub +% 8
    pub_idx: u32 = 131 *% GranulesPerBlock
    Assert(bt.TryTransitionState(130, trusted.BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(130, trusted.BlockStateMixed, 1, 0))
    Assert(bt.TryTransitionState(131, trusted.BlockStatePublic, 0, 0))
    Assert(bt.SetStartBit(mix_pub) && bt.SetStartBit(mix_priv) && bt.SetStartBit(pub_idx))
    sz: u64 = 32
    Assert(bt.CellInitWord0(&c, mix_pub, sz, 10, 0, cage.GcPublic | cage.GcPinned | cage.GcBarrier, 0))
    Assert(bt.CellInitWord0(&c, mix_priv, sz, 10, 0, cage.GcBarrier, 0))
    Assert(bt.CellInitWord0(&c, pub_idx, sz, 10, 0, cage.GcPublic | cage.GcPinned | cage.GcBarrier, 0))

    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var bctx := try BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    bctx.SetBackstop(true)
    Assert(bctx.BackstopEnabled())

    // Public cell (both BlockStatePublic and GcPublic in BlockStateMixed) can reference GcPublic in BlockStateMixed.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, sz, 16, BoxObj(mix_pub)))
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, mix_pub, sz, 16, BoxObj(pub_idx)))
    // Private cell in BlockStateMixed can reference another private cell in BlockStateMixed.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, mix_priv, sz, 16, BoxObj(mix_priv)))
    Assert((agent_cx.flags & cx.FlagIntegrity) == 0 && bctx.VisibilityViolations() == 0)

    // Public cell receiving private cell in BlockStateMixed triggers FlagIntegrity.
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub_idx, sz, 16, BoxObj(mix_priv)))
    Assert((agent_cx.flags & cx.FlagIntegrity) != 0 && bctx.VisibilityViolations() == 1)

    // GcPublic cell in BlockStateMixed receiving private cell triggers FlagIntegrity.
    agent_cx.flags = 0
    Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, mix_pub, sz, 16, BoxObj(mix_priv)))
    Assert((agent_cx.flags & cx.FlagIntegrity) != 0 && bctx.VisibilityViolations() == 2)
}
