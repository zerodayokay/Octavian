import cage
import cx
import oct_base.sync
import oct_platform.vm
import trusted
import tuning

test "W2D LargeAllocator LiveBytes and OldCycle.DueWithLarge 16 MiB + 50% live trigger" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(65536, 4096)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var lg := LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var cyc := try OldCycle.New(&a, &pool, 1, 1, 256)
    defer cyc.Release()
    var agent_cx := cx.NewCx()

    Assert(lg.PrivateAllocatedBytes() == 0 && lg.LiveBytes() == 0)
    Assert(!cyc.DueWithLarge(&old, some(&lg), 0))

    // Public large allocations must not inflate private accounting or trigger private OldCycle.
    pub_sz: u64 = 32768
    pub_idx := try lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, pub_sz, 200, 0, true, none)
    Assert(lg.PrivateAllocatedBytes() == 0 && lg.LiveBytes() == 0)
    Assert(lg.FreeLarge(&c, &tbl, mut bt, pub_idx, none))
    Assert(lg.LiveBytes() == 0)

    // Allocate 2 x 4 MiB (= 8 MiB == LargeTriggerMinBytes exactly): still not strictly greater than LargeTriggerMinBytes.
    chunk_sz: u64 = 4 * 1024 * 1024
    Assert(LargeTriggerMinBytes == 2 * chunk_sz)
    var allocs: [3]u32 = [0; 3]
    for i in 0..2 {
        allocs[i] = try lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, chunk_sz, 201, 0, false, none)
    }
    Assert(lg.PrivateAllocatedBytes() == 2 * chunk_sz && lg.LiveBytes() == 2 * chunk_sz)
    Assert(!cyc.Due(&old, 0))
    Assert(!cyc.DueWithLarge(&old, some(&lg), 0))

    // One more 32 KiB private large allocation pushes large_since > LargeTriggerMinBytes -> DueWithLarge triggers!
    extra_sz: u64 = 32768
    allocs[2] = try lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, extra_sz, 202, 0, false, none)
    Assert(lg.PrivateAllocatedBytes() == 2 * chunk_sz + extra_sz)
    Assert(lg.LiveBytes() == 2 * chunk_sz + extra_sz)
    Assert(!cyc.Due(&old, 0))
    Assert(cyc.DueWithLarge(&old, some(&lg), 0))

    // Freeing all 3 private large allocations brings LiveBytes back to 0 without underflow, while PrivateAllocatedBytes stays cumulative.
    for i in 0..3 {
        Assert(lg.FreeLarge(&c, &tbl, mut bt, allocs[i], none))
    }
    Assert(lg.LiveBytes() == 0 && lg.LiveCount() == 0)
    Assert(lg.PrivateAllocatedBytes() == 2 * chunk_sz + extra_sz)
}

test "W2D Nursery.AdaptForPause survival-dominated guard and 16x working-set floor" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var n := Nursery.New(&a, 1)
    defer n.Forget()

    // Starts lazily at 64 blocks (2 MiB).
    Assert(tuning.NurseryStartBlocks == 64 && n.CapacityBlocks() == 64)

    // Grow capacity to 256 blocks via survival.
    n.Adapt(u64(64) * cage.BlockSize, 64)
    n.Adapt(u64(128) * cage.BlockSize, 128)
    Assert(n.CapacityBlocks() == 256)

    // Survival-dominated pauses (per_mille > 50 or survived_bytes >= 256 KiB) must never shrink capacity even on severe spikes.
    n.AdaptForPause(2_500_000, u64(64) * cage.BlockSize, 201)
    Assert(n.CapacityBlocks() == 256 && n.PauseShrinkCount() == 0)
    n.AdaptForPause(5_000_000, u64(21) * cage.BlockSize, 82)
    Assert(n.CapacityBlocks() == 256 && n.PauseShrinkCount() == 0)

    // At boundary per_mille == 50 with 6 surviving blocks (192 KiB < 256 KiB), 16 * 6 = 96 > NurseryDefaultBlocks (64),
    // so a 3 ms severe spike (256 >> 2 = 64) clamps to the 16x working-set floor (96), not 64 or 8!
    n.AdaptForPause(3_000_000, u64(6) * cage.BlockSize, 50)
    Assert(n.CapacityBlocks() == 96 && n.PauseShrinkCount() == 1)

    // With tiny survival (2 blocks -> 16 * 2 = 32 < NurseryDefaultBlocks = 64), shrink clamps to NurseryDefaultBlocks (64).
    n.AdaptForPause(3_000_000, u64(2) * cage.BlockSize, 20)
    Assert(n.CapacityBlocks() == tuning.NurseryDefaultBlocks && n.PauseShrinkCount() == 2)

    // Fixed --nursery capacity remains untouched by AdaptForPause.
    n.FixCapacity(16)
    n.AdaptForPause(4_000_000, 0, 0)
    Assert(n.CapacityBlocks() == 16)
}

test "W2D B2: OldCycle.PublicShapeEpoch returns uncacheable sentinel during PubPhaseSweeping" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 256)
    defer pub_gc.Release()
    var cyc := try OldCycle.New(&a, &pool, 1, 1, 256)
    defer cyc.Release()

    // Unattached cycle reports 0.
    Assert(cyc.PublicShapeEpoch() == 0)

    cyc.AttachPublicGC(&pub_gc, 1)
    var s := sync.EngineSync.New()
    Assert(cyc.PublicShapeEpoch() == 0)

    // Cycle 1 marking phase -> (1 << 3) | PubPhaseMarking.
    c1 := pub_gc.proto.StartCycle(mut s)
    Assert(c1 == 1)
    Assert(cyc.PublicShapeEpoch() == ((c1 << 3) | PubPhaseMarking))

    // Entering PubPhaseSweeping -> uncacheable sentinel so shape caches clear and refuse reuse!
    pub_gc.proto.EnterSweep(mut s)
    Assert(cyc.PublicShapeEpoch() == PublicShapeEpochUncacheable && PublicShapeEpochUncacheable == u32(0xFFFF_FFFF))

    // Finishing cycle 1 returns to PubPhaseIdle -> (1 << 3) | PubPhaseIdle (different from 0 and 0xFFFF_FFFF).
    pub_gc.proto.FinishCycle(mut s)
    Assert(cyc.PublicShapeEpoch() == ((c1 << 3) | PubPhaseIdle))
}
