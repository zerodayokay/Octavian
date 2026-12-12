import barrier
import cage
import cx
import oct_platform.vm
import std.build
import trusted
import tuning
import word

NoopHv4Hook(idx: u32, st: Hv4HaloStatus) {
    _ = idx
    _ = st
}

test "L1-11 IM1 IM2 AL2 AL4 size classes every line offset filler cells and overflow" (sys: &System) {
    Assert(ClassifySize(0) == SizeClass.Invalid)
    Assert(ClassifySize(4) == SizeClass.Invalid)
    Assert(ClassifySize(12) == SizeClass.Invalid)
    Assert(ClassifySize(8) == SizeClass.Small)
    Assert(ClassifySize(256) == SizeClass.Small)
    Assert(ClassifySize(264) == SizeClass.Medium)
    Assert(ClassifySize(8192) == SizeClass.Medium)
    Assert(ClassifySize(8200) == SizeClass.Medium)
    Assert(ClassifySize(MediumMaxBytes) == SizeClass.Medium)
    Assert(ClassifySize(MediumMaxBytes + cage.CellHeaderBytes) == SizeClass.Large)
    Assert(cage.BlockSize / MediumMaxBytes == u64(MinMediumCellsPerBlock))
    Assert(MediumMaxBytes % LineBytes == 0)

    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    var bt := trusted.BlockTable.New(4096, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var agent_cx := cx.NewCx()

    // Allocate every small size class (8..256 in 8B steps = 32 classes) across all 32 granule offsets [0..31] in a line,
    // advancing through multiple lines (0..127) and crossing block boundaries cleanly.
    var cls_step: u64 = 8
    var shape: u32 = 100
    for cls_step <= SmallMaxBytes {
        var line_off: u32 = 0
        for line_off < GranulesPerLine {
            idx := old.AllocAtLineOffset(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, line_off, cls_step, shape, 0x05, none) else {
                Assert(false)
                bt.Release(&pool)
                pool.Close()
                _ = ts.Teardown(mut tbl)
                return
            }
            Assert((idx & (GranulesPerLine -% 1)) == line_off)
            Assert(AssertHv4CellStart(&bt, idx, none) == Hv4HaloStatus.Ok)
            Assert(bt.CellLoadShapeId(&c, idx, cls_step) == shape)
            shape = shape +% 1
            line_off = line_off +% 1
        }
        cls_step = cls_step +% 8
    }

    // Verify all 128 line offsets in a fresh block can also be explicitly touched (lines 0..127).
    var fresh_old := OldAllocator.New(&a, 1, 7)
    defer fresh_old.Close()
    for ln in 0..128 {
        // One 256-byte cell consumes one exact Immix line, placing the next cell on line ln+1 at granule 0.
        lidx := fresh_old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, LineBytes, 2000 +% Cast[u32](ln), 0x01, none) else {
            Assert(false)
            bt.Release(&pool)
            pool.Close()
            _ = ts.Teardown(mut tbl)
            return
        }
        Assert(((lidx & (GranulesPerBlock -% 1)) >> 5) == Cast[u32](ln))
        Assert(bt.CellLoadShapeId(&c, lidx, LineBytes) == 2000 +% Cast[u32](ln))
    }

    // Verify medium allocation: when active hole is nearly full, medium routes to BlockFlagOverflow (AL4).
    // Active block in fresh_old just filled 128 lines * 256B = 32 KiB, so let's seed a partially full active block.
    _ = old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 128, 3001, 0, none).Must()
    // Now force a medium 4096-byte allocation into a fresh 1-line hole block: reserve another OldAllocator with 1 free line.
    var rec_old := OldAllocator.New(&a, 1, 9)
    defer rec_old.Close()
    rblk := chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    // Mark all lines except line 2 and lines 5..6 as live in epoch 9.
    for ln in 0..128 {
        if ln != 2 && ln != 5 && ln != 6 {
            _ = bt.SetLineMark(rblk, Cast[u32](ln), 9)
        }
    }
    // Seed a stale start bit on line 2 to verify AdvanceToNextFreeHole clears recycled start bits.
    _ = bt.SetStartBit((rblk *% GranulesPerBlock) +% (2 *% GranulesPerLine))
    Assert(rec_old.AddRecycledBlock(&bt, rblk))

    // Small 128-byte cell lands on recycled line 2 (granule 64) and clears stale start bit on line 2 offset 0? No, offset 0 IS the new cell,
    // so test offset +1 granule stale bit instead!
    _ = bt.SetStartBit((rblk *% GranulesPerBlock) +% (2 *% GranulesPerLine) +% 1)
    s_rec := rec_old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 128, 4001, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(s_rec == (rblk *% GranulesPerBlock) +% (2 *% GranulesPerLine))
    Assert(!bt.HasStartBit(s_rec +% 1))

    // Medium 512-byte cell does not fit remaining 128 bytes of line 2 hole -> routes to BlockFlagOverflow (AL4)!
    med_ov := rec_old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 512, 4002, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    ov_blk := rec_old.OverflowBlockIndex() else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(cage.Cage.BlockIndex(med_ov) == ov_blk)
    Assert((bt.GetDesc(ov_blk).flags & trusted.BlockFlagOverflow) != 0)
    // Fill remaining 128 bytes of line 2, then next small allocation in rec_old picks up recycled lines 5..6 (granule 160).
    s_rec_tail := rec_old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 128, 4005, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(s_rec_tail == (rblk *% GranulesPerBlock) +% (2 *% GranulesPerLine) +% 16)
    s_rec2 := rec_old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 64, 4003, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(s_rec2 == (rblk *% GranulesPerBlock) +% (5 *% GranulesPerLine))

    // OS7 allocation black: while marking is active, Pretenured / AllocOld sets mark bit and line mark in sweep_epoch!
    agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    black_idx := rec_old.AllocPretenured(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 8192, 4004, 0, none) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(bt.HasMarkBit(black_idx))
    Assert(bt.GetLineMark(cage.Cage.BlockIndex(black_idx), (black_idx & (GranulesPerBlock -% 1)) >> 5) == 9)
    agent_cx.barrier_state = barrier.BarrierStateIdle

    // WriteFillerCell 8B and variable-size filler cell verification (AL2).
    f8_idx := (rblk *% GranulesPerBlock) +% (6 *% GranulesPerLine)
    Assert(WriteFillerCell(&c, mut bt, f8_idx, 8, false))
    Assert(bt.HasStartBit(f8_idx))
    Assert(c.ReadObjectByte((u64(f8_idx) *% 8) +% cage.OffAux8) == InternalLayoutFiller8)
    fvar_idx := f8_idx +% 1
    Assert(WriteFillerCell(&c, mut bt, fvar_idx, 64, false))
    Assert(c.ReadObjectByte((u64(fvar_idx) *% 8) +% cage.OffAux8) == InternalLayoutFillerVar)
    Assert(bt.CellLoadRef32(&c, fvar_idx, 64, cage.OffElements) == 8)
    // IM4: nursery blocks keep no start bits when filler cells are written over tails.
    nblk := chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none).Must()
    nf_idx := nblk *% GranulesPerBlock
    Assert(WriteFillerCell(&c, mut bt, nf_idx, 32, false))
    Assert(!bt.HasStartBit(nf_idx))
    Assert(bt.CellLoadRef32(&c, nf_idx, 32, cage.OffElements) == 4)

    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut tbl)
}

test "L1-11 pinned-symbol blocks public cluster blocks and AL6 large page-run allocator" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    var bt := trusted.BlockTable.New(8192, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()

    // 1. PinnedSymbolAllocator (AL4, BlockFlagPinnedOnly, GcPinned).
    var pinned := PinnedSymbolAllocator.New(&a, 1, 3)
    defer pinned.Close()
    var old := OldAllocator.New(&a, 1, 3)
    defer old.Close()
    var bad_size := false
    _ = pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 25, 501, 0, none) else {
        bad_size = true
    }
    limit := chunks.max_chunks
    chunks.max_chunks = chunks.next_chunk
    var pinned_exhausted := false
    _ = pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 24, 501, 0, none) else {
        pinned_exhausted = true
    }
    chunks.max_chunks = limit
    Assert(bad_size && pinned_exhausted && old.pinned_credit.bytes == 0 && pinned.BlockCount() == 0)
    sym1 := pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 32, 501, 0x02, none).Must()
    sym2 := pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 64, 502, 0x02, none).Must()
    Assert(old.pinned_credit.bytes == 32 + 64 && old.AllocatedBytes() == 0)
    Assert(cage.Cage.BlockIndex(sym1) == cage.Cage.BlockIndex(sym2))
    Assert((bt.GetDescForIndex(sym1).flags & trusted.BlockFlagPinnedOnly) != 0)
    Assert(bt.GetDescForIndex(sym1).pinned_count == 2)
    Assert((bt.CellLoadGc(&c, sym1, 32) & (cage.GcPinned | cage.GcBarrier)) == (cage.GcPinned | cage.GcBarrier))
    var foreign := OldAllocator.New(&a, 2, 3)
    defer foreign.Close()
    before_gran := pinned.active.hole_cur_gran
    var wrong_owner := false
    _ = pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut foreign.pinned_credit, &agent_cx, 24, 501, 0, none) else {
        wrong_owner = true
    }
    Assert(wrong_owner && foreign.pinned_credit.bytes == 0 && pinned.active.hole_cur_gran == before_gran)
    Assert(bt.GetDescForIndex(sym1).pinned_count == 2)

    // 2. Cluster-owned PublicBlockAllocator (, BlockStatePublic, owner == 0, GcPublic).
    var pub := PublicBlockAllocator.New(&a, 3)
    defer pub.Close()
    agent_cx.barrier_state = barrier.BarrierStatePublicMark
    p1 := pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 64, 601, 0x04, true, none).Must()
    Assert(bt.GetDescForIndex(p1).state == trusted.BlockStatePublic)
    Assert(bt.GetDescForIndex(p1).owner == 0)
    Assert((bt.CellLoadGc(&c, p1, 64) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    Assert(bt.HasMarkBit(p1))
    Assert(old.pinned_credit.bytes == 32 + 64 && old.AllocatedBytes() == 0)
    agent_cx.barrier_state = barrier.BarrierStateIdle

    // 3. LargeAllocator (AL6): single-chunk best-fit page-run splitting, coalescing, >= 64 KiB decommit, and > 4 MiB multi-chunk!
    var large := LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    // The first aligned large size needs 3 pages but contributes only logical bytes to the private counter.
    near_threshold := MediumMaxBytes + 8
    for size in [MediumMaxBytes, MediumMaxBytes + 1] {
        var refused := false
        _ = large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, size, 701, 0, false, none) else {
            refused = true
        }
        Assert(refused && large.l_private_allocated == 0)
    }
    // 3 pages private and 64 KiB (16 pages) private -> 1 private chunk;
    // 16 KiB (4 pages) public -> separate public large chunk (never mixes BlockStateOldPrivate and BlockStatePublic in same block!).
    l1 := large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, near_threshold, 701, 0, false, none).Must()
    l2 := large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 65_536, 702, 0, false, none).Must()
    l3 := large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16_384, 703, 0, true, none).Must()
    Assert(large.ChunksAcquired() == 2)
    Assert(large.LiveCount() == 3)
    charged := near_threshold + 65_536
    Assert(large.l_private_allocated == charged)
    Assert((bt.GetDescForIndex(l1).flags & trusted.BlockFlagLarge) != 0)
    Assert((bt.CellLoadGc(&c, l1, near_threshold) & (cage.GcLarge | cage.GcPinned)) == (cage.GcLarge | cage.GcPinned))
    Assert((bt.CellLoadGc(&c, l3, 16_384) & (cage.GcLarge | cage.GcPublic)) == (cage.GcLarge | cage.GcPublic))
    Assert(bt.GetDescForIndex(l3).state == trusted.BlockStatePublic)

    // Freeing l2 (16 pages = 64 KiB) + l1 (3 pages = 12 KiB) keeps private runs warm in the bounded committed free-run
    // cache , while public l3 returns its chunk; ReleaseUnused decommits cached private runs back to BlockStateFree!
    Assert(large.FreeLarge(&c, &tbl, mut bt, l2, none))
    Assert(large.CommittedFreeBytes() == 16 *% LargePageBytes)
    chunk_l1 := cage.Cage.ChunkIndex(l1)
    Assert(large.FreeLarge(&c, &tbl, mut bt, l1, none))
    Assert(large.CommittedFreeBytes() == 19 *% LargePageBytes)
    Assert(large.FreeLarge(&c, &tbl, mut bt, l3, none))
    Assert(large.LiveCount() == 0)
    Assert(large.l_private_allocated == charged)
    // Whole freed 4 MiB chunks remain reusable in LargeAllocator (hitting the committed cache!) without opening new chunks!
    chunks_before := large.ChunksAcquired()
    l_reuse := large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, near_threshold, 705, 0, false, none).Must()
    Assert(large.ChunksAcquired() == chunks_before)
    Assert(cage.Cage.ChunkIndex(l_reuse) == chunk_l1)
    Assert(large.CommittedFreeBytes() == 16 *% LargePageBytes)
    Assert(large.FreeLarge(&c, &tbl, mut bt, l_reuse, none))
    Assert(large.ReleaseUnused(&c, &tbl, mut bt, none) == 19)
    Assert(large.CommittedFreeBytes() == 0 && large.DecommittedPages() >= 19)
    Assert(bt.GetDesc(chunk_l1 *% cage.BlocksPerChunk).state == trusted.BlockStateFree)

    // Multi-chunk (> 4 MiB) allocation: 5 MiB (1280 pages = 2 chunks) commits, writes header, and frees back cleanly!
    big_sz: u64 = 5_242_880
    big_idx := large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, big_sz, 704, 0, false, none).Must()
    Assert(bt.CellLoadShapeId(&c, big_idx, big_sz) == 704)
    big_chunk := cage.Cage.ChunkIndex(big_idx)
    Assert(bt.GetDesc(big_chunk *% cage.BlocksPerChunk).state == trusted.BlockStateOldPrivate)
    Assert(bt.GetDesc((big_chunk +% 1) *% cage.BlocksPerChunk).state == trusted.BlockStateOldPrivate)
    Assert(large.SweepUnmarked(&c, &tbl, mut bt) == 1)
    Assert(bt.GetDesc(big_chunk *% cage.BlocksPerChunk).state == trusted.BlockStateFree)
    Assert(bt.GetDesc((big_chunk +% 1) *% cage.BlocksPerChunk).state == trusted.BlockStateFree)
    cumulative := charged + near_threshold + big_sz
    Assert(large.l_private_allocated == cumulative)

    // A valid multi-chunk request at the pool's capacity fails without charging the private counter.
    chunks.max_chunks = chunks.next_chunk
    var exhausted := false
    _ = large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, big_sz, 704, 0, false, none) else {
        exhausted = true
    }
    Assert(exhausted && large.l_private_allocated == cumulative)

    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut tbl)
}

test "L1-11 HV4 seeded bad cell start and bad block state transitions fail cleanly via hook" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    var bt := trusted.BlockTable.New(1024, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    bt.EnsureChunkMeta(&pool, 1) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }

    // Seed bad cell starts: null region, uncommitted block, free block, and interior non-start granule in live block.
    Assert(CheckHv4CellStart(&bt, 0) == Hv4HaloStatus.BadCellStart)
    Assert(CheckHv4CellStart(&bt, 999 *% GranulesPerBlock) == Hv4HaloStatus.UncommittedBlock)
    live_blk: u32 = 128
    Assert(CheckHv4CellStart(&bt, live_blk *% GranulesPerBlock) == Hv4HaloStatus.BadCellStart)
    if build.Profile == build.ProfileKind.Release {
        Assert(AssertHv4CellStart(&bt, 0, some(NoopHv4Hook)) == Hv4HaloStatus.Ok)
    } else {
        Assert(AssertHv4CellStart(&bt, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadCellStart)
        Assert(AssertHv4CellStart(&bt, 999 *% GranulesPerBlock, some(NoopHv4Hook)) == Hv4HaloStatus.UncommittedBlock)
        Assert(AssertHv4CellStart(&bt, live_blk *% GranulesPerBlock, some(NoopHv4Hook)) == Hv4HaloStatus.BadCellStart)
    }

    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStateOldPrivate, 1, 0, some(NoopHv4Hook)) == Hv4HaloStatus.Ok)
    cell_start := live_blk *% GranulesPerBlock
    Assert(bt.SetStartBit(cell_start))
    Assert(CheckHv4CellStart(&bt, cell_start) == Hv4HaloStatus.Ok)
    Assert(CheckHv4CellStart(&bt, cell_start +% 1) == Hv4HaloStatus.BadCellStart)
    Assert(AssertHv4CellStart(&bt, cell_start, some(NoopHv4Hook)) == Hv4HaloStatus.Ok)
    if build.Profile != build.ProfileKind.Release {
        Assert(AssertHv4CellStart(&bt, cell_start +% 1, some(NoopHv4Hook)) == Hv4HaloStatus.BadCellStart)
    }

    // Seed bad IM2 block-state transitions and bad owner invariants:
    // OldPrivate -> Nursery (forbidden)
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStateNursery, 1, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadBlockStateTransition)
    // OldPrivate -> Public (forbidden directly; must go Mixed -> Public)
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStatePublic, 0, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadBlockStateTransition)
    // OldPrivate -> Mixed with mismatched owner fails BadOwner (H6)!
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStateMixed, 2, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadOwner)
    // OldPrivate -> Mixed -> Public with bad non-zero owner fails BadOwner!
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStateMixed, 1, 0, some(NoopHv4Hook)) == Hv4HaloStatus.Ok)
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStatePublic, 9, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadOwner)
    // Valid Mixed -> Public (owner = 0), then Public -> Nursery fails!
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStatePublic, 0, 0, some(NoopHv4Hook)) == Hv4HaloStatus.Ok)
    Assert(AssertHv4BlockTransition(mut bt, live_blk, trusted.BlockStateNursery, 1, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadBlockStateTransition)
    // Free -> Free (invalid), Free -> OldPrivate with owner = 0 fails BadOwner!
    free_blk: u32 = 129
    Assert(AssertHv4BlockTransition(mut bt, free_blk, trusted.BlockStateFree, 0, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadBlockStateTransition)
    Assert(AssertHv4BlockTransition(mut bt, free_blk, trusted.BlockStateOldPrivate, 0, 0, some(NoopHv4Hook)) == Hv4HaloStatus.BadOwner)
    Assert(AssertHv4BlockTransition(mut bt, 999, trusted.BlockStateNursery, 1, 0, some(NoopHv4Hook)) == Hv4HaloStatus.UncommittedBlock)

    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut tbl)
}

test "L1-11 AgentObjectState L-218 Cx.object_state offset 188 HS3 words T13 and PR1 caches" (sys: &System) {
    Assert(cx.OffObjectState == 188)

    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    var agent_cx := cx.NewCx()
    Assert(agent_cx.object_state == 0)

    var state := AgentObjectState.New(&alloc, ts_base, 0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, mut agent_cx) else {
        Assert(false)
        _ = alloc.Release()
        pool.Close()
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(agent_cx.object_state != 0)
    Assert(agent_cx.object_state == state.Offset())
    Assert(state.Addr() == ts_base +% Cast[u64](agent_cx.object_state))

    // Root shape table and transition overlay addresses.
    Assert(state.SetRootShapeTableAddr(ts_base +% 4096))
    Assert(state.SetTransitionOverlayAddr(ts_base +% 8192))
    Assert(state.RootShapeTableAddr() == ts_base +% 4096)
    Assert(state.TransitionOverlayAddr() == ts_base +% 8192)

    // HS3's two words hold (seed, counter) as given; the one generator over them is oct_object.cell's (review Q5).
    Assert(alloc.ReadU64(state.Addr(), OffStatePrngS0) == 0x1234_5678_9ABC_DEF0)
    Assert(alloc.ReadU64(state.Addr(), OffStatePrngS1) == 0x0FED_CBA9_8765_4321)
    // P8: the typed O(1) accessors read and write the same words the allocator's validated access does.
    Assert(state.HashSeed() == 0x1234_5678_9ABC_DEF0 && state.HashCounter() == 0x0FED_CBA9_8765_4321)
    state.SetHashCounter(77)
    state.SetHashSeed(78)
    Assert(alloc.ReadU64(state.Addr(), OffStatePrngS1) == 77 && alloc.ReadU64(state.Addr(), OffStatePrngS0) == 78)
    Assert(alloc.WriteU64(state.Addr(), OffStatePrngS1, 0x0FED_CBA9_8765_4321) && state.HashCounter() == 0x0FED_CBA9_8765_4321)

    // T13 64-entry string cursor cache round-trip + clear.
    for slot in 0..64 {
        Assert(state.SetCursorCache(Cast[u32](slot), Cast[u64](1000 + slot), Cast[u64](slot * 7)))
    }
    Assert(!state.SetCursorCache(64, 1, 2))
    for slot in 0..64 {
        got := state.GetCursorCache(Cast[u32](slot))
        Assert(got.ok && got.str_key == Cast[u64](1000 + slot) && got.packed_cursor == Cast[u64](slot * 7))
    }
    state.ClearCursorCache()
    Assert(state.GetCursorCache(0).str_key == 0)

    // PR1 256-entry number-key cache round-trip + clear.
    for slot in 0..256 {
        Assert(state.SetNumKeyCache(Cast[u32](slot), word.BoxInt32(Cast[i32](slot)), Cast[u64](50_000 + slot)))
    }
    Assert(!state.SetNumKeyCache(256, 1, 2))
    for slot in 0..256 {
        got := state.GetNumKeyCache(Cast[u32](slot))
        Assert(got.ok && got.num_bits == word.BoxInt32(Cast[i32](slot)) && got.str_word == Cast[u64](50_000 + slot))
    }
    state.ClearNumKeyCache()
    Assert(state.GetNumKeyCache(42).str_word == 0)

    state.Release(mut agent_cx)
    Assert(agent_cx.object_state == 0)
    Assert(alloc.LiveBlocks() == 0)
    _ = alloc.Release()
    pool.Close()
    _ = ts.Teardown(mut tbl)
}

test "O03 L2-23 NU1: Nursery.AdaptForPause bounds pauses under 1 ms, skips survival-dominated shrinks, grows gently when fast, and honors FixCapacity" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var n := Nursery.New(&a, 1)
    defer n.Forget()

    // Start at `tuning.NurseryStartBlocks` (64), grow via survival to 256 blocks.
    Assert(n.CapacityBlocks() == tuning.NurseryStartBlocks)
    n.Adapt(u64(n.CapacityBlocks()) * cage.BlockSize, n.CapacityBlocks())
    n.Adapt(u64(n.CapacityBlocks()) * cage.BlockSize, n.CapacityBlocks())
    Assert(n.CapacityBlocks() == 256)
    // Survival-dominated pause (per_mille > 200) must NOT shrink capacity.
    n.AdaptForPause(1_500_000, u64(64) * cage.BlockSize, 250)
    Assert(n.CapacityBlocks() == 256 && n.PauseShrinkCount() == 0)
    // A 1.5 ms low-survival pause (> 1 ms target, per_mille <= 200) halves capacity (256 -> 128).
    n.AdaptForPause(1_500_000, u64(4) * cage.BlockSize, 50)
    Assert(n.CapacityBlocks() == 128)
    Assert(n.LastPauseNs() == 1_500_000 && n.WindowMaxPauseNs() == 1_500_000)
    // A 3.0 ms low-survival spike (> 2 ms) quarters capacity (128 -> 32, clamped at `max(NurseryDefaultBlocks, 4 * survived_blocks)` = 64).
    n.AdaptForPause(3_000_000, u64(4) * cage.BlockSize, 50)
    Assert(n.CapacityBlocks() == tuning.NurseryDefaultBlocks && n.PauseShrinkCount() == 2)

    // Sustained fast pauses (<= 0.5 ms) recover capacity gently once window max drops under headroom.
    prev_cap := n.CapacityBlocks()
    for _ in 0..20 {
        n.AdaptForPause(200_000, u64(1) * cage.BlockSize, 20)
    }
    Assert(n.CapacityBlocks() > prev_cap && n.CapacityBlocks() <= tuning.NurseryMaxBlocks)
    Assert(n.WindowMaxPauseNs() == 200_000)

    // Fixed capacity (`--nursery=<blocks>`) must ignore pause adaptation.
    n.FixCapacity(12)
    Assert(n.CapacityBlocks() == 12)
    n.AdaptForPause(5_000_000, 0, 0)
    Assert(n.CapacityBlocks() == 12)
}
