// Why: BlockTable descriptors, state transitions, chunk bitmaps, SatbPool/RememberedSet overflow fallbacks, in-place field atomics, and ClusterBlockMeta sharing must be sound.
// What: unit tests covering BlockDesc layout offsets, valid/invalid state transitions, SATB/remembered fallbacks, CopyRelaxedWordsInCell overlap, LoadState/LoadStateFlags races, and ClusterBlockMeta.
// How: verifies struct sizes/offsets, exercises bitmap and fallback paths, and runs concurrent reader/mutator tasks against shared and private blocks.

import cage
import cx
import oct_platform.vm
import std.atomic
import std.mem
import word

test "VH B12 BlockDesc SizeOf 64 bytes and IM3 field widths and offsets" {
    Assert(SizeOf[BlockDesc]() == 64)
    Assert(BlockDescSize == 64)
    Assert(mem.OffsetOf[BlockDesc]("state") == 0)
    Assert(OffBlockState == 0)
    Assert(mem.OffsetOf[BlockDesc]("flags") == 1)
    Assert(OffBlockFlags == 1)
    Assert(mem.OffsetOf[BlockDesc]("sweep_epoch") == 2)
    Assert(OffBlockSweepEpoch == 2)
    Assert(mem.OffsetOf[BlockDesc]("owner") == 4)
    Assert(OffBlockOwner == 4)
    Assert(mem.OffsetOf[BlockDesc]("live_bytes") == 8)
    Assert(OffBlockLiveBytes == 8)
    Assert(mem.OffsetOf[BlockDesc]("free_lines") == 12)
    Assert(OffBlockFreeLines == 12)
    Assert(mem.OffsetOf[BlockDesc]("pinned_count") == 14)
    Assert(OffBlockPinnedCount == 14)
    // Large-object run lengths, one u32 per page, then the reserved tail.
    Assert(mem.OffsetOf[BlockDesc]("large_runs") == 16 && OffBlockLargeRuns == 16)
    Assert(mem.OffsetOf[BlockDesc]("reserved") == 48)

    // Field widths match IM3 table: u8 state, u8 flags, u8 sweep_epoch, u32 owner, u32 live_bytes, u16 free_lines, u16 pinned_count.
    Assert(SizeOf[u8]() == 1)
    Assert(SizeOf[u16]() == 2)
    Assert(SizeOf[u32]() == 4)
    Assert(FreeBlockDesc.state == BlockStateFree)
    Assert(FreeBlockDesc.owner == 0)
    Assert(FreeBlockDesc.free_lines == 128)
    Assert(FreeBlockDesc.pinned_count == 0)
}

test "ChunkSideMeta keeps bitmaps_base first, the one word LocalBlockSideBase reads" {
    Assert(mem.OffsetOf[ChunkSideMeta]("bitmaps_base") == 0)
}

test "IM2 block state transitions and BlockTable TrustedTable masking and bitmaps" (sys: &System) {
    // Valid IM2 transitions.
    Assert(IsValidBlockTransition(BlockStateFree, BlockStateNursery))
    Assert(IsValidBlockTransition(BlockStateFree, BlockStateOldPrivate))
    Assert(IsValidBlockTransition(BlockStateFree, BlockStatePublic))
    Assert(IsValidBlockTransition(BlockStateFree, BlockStateImage))
    Assert(IsValidBlockTransition(BlockStateNursery, BlockStateOldPrivate))
    Assert(IsValidBlockTransition(BlockStateNursery, BlockStateMixed))
    Assert(IsValidBlockTransition(BlockStateNursery, BlockStateFree))
    Assert(IsValidBlockTransition(BlockStateOldPrivate, BlockStateMixed))
    Assert(IsValidBlockTransition(BlockStateOldPrivate, BlockStateFree))
    Assert(IsValidBlockTransition(BlockStateMixed, BlockStatePublic))
    Assert(IsValidBlockTransition(BlockStateMixed, BlockStateFree))
    Assert(IsValidBlockTransition(BlockStatePublic, BlockStateFree))

    // Invalid IM2 transitions.
    Assert(!IsValidBlockTransition(BlockStateFree, BlockStateFree))
    Assert(!IsValidBlockTransition(BlockStateFree, BlockStateMixed))
    Assert(!IsValidBlockTransition(BlockStateNursery, BlockStatePublic))
    Assert(!IsValidBlockTransition(BlockStateNursery, BlockStateImage))
    Assert(!IsValidBlockTransition(BlockStateOldPrivate, BlockStateNursery))
    Assert(!IsValidBlockTransition(BlockStateOldPrivate, BlockStatePublic))
    Assert(!IsValidBlockTransition(BlockStateMixed, BlockStateNursery))
    Assert(!IsValidBlockTransition(BlockStateMixed, BlockStateOldPrivate))
    Assert(!IsValidBlockTransition(BlockStatePublic, BlockStateNursery))
    Assert(!IsValidBlockTransition(BlockStatePublic, BlockStateOldPrivate))
    Assert(!IsValidBlockTransition(BlockStatePublic, BlockStateMixed))
    Assert(!IsValidBlockTransition(BlockStateImage, BlockStateFree))
    Assert(!IsValidBlockTransition(BlockStateImage, BlockStatePublic))
    Assert(!IsValidBlockTransition(99, BlockStateFree))

    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)

    var bt := BlockTable.New(1024, 128) else {
        Assert(false)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }

    // Chunk 1 starts at block 128 (4 MiB offset).
    bt.EnsureChunkMeta(&pool, 1) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(bt.CommittedLen() >= 256)

    // Transition block 128 Free -> OldPrivate with owner 7, rejecting missing owner or bad transition.
    Assert(!bt.TryTransitionState(128, BlockStateOldPrivate, 0, 0))
    Assert(bt.TryTransitionState(128, BlockStateOldPrivate, 7, BlockFlagPinnedOnly))
    d128 := bt.GetDesc(128)
    Assert(d128.state == BlockStateOldPrivate && d128.owner == 7 && d128.flags == BlockFlagPinnedOnly)

    // Out-of-range block index masks safely via TrustedTable.Get without faulting (SX8).
    masked_d := bt.GetDesc(128 +% bt.CommittedLen())
    Assert(masked_d.state == BlockStateOldPrivate && masked_d.owner == 7)

    // Mark, start, and line-mark bitmaps for block 128 (first cage index = 128 * 4096 = 524_288).
    cell_idx: u32 = 524_288 +% 32 // line 1, granule 0
    Assert(!bt.HasStartBit(cell_idx))
    Assert(bt.SetStartBit(cell_idx))
    Assert(bt.HasStartBit(cell_idx))

    // Non-nursery block requires start bit for HV4 CheckCellAccess.
    Assert(bt.CheckCellAccess(cell_idx, 0, 4, 32) == cage.Hv4Status.Ok)
    Assert(bt.CheckCellAccess(cell_idx +% 1, 0, 4, 32) == cage.Hv4Status.BadIndex)

    m1 := bt.MarkGranuleAtomic(cell_idx)
    Assert(m1.ok && m1.newly_marked)
    m2 := bt.MarkGranuleAtomic(cell_idx)
    Assert(m2.ok && !m2.newly_marked)
    Assert(bt.HasMarkBit(cell_idx))

    // Cell <= 256 bytes marks only its first line (IM5); cell > 256 marks all overlapped lines.
    Assert(bt.MarkCellLines(cell_idx, 256, 9))
    Assert(bt.GetLineMark(128, 1) == 9)
    Assert(bt.GetLineMark(128, 2) == 0)
    Assert(bt.MarkCellLines(cell_idx, 512, 11))
    Assert(bt.GetLineMark(128, 1) == 11)
    Assert(bt.GetLineMark(128, 2) == 11)
    Assert(bt.GetLineMark(128, 3) == 0)

    Assert(bt.ClearLineStartBits(128, 1))
    Assert(!bt.HasStartBit(cell_idx))
    Assert(bt.ClearMarkBitmap(128))
    Assert(!bt.HasMarkBit(cell_idx))

    // The start bitmap a word at a time: granule 64w + i is bit i of word w; uncommitted side metadata reads 0.
    Assert(bt.SetStartBit(524_288 +% 65) && bt.SetStartBit(524_288 +% 127) && bt.SetStartBit(524_288 +% 4095))
    Assert(bt.StartBitsWord(128, 0) == 0 && bt.StartBitsWord(128, 1) == ((u64(1) << 1) | (u64(1) << 63)))
    Assert(bt.StartBitsWord(128, 63) == (u64(1) << 63) && bt.StartBitsWord(128, 64) == 0 && bt.StartBitsWord(0, 0) == 0)
    Assert(bt.ClearAllStartBits(128) && bt.StartBitsWord(128, 1) == 0)

    // AL6's run records: one per page start, refused off a page start, cleared when the block goes free (Q-F).
    page3: u32 = 524_288 +% (3 *% GranulesPerPage)
    Assert(bt.StoreLargeRun(524_288, 3) && bt.StoreLargeRun(page3, 1_048_576) && !bt.StoreLargeRun(page3 +% 8, 1))
    d_runs := bt.GetDesc(128)
    Assert(d_runs.LargeRunPages(524_288) == 3 && d_runs.LargeRunPages(page3) == 1_048_576)
    Assert(d_runs.LargeRunPages(page3 +% 8) == 0 && d_runs.LargeRunPages(524_288 +% GranulesPerPage) == 0)
    Assert(bt.TryTransitionState(128, BlockStateFree, 0, 0) && bt.GetDesc(128).LargeRunPages(page3) == 0)

    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "SatbPool flush and BR3 rescan fallback, RememberedSet dirty fallback, and CopyRelaxedWords overlap" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut res_tbl)

    var ts := TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152) else {
        Assert(false)
        return
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var bt := BlockTable.New(1024, 128) else {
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

    // Commit chunk 1 block 128 (old-private) and block 129 (nursery).
    c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 2) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(bt.TryTransitionState(128, BlockStateOldPrivate, 1, 0))
    Assert(bt.TryTransitionState(129, BlockStateNursery, 1, 0))

    old_idx: u32 = 524_288
    nur_idx: u32 = 524_288 +% 4096
    Assert(bt.SetStartBit(old_idx))

    var agent_cx := cx.NewCx()
    // 2 SATB buffers: filling buffer 0 swaps to buffer 1; filling buffer 1 triggers BR3 rescan fallback!
    var satb := SatbPool.New(&a, &pool, 2, mut agent_cx) else {
        Assert(false)
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(satb.FreeBufferCount() == 1)

    // Fill buffer 0 with 1024 entries (1023 nursery + 1 old_idx).
    var i: u32 = 0
    for i < DefaultSatbBufferEntries -% 1 {
        r := satb.AppendInline(mut agent_cx, nur_idx)
        Assert(r.stored && !r.needs_flush)
        i = i +% 1
    }
    last0 := satb.AppendInline(mut agent_cx, old_idx)
    Assert(last0.stored && last0.needs_flush)
    Assert(satb.Flush(mut bt, mut agent_cx, false) == DefaultSatbBufferEntries)
    Assert(satb.FilledBufferCount() == 1 && satb.FreeBufferCount() == 0)

    // Fill buffer 1 and flush with no free buffers remaining -> BR3 rescan fallback marks old_idx and sets BlockFlagRescan.
    i = 0
    for i < DefaultSatbBufferEntries -% 1 {
        _ = satb.AppendInline(mut agent_cx, nur_idx)
        i = i +% 1
    }
    _ = satb.AppendInline(mut agent_cx, old_idx)
    Assert(satb.Flush(mut bt, mut agent_cx, false) == DefaultSatbBufferEntries)
    Assert(satb.RescanFallbackCount() == 1)
    Assert(bt.HasMarkBit(old_idx))
    Assert(!bt.HasMarkBit(nur_idx))
    Assert((bt.GetDesc(128).flags & BlockFlagRescan) != 0)

    var drained := List[u32].New(&a)
    _ = satb.DrainInto(mut agent_cx, mut drained).Must()
    Assert(drained.Items().Len() == Cast[int](DefaultSatbBufferEntries))

    // RememberedSet capacity 1 -> 2nd record falls back to BlockFlagDirty (BR3).
    var rset := RememberedSet.New(&pool, 1) else {
        Assert(false)
        satb.Release()
        bt.Release(&pool)
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(rset.Record(mut bt, old_idx))
    Assert(!rset.Record(mut bt, old_idx +% 8))
    Assert(rset.OverflowCount() == 1)
    Assert((bt.GetDesc(128).flags & BlockFlagDirty) != 0)

    // EvacuationSet capacity 1 -> 2nd record clears BlockFlagEvacCandidate (BR3).
    Assert(bt.FetchOrFlags(128, BlockFlagEvacCandidate))
    {
        var eset := EvacuationSet.New(&pool, 1) else {
            Assert(false)
            rset.Release()
            satb.Release()
            bt.Release(&pool)
            pool.Close()
            _ = ts.Teardown(mut res_tbl)
            return
        }
        defer eset.Release()
        Assert(eset.Record(mut bt, old_idx, 16, old_idx))
        Assert(!eset.Record(mut bt, old_idx, 24, old_idx))
        Assert(eset.OverflowCount() == 1)
        Assert((bt.GetDesc(128).flags & BlockFlagEvacCandidate) == 0)

        // CopyRelaxedWordsInCell overlap directions (forward, backward, non-overlapping) over 128-byte cell.
        cell_sz: u64 = 128
        Assert(bt.CellInitWord0(&c, old_idx, cell_sz, 10, 0, cage.GcBarrier, 0))
        for slot in 0..8 {
            off := 16 +% (Cast[u64](slot) *% 8)
            Assert(bt.CellStoreValue(&c, old_idx, cell_sz, off, word.BoxInt32(Cast[i32](slot + 1))))
        }
        // Backward overlap: copy slots 0..3 -> slots 2..5 (dst > src).
        Assert(CopyRelaxedWordsInCell(&c, &bt, old_idx, cell_sz, 32, 16, 4))
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 32)) == 1)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 40)) == 2)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 48)) == 3)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 56)) == 4)

        // Forward overlap: copy slots 2..5 -> slots 1..4 (dst < src).
        Assert(CopyRelaxedWordsInCell(&c, &bt, old_idx, cell_sz, 24, 32, 4))
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 24)) == 1)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 32)) == 2)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 40)) == 3)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 48)) == 4)

        // Non-overlapping: write fresh values to slots 0..1 and copy -> slots 6..7.
        Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 16, word.BoxInt32(101)))
        Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 24, word.BoxInt32(102)))
        Assert(CopyRelaxedWordsInCell(&c, &bt, old_idx, cell_sz, 64, 16, 2))
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 64)) == 101)
        Assert(word.UnboxInt32(bt.CellLoadValue(&c, old_idx, cell_sz, 72)) == 102)

        // Offset 8, a no-word-1 layout's first internal word, takes one 8-byte init, store and load; word 0 never does
        // CopyRelaxedWordsInCell overlap checks.
        Assert(bt.CellInitValue(&c, old_idx, cell_sz, 8, word.True) && bt.CellLoadValue(&c, old_idx, cell_sz, 8) == word.True)
        Assert(bt.CellStoreValue(&c, old_idx, cell_sz, 8, word.BoxInt32(7)) && bt.CellLoadValue(&c, old_idx, cell_sz, 8) == word.BoxInt32(7))
        Assert(!bt.CellInitValue(&c, old_idx, cell_sz, 0, word.True) && !bt.CellStoreValue(&c, old_idx, cell_sz, 0, word.True))
        // CellReader: HV4 check once, then loads bounded by the size it reads.
        r := bt.ReadCell(&c, old_idx, cell_sz).Must()
        Assert(r.Value(8) == word.BoxInt32(7) && r.U32(cage.OffShapeId) == 10 && r.U8(cage.OffGc) == cage.GcBarrier)
        Assert(r.Value(0) == word.Undefined && r.Value(cell_sz -% 4) == word.Undefined && r.Value(cell_sz) == word.Undefined)
        Assert(r.U32(cell_sz -% 2) == 0 && r.U32(6) == 0 && r.U8(cell_sz) == 0)
        Assert(r.Resize(cell_sz +% 8).IsSome() && r.Resize(12).IsNone() && r.Resize(cage.UsableCageSize).IsNone())
        // No start bit, or no cell at all, gives no reader.
        Assert(bt.ReadCell(&c, old_idx +% 1, 8).IsNone() && bt.ReadCell(&c, 0, 8).IsNone())

        // Out-of-bounds copy rejected cleanly.
        Assert(!CopyRelaxedWordsInCell(&c, &bt, old_idx, cell_sz, 112, 16, 4))
    }
    rset.Release()
    satb.Release()
    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "V8: LoadState and LoadStateFlags read a descriptor's bytes in place, and a block past the committed ones is free" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    Assert(bt.TryTransitionState(5, BlockStateOldPrivate, 7, BlockFlagDirty))
    Assert(bt.FetchOrFlags(5, BlockFlagEvacCandidate))
    s := bt.LoadStateFlags(5)
    Assert(s.state == BlockStateOldPrivate && s.flags == (BlockFlagDirty | BlockFlagEvacCandidate))
    Assert(s.state == bt.GetDesc(5).state && s.flags == bt.GetDesc(5).flags && bt.LoadState(5) == BlockStateOldPrivate)
    // Block 128 + 5 masks onto block 5 in GetDesc; the exact readers name no committed block there.
    Assert(bt.GetDesc(133).state == BlockStateOldPrivate)
    far := bt.LoadStateFlags(133)
    Assert(far.state == BlockStateFree && far.flags == 0 && bt.LoadState(133) == BlockStateFree)
}

ReaderTask(
    c: &cage.Cage,
    pool: &TrustedPool,
    cm: &ClusterBlockMeta,
    pub_idx: u32,
    mixed_idx: u32,
    priv_blk: u32,
    ready: &atomic.Atomic[u32],
    done: &atomic.Atomic[u32],
    res: &atomic.Atomic[u32],
) {
    _ = pool
    var bt_r := BlockTable.NewDefaultWithCluster(cm) else {
        res.Store(10, atomic.Release)
        done.Store(1, atomic.Release)
        return
    }
    defer bt_r.Release(pool)

    // Wait until writer finishes initializing and publishing Public and Mixed cells.
    // acquire; pairs with Release store on ready after SetStartBit + CellInitWord0 + CellInitValue.
    for ready.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }

    var ok := true
    if bt_r.LoadState(pub_idx >> 12) != BlockStatePublic || !bt_r.HasStartBit(pub_idx) {
        ok = false
    }
    if bt_r.LoadState(mixed_idx >> 12) != BlockStateMixed || !bt_r.HasStartBit(mixed_idx) || !bt_r.HasMarkBit(mixed_idx) {
        ok = false
    }
    // Private OldPrivate/Nursery blocks on sibling agent must stay invisible.
    if bt_r.LoadState(priv_blk) != BlockStateFree || bt_r.HasStartBit((priv_blk << 12) +% 4) {
        ok = false
    }
    if bt_r.CellLoadShapeId(c, pub_idx, 24) != 77 || bt_r.CellLoadShapeId(c, mixed_idx, 24) != 88 {
        ok = false
    }
    if word.UnboxInt32(bt_r.CellLoadValue(c, pub_idx, 24, 8)) != 42 {
        ok = false
    }
    res.Store(if ok { 1 } else { 2 }, atomic.Release)
    done.Store(1, atomic.Release)
}

ConcurrentMetaMutatorTask(
    pool: &TrustedPool,
    cm: &ClusterBlockMeta,
    blk: u32,
    iters: int,
    done: &atomic.Atomic[u32],
) {
    var bt := BlockTable.NewDefaultWithCluster(cm) else {
        done.Store(1, atomic.Release)
        return
    }
    defer bt.Release(pool)
    var i := 0
    for i < iters {
        _ = bt.AddLiveBytes(blk, 16)
        _ = bt.IncPinned(blk)
        _ = bt.FetchOrFlags(blk, BlockFlagRescan)
        _ = bt.GetDesc(blk)
        i = i + 1
    }
    done.Store(1, atomic.Release)
}

test "ClusterBlockMeta shares Public/Mixed/Image blocks lock-free while isolating private blocks" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := try cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut res_tbl)
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()

    var cm := try ClusterBlockMeta.NewDefault(&pool)
    defer cm.Release()

    var bt_w := try BlockTable.NewDefaultWithCluster(&cm)
    defer bt_w.Release(&pool)

    pub_chunk: u32 = c.FirstHeapChunk()
    pub_blk: u32 = (pub_chunk << 7) +% 2
    priv_blk: u32 = (pub_chunk << 7) +% 3
    mixed_blk: u32 = ((pub_chunk +% 2) << 7) +% 5

    try c.CommitChunk(&res_tbl, pub_chunk)
    try c.CommitChunk(&res_tbl, pub_chunk +% 2)
    try bt_w.EnsureChunkMeta(&pool, pub_chunk)
    try bt_w.EnsureChunkMeta(&pool, pub_chunk +% 2)

    // Private block remains invisible in ClusterBlockMeta.
    Assert(bt_w.TryTransitionState(priv_blk, BlockStateOldPrivate, 1, 0))
    Assert(bt_w.SetStartBit((priv_blk << 12) +% 4))
    Assert(cm.LoadState(priv_blk) == BlockStateFree)

    // OldPrivate -> Mixed copies existing local start bits and mark bits into ClusterBlockMeta.
    mixed_idx := (mixed_blk << 12) +% 8
    Assert(bt_w.TryTransitionState(mixed_blk, BlockStateOldPrivate, 1, 0))
    Assert(bt_w.SetStartBit(mixed_idx))
    Assert(bt_w.CellInitWord0(&c, mixed_idx, 24, 88, 0, cage.GcBarrier, 0))
    Assert(bt_w.MarkGranuleAtomic(mixed_idx).ok)
    Assert(bt_w.TryTransitionState(mixed_blk, BlockStateMixed, 1, 0))

    // Spawn sibling reader task with its own BlockTable attached to cm.
    pub_idx := (pub_blk << 12) +% 12
    var ready := atomic.Atomic[u32].New(0)
    var done := atomic.Atomic[u32].New(0)
    var res := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        sc.go ReaderTask(&c, &pool, &cm, pub_idx, mixed_idx, priv_blk, &ready, &done, &res)
        Assert(bt_w.TryTransitionState(pub_blk, BlockStatePublic, 0, 0))
        Assert(bt_w.CheckCellAccess(pub_idx, 0, 8, 24) == cage.Hv4Status.BadIndex)
        Assert(bt_w.SetStartBit(pub_idx))
        Assert(bt_w.CellInitWord0(&c, pub_idx, 24, 77, 0, cage.GcPublic, 0))
        Assert(bt_w.CellInitValue(&c, pub_idx, 24, 8, word.BoxInt32(42)))
        // release; publishes fully initialized cell before ReaderTask inspects it.
        ready.Store(1, atomic.Release)
        for done.Load(atomic.Acquire) == 0 {
            atomic.Pause()
        }
    }
    Assert(res.Load(atomic.Acquire) == 1)

    // Concurrent SetFreeLines / AddLiveBytes / IncPinned / GetDesc on shared Public block must lose zero updates.
    Assert(bt_w.FetchOrFlags(pub_blk, BlockFlagDirty))
    var mut_done := atomic.Atomic[u32].New(0)
    iters := 200
    scope sc2 := sys.io.Scope() {
        sc2.go ConcurrentMetaMutatorTask(&pool, &cm, pub_blk, iters, &mut_done)
        var i := 0
        for i < iters {
            Assert(bt_w.SetFreeLines(pub_blk, Cast[u16]((i % 100) + 1)))
            Assert(bt_w.SetSweepEpoch(pub_blk, Cast[u8]((i % 200) + 1)))
            _ = bt_w.GetDesc(pub_blk)
            i = i + 1
        }
        for mut_done.Load(atomic.Acquire) == 0 {
            atomic.Pause()
        }
    }
    d_after := bt_w.GetDesc(pub_blk)
    Assert(d_after.live_bytes == Cast[u32](iters * 16))
    Assert(d_after.pinned_count == Cast[u16](iters))
    Assert((d_after.flags & (BlockFlagDirty | BlockFlagRescan)) == (BlockFlagDirty | BlockFlagRescan))

    // Cross-agent Public -> Free must be immediately visible on bt_w and must block Public -> Nursery clobber.
    var bt_sib := try BlockTable.NewDefaultWithCluster(&cm)
    defer bt_sib.Release(&pool)
    Assert(!bt_sib.TryTransitionState(pub_blk, BlockStateNursery, 2, 0))
    Assert(bt_sib.TryTransitionState(pub_blk, BlockStateFree, 0, 0))
    Assert(bt_w.LoadState(pub_blk) == BlockStateFree)
    Assert(bt_w.LoadStateFlags(pub_blk).state == BlockStateFree)
    Assert(bt_w.GetDesc(pub_blk).state == BlockStateFree)

    // Reallocating pub_blk on bt_w as OldPrivate clears stale local start/mark bits.
    Assert(bt_w.TryTransitionState(pub_blk, BlockStateOldPrivate, 1, 0))
    Assert(!bt_w.HasStartBit(pub_idx))
    Assert(!bt_w.HasMarkBit(pub_idx))
}
