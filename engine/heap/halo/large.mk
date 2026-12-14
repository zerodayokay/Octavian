import barrier
import cage
import cx
import oct_platform.vm
import trusted

/// Bounded committed free-run cache budget for `LargeAllocator` (10 MiB): retains recently freed private
/// large page runs committed in-place (cleanly covering one `8 MiB` `LargeTriggerMinBytes` wave plus overshoot
/// and previous-cycle survivor) to eliminate repeated `Decommit`/`Commit` syscalls and OS zero-fill faults.
export const LargeCommittedCacheMaxBytes: u64 = 10 * 1024 * 1024

/// Free page-run entry inside a 4 MiB large-object chunk (AL6).
export struct LargeFreeRun {
    /// 4 MiB chunk index inside the object cage.
    export chunk_idx: u32
    /// Starting 4 KiB page inside the chunk `[0..1024)`.
    export start_page: u32
    /// Number of contiguous 4 KiB pages in this free run.
    export page_count: u32
    /// True iff the underlying object-cage pages are still committed (false once >= 64 KiB decommitted).
    export committed: bool
    /// True iff this large chunk holds cluster-owned public allocations (BlockStatePublic, H1/IM2).
    export is_public: bool
}

struct LargeAllocRec {
    cage_idx: u32
    chunk_idx: u32
    start_page: u32
    page_count: u32
    num_chunks: u32
    size_bytes: u64
    is_public: bool
}

LargePageBin(pages: u32): int {
    var b: int = 0
    var cap: u32 = 1
    for cap < pages && b < LargeBinCount - 1 {
        cap = cap << 1
        b = b +% 1
    }
    return b
}

/// Large-object page-run allocator managing 4 MiB large chunks, multi-chunk (> 4 MiB) spans,
/// power-of-two binned free page-runs, neighbor coalescing, and >= 64 KiB decommit on free (02-heap.md AL6).
export linear view struct LargeAllocator {
    owner_id: u32
    sweep_epoch: u8
    bin0: List[LargeFreeRun]
    bin1: List[LargeFreeRun]
    bin2: List[LargeFreeRun]
    bin3: List[LargeFreeRun]
    bin4: List[LargeFreeRun]
    bin5: List[LargeFreeRun]
    bin6: List[LargeFreeRun]
    bin7: List[LargeFreeRun]
    bin8: List[LargeFreeRun]
    bin9: List[LargeFreeRun]
    bin10: List[LargeFreeRun]
    active: List[LargeAllocRec]
    l_chunks_acquired: u32
    l_decommitted_pages: u64
    /// : exact byte total of `committed == true` free runs currently cached across `bin0..bin10`.
    l_committed_free_bytes: u64
    /// OS13: cumulative logical cell bytes placed for this allocator's private owner.
    l_private_allocated: u64
    /// Live private large-object bytes currently tracked in `active`.
    l_live_bytes: u64
    /// Live private large-object page-rounded committed bytes tracked in `active`.
    l_live_page_bytes: u64
    /// H9 / BR2 (d): when true, public large cells carry `GcBarrier` so private stores trigger integrity checks.
    backstop: bool
    /// WK7 hold: true while `OldCycle` is in `PhaseWk7Wait` so new private large allocs stay alive until sweep.
    marking_hold: bool
    /// Per-allocator committed free-run cache cap (defaults to `LargeCommittedCacheMaxBytes`).
    cache_max_bytes: u64
}

/// Updates the per-allocator committed free-run cache budget (`bytes`).
export LargeAllocator.SetCommittedCacheMax(mut self, max_bytes: u64) {
    self.cache_max_bytes = max_bytes
}

/// Updates the sweep epoch used for allocation-black marks.
export LargeAllocator.SetSweepEpoch(mut self, epoch: u8) {
    self.sweep_epoch = epoch
}

/// Enables or disables H9 backstop `GcBarrier` stamping on public large cells.
export LargeAllocator.SetBackstop(mut self, enabled: bool) {
    self.backstop = enabled
}

/// Enables or disables allocation-black hold for private large allocations during `PhaseWk7Wait`.
export LargeAllocator.SetMarkingHold(mut self, hold: bool) {
    self.marking_hold = hold
}

/// Creates a LargeAllocator for `owner_id`.
export LargeAllocator.New(a: &Arena, owner_id: u32, sweep_epoch: u8): LargeAllocator from a {
    return LargeAllocator(
        owner_id: owner_id,
        sweep_epoch: sweep_epoch,
        bin0: List[LargeFreeRun].New(a),
        bin1: List[LargeFreeRun].New(a),
        bin2: List[LargeFreeRun].New(a),
        bin3: List[LargeFreeRun].New(a),
        bin4: List[LargeFreeRun].New(a),
        bin5: List[LargeFreeRun].New(a),
        bin6: List[LargeFreeRun].New(a),
        bin7: List[LargeFreeRun].New(a),
        bin8: List[LargeFreeRun].New(a),
        bin9: List[LargeFreeRun].New(a),
        bin10: List[LargeFreeRun].New(a),
        active: List[LargeAllocRec].New(a),
        l_chunks_acquired: 0,
        l_decommitted_pages: 0,
        l_committed_free_bytes: 0,
        l_private_allocated: 0,
        l_live_bytes: 0,
        l_live_page_bytes: 0,
        backstop: false,
        marking_hold: false,
        cache_max_bytes: LargeCommittedCacheMaxBytes,
    )
}

LargeAllocator.BinRef(&self, b: int): &List[LargeFreeRun] {
    if b == 0 { return &self.bin0 }
    if b == 1 { return &self.bin1 }
    if b == 2 { return &self.bin2 }
    if b == 3 { return &self.bin3 }
    if b == 4 { return &self.bin4 }
    if b == 5 { return &self.bin5 }
    if b == 6 { return &self.bin6 }
    if b == 7 { return &self.bin7 }
    if b == 8 { return &self.bin8 }
    if b == 9 { return &self.bin9 }
    return &self.bin10
}

LargeAllocator.BinMut(mut self, b: int): mut List[LargeFreeRun] {
    if b == 0 { return mut self.bin0 }
    if b == 1 { return mut self.bin1 }
    if b == 2 { return mut self.bin2 }
    if b == 3 { return mut self.bin3 }
    if b == 4 { return mut self.bin4 }
    if b == 5 { return mut self.bin5 }
    if b == 6 { return mut self.bin6 }
    if b == 7 { return mut self.bin7 }
    if b == 8 { return mut self.bin8 }
    if b == 9 { return mut self.bin9 }
    return mut self.bin10
}

/// Returns total 4 MiB large chunks opened for large allocations.
export LargeAllocator.ChunksAcquired(&self): u32 {
    return self.l_chunks_acquired
}

/// Returns total 4 KiB pages decommitted on free (>= 64 KiB free-run threshold, AL6).
export LargeAllocator.DecommittedPages(&self): u64 {
    return self.l_decommitted_pages
}

/// Returns total bytes currently held committed in the free-run cache .
export LargeAllocator.CommittedFreeBytes(&self): u64 {
    return self.l_committed_free_bytes
}

/// Returns number of currently live large allocations tracked by this allocator.
export LargeAllocator.LiveCount(&self): int {
    return self.active.Items().Len()
}

/// Returns cumulative private large-object bytes allocated by this allocator (OS13).
export LargeAllocator.PrivateAllocatedBytes(&self): u64 {
    return self.l_private_allocated
}

/// Returns currently live private large-object bytes tracked by this allocator.
export LargeAllocator.LiveBytes(&self): u64 {
    return self.l_live_bytes
}

/// Returns currently live private large-object page-rounded committed bytes.
export LargeAllocator.LivePageBytes(&self): u64 {
    return self.l_live_page_bytes
}

/// Returns total number of free page runs across all 11 power-of-two bins.
export LargeAllocator.FreeRunCount(&self): int {
    var total: int = 0
    for b in 0..LargeBinCount {
        total = total +% self.BinRef(b).Items().Len()
    }
    return total
}

LargeAllocator.InsertFreeRun(mut self, run: LargeFreeRun): bool {
    if run.page_count == 0 {
        return true
    }
    b := LargePageBin(run.page_count)
    self.BinMut(b).Push(run) else {
        return false
    }
    if run.committed {
        self.l_committed_free_bytes = self.l_committed_free_bytes +% (u64(run.page_count) *% LargePageBytes)
    }
    return true
}

LargeAllocator.RemoveFreeRun(mut self, b: int, idx: int): LargeFreeRun {
    removed := self.BinMut(b).Remove(idx)
    if removed.committed {
        bytes := u64(removed.page_count) *% LargePageBytes
        if self.l_committed_free_bytes >= bytes {
            self.l_committed_free_bytes = self.l_committed_free_bytes -% bytes
        } else {
            self.l_committed_free_bytes = 0
        }
    }
    return removed
}

LargeAllocator.TakeBestFitRun(mut self, req_pages: u32, is_public: bool): ?LargeFreeRun {
    start_bin := LargePageBin(req_pages)
    var best_c_bin: int = -1
    var best_c_idx: int = -1
    var best_c_pages: u32 = 0xFFFF_FFFF
    var best_u_bin: int = -1
    var best_u_idx: int = -1
    var best_u_pages: u32 = 0xFFFF_FFFF

    for b in start_bin..LargeBinCount {
        items := self.BinRef(b).Items()
        for idx in 0..items.Len() {
            r := items[idx]
            if r.is_public != is_public || r.page_count < req_pages {
                continue
            }
            if r.committed {
                if r.page_count < best_c_pages {
                    best_c_bin = b
                    best_c_idx = idx
                    best_c_pages = r.page_count
                    if best_c_pages == req_pages {
                        break
                    }
                }
            } else if best_c_idx < 0 && r.page_count < best_u_pages {
                best_u_bin = b
                best_u_idx = idx
                best_u_pages = r.page_count
            }
        }
        if best_c_idx >= 0 {
            break
        }
    }
    if best_c_bin >= 0 && best_c_idx >= 0 {
        return some(self.RemoveFreeRun(best_c_bin, best_c_idx))
    }
    if best_u_bin >= 0 && best_u_idx >= 0 {
        return some(self.RemoveFreeRun(best_u_bin, best_u_idx))
    }
    return none
}

LargeAllocator.TransitionSpanBlocks(
    &self,
    bt: mut trusted.BlockTable,
    chunk_idx: u32,
    start_page: u32,
    page_count: u32,
    target_state: u8,
    target_owner: u32,
    target_flags: u8,
) {
    // 1 block = 32 KiB = 8 pages (each 4 KiB).
    first_blk_in_chunk := start_page >> 3
    last_blk_in_chunk := (start_page +% page_count -% 1) >> 3
    base_blk := chunk_idx *% cage.BlocksPerChunk
    var b := first_blk_in_chunk
    for b <= last_blk_in_chunk {
        block_idx := base_blk +% b
        cur := bt.GetDesc(block_idx)
        if cur.state == trusted.BlockStateFree {
            _ = bt.TryTransitionState(block_idx, target_state, target_owner, target_flags)
        } else if cur.state == target_state {
            _ = bt.FetchOrFlags(block_idx, target_flags)
        }
        b = b +% 1
    }
}

/// Where a large cell's pages lie: `pages` 4 KiB pages from `start_page` of chunk `chunk_idx`, or `num_chunks` whole
/// chunks from it, and whether those pages still need committing (AL6).
struct LargeSpan {
    chunk_idx: u32
    start_page: u32
    pages: u32
    num_chunks: u32
    need_commit: bool
}

/// The span's first granule, the cell's cage index.
LargeSpan.CageIdx(&self): u32 {
    return Trunc[u32](((u64(self.chunk_idx) *% cage.ChunkSize) +% (u64(self.start_page) *% LargePageBytes)) >> 3)
}

/// Allocates a large object (above `MediumMaxBytes`, multiple of 8) backed by a page run inside a 4 MiB large chunk
/// or a contiguous multi-chunk span (`> 4 MiB`), committing pages and initializing its header and descriptors (AL6).
export LargeAllocator.AllocLarge(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: &cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    is_public: bool,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    if ClassifySize(size_bytes) != SizeClass.Large {
        fail InvalidSize
    }
    req_pages_u64 := (size_bytes +% (LargePageBytes -% 1)) >> 12
    if req_pages_u64 == 0 || req_pages_u64 > 0x0010_0000 {
        fail InvalidSize
    }
    if !is_public {
        chunks.SetLargeBytes(self.l_live_page_bytes)
        if !chunks.CheckPrivateBudget(req_pages_u64 *% LargePageBytes) {
            fail OutOfMemory
        }
    }
    span := try self.TakeSpan(c, tbl, pool, mut *bt, mut *chunks, Trunc[u32](req_pages_u64), is_public, hook)
    if span.need_commit {
        c.CommitObjectRange(tbl, u64(span.CageIdx()) << 3, u64(span.pages) *% LargePageBytes) else {
            self.Rollback(c, tbl, mut *bt, &span, false, is_public, hook)
            fail OutOfMemory
        }
    }
    target_state := if is_public { trusted.BlockStatePublic } else { trusted.BlockStateOldPrivate }
    target_owner := if is_public { u32(0) } else { self.owner_id }
    self.ClaimSpanBlocks(mut *bt, &span, target_state, target_owner, hook)
    cage_idx := span.CageIdx()
    owner_bit: u8 = if is_public {
        cage.GcPublic | (if self.backstop || (agent_cx.stress & barrier.StressBarrierSlow) != 0 { cage.GcBarrier } else { 0 })
    } else {
        cage.GcBarrier
    }
    gc_bits := cage.GcLarge | cage.GcPinned | owner_bit
    placed := PlaceLargeCell(c, mut *bt, cage_idx, span.pages, size_bytes, shape_id, aux8, gc_bits)
    rec := LargeAllocRec(
        cage_idx: cage_idx,
        chunk_idx: span.chunk_idx,
        start_page: span.start_page,
        page_count: span.pages,
        num_chunks: span.num_chunks,
        size_bytes: size_bytes,
        is_public: is_public,
    )
    if !placed || !self.TryRecord(rec) {
        self.Rollback(c, tbl, mut *bt, &span, true, is_public, hook)
        fail OutOfMemory
    }
    // OS7: a cell allocated while marking is allocated black for its own space's mark phase.
    mark_mask := if is_public { barrier.BarrierStatePublicMark } else { barrier.BarrierStatePrivateMark }
    if (agent_cx.barrier_state & mark_mask) != 0 || (!is_public && self.marking_hold) {
        _ = bt.MarkGranuleAtomic(cage_idx)
        _ = bt.MarkCellLines(cage_idx, size_bytes, self.sweep_epoch)
    }
    if target_owner != 0 {
        self.l_private_allocated = self.l_private_allocated +% size_bytes
    }
    if !is_public {
        self.l_live_bytes = self.l_live_bytes +% size_bytes
        self.l_live_page_bytes = self.l_live_page_bytes +% (u64(span.pages) *% LargePageBytes)
        chunks.SetLargeBytes(self.l_live_page_bytes)
    }
    return cage_idx
}

/// Finds the pages for `req_pages`: the best free run of a chunk of the same kind (coalescing cached committed
/// private runs before opening a fresh chunk if needed), else a fresh chunk whose rest becomes a free run, else,
/// above one chunk, whole fresh chunks (AL6).
LargeAllocator.TakeSpan(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    req_pages: u32,
    is_public: bool,
    hook: ?Hv4FailHook,
): AllocError!LargeSpan {
    if req_pages > PagesPerChunk {
        num_chunks := (req_pages +% PagesPerChunk -% 1) >> 10
        chunk_idx := chunks.AcquireWholeChunks(pool, mut *bt, num_chunks) else {
            fail OutOfMemory
        }
        self.l_chunks_acquired = self.l_chunks_acquired +% num_chunks
        return LargeSpan(chunk_idx: chunk_idx, start_page: 0, pages: req_pages, num_chunks: num_chunks, need_commit: true)
    }
    if picked := self.TakeBestFitRun(req_pages, is_public) {
        if !self.InsertFreeRun(TailRun(&picked, req_pages)) {
            _ = self.InsertFreeRun(picked)
            fail OutOfMemory
        }
        return LargeSpan(chunk_idx: picked.chunk_idx, start_page: picked.start_page, pages: req_pages, num_chunks: 1, need_commit: !picked.committed)
    }
    if !is_public && self.l_committed_free_bytes > 0 {
        // Evict cached committed private free runs so adjacent committed/uncommitted spans coalesce before opening a new 4 MiB chunk.
        _ = self.ReleaseUnused(c, tbl, mut *bt, hook)
        if picked := self.TakeBestFitRun(req_pages, is_public) {
            if !self.InsertFreeRun(TailRun(&picked, req_pages)) {
                _ = self.InsertFreeRun(picked)
                fail OutOfMemory
            }
            return LargeSpan(chunk_idx: picked.chunk_idx, start_page: picked.start_page, pages: req_pages, num_chunks: 1, need_commit: !picked.committed)
        }
    }
    chunk_idx := chunks.AcquireWholeChunks(pool, mut *bt, 1) else {
        fail OutOfMemory
    }
    // The chunk is this allocator's from here on, whether or not the allocation goes on.
    self.l_chunks_acquired = self.l_chunks_acquired +% 1
    whole := LargeFreeRun(chunk_idx: chunk_idx, start_page: 0, page_count: PagesPerChunk, committed: false, is_public: is_public)
    if !self.InsertFreeRun(TailRun(&whole, req_pages)) {
        _ = self.InsertFreeRun(whole)
        fail OutOfMemory
    }
    return LargeSpan(chunk_idx: chunk_idx, start_page: 0, pages: req_pages, num_chunks: 1, need_commit: true)
}

/// The rest of free run `r` after its first `pages` pages (empty when none is left; `InsertFreeRun` skips it).
TailRun(r: &LargeFreeRun, pages: u32): LargeFreeRun {
    return LargeFreeRun(
        chunk_idx: r.chunk_idx,
        start_page: r.start_page +% pages,
        page_count: r.page_count -% pages,
        committed: r.committed,
        is_public: r.is_public,
    )
}

/// Gives every block the span covers the large cell's state, owner and the `large` flag (IM2, IM3, AL6).
LargeAllocator.ClaimSpanBlocks(
    &self,
    bt: mut trusted.BlockTable,
    span: &LargeSpan,
    state: u8,
    owner: u32,
    hook: ?Hv4FailHook,
) {
    if span.num_chunks == 1 {
        self.TransitionSpanBlocks(mut *bt, span.chunk_idx, span.start_page, span.pages, state, owner, trusted.BlockFlagLarge)
        return
    }
    first := span.chunk_idx *% cage.BlocksPerChunk
    end := first +% (span.num_chunks *% cage.BlocksPerChunk)
    var b := first
    for b < end {
        _ = AssertHv4BlockTransition(mut *bt, b, state, owner, trusted.BlockFlagLarge, hook)
        b = b +% 1
    }
}

/// Places the large cell at `cage_idx`: its committed run in the descriptor and words 0 and 1 (O2), THEN its IM4
/// start bit (`Release`), which bounds every concurrent heap-walk read of it (AL6, review Q-F).
PlaceLargeCell(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    cage_idx: u32,
    pages: u32,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc_bits: u8,
): bool {
    return bt.StoreLargeRun(cage_idx, pages) && bt.PlaceCellWords(c, cage_idx, size_bytes, shape_id, aux8, gc_bits, 0, true, 0, 0) && bt.SetStartBit(cage_idx)
}

/// Decommits and frees any remaining private (`!is_public`) large allocations and private large free runs owned by
/// this agent on teardown (`L6-06`). Public large allocations stay live in `ClusterBlockMeta`.
export LargeAllocator.ReleasePrivate(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    hook: ?Hv4FailHook,
) {
    var i: int = 0
    for i < self.active.Items().Len() {
        rec := self.active.Items()[i]
        if !rec.is_public {
            removed := self.active.Remove(i)
            _ = self.FreeRecord(c, tbl, mut *bt, removed, hook)
        } else {
            i += 1
        }
    }
    own := self.owner_id
    for b in 0..LargeBinCount {
        var j: int = 0
        for j < self.BinRef(b).Items().Len() {
            r := self.BinRef(b).Items()[j]
            if !r.is_public {
                removed := self.RemoveFreeRun(b, j)
                if removed.committed {
                    byte_off := (u64(removed.chunk_idx) *% cage.ChunkSize) +% (u64(removed.start_page) *% LargePageBytes)
                    byte_len := u64(removed.page_count) *% LargePageBytes
                    c.DecommitObjectRange(tbl, byte_off, byte_len) else {}
                    self.l_decommitted_pages = self.l_decommitted_pages +% u64(removed.page_count)
                }
                first_blk := removed.start_page >> 3
                last_blk := (removed.start_page +% removed.page_count -% 1) >> 3
                base_blk := removed.chunk_idx *% cage.BlocksPerChunk
                var bi := first_blk
                for bi <= last_blk {
                    block_idx := base_blk +% bi
                    d := bt.GetDesc(block_idx)
                    if d.state == trusted.BlockStateOldPrivate && d.owner == own {
                        _ = AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, hook)
                    }
                    bi = bi +% 1
                }
            } else {
                j += 1
            }
        }
    }
}

/// Decommits all cached committed private free runs, coalescing them with adjacent uncommitted runs and
/// transitioning wholly free 32 KiB blocks back to `BlockStateFree` . Returns total 4 KiB pages decommitted.
export LargeAllocator.ReleaseUnused(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    hook: ?Hv4FailHook,
): u64 {
    var decommitted: u64 = 0
    for {
        var found_bin: int = -1
        var found_idx: int = -1
        for b in 0..LargeBinCount {
            items := self.BinRef(b).Items()
            for j in 0..items.Len() {
                r := items[j]
                if r.committed && !r.is_public {
                    found_bin = b
                    found_idx = j
                    break
                }
            }
            if found_bin >= 0 {
                break
            }
        }
        if found_bin < 0 {
            break
        }
        removed := self.RemoveFreeRun(found_bin, found_idx)
        off := (u64(removed.chunk_idx) *% cage.ChunkSize) +% (u64(removed.start_page) *% LargePageBytes)
        byte_len := u64(removed.page_count) *% LargePageBytes
        c.DecommitObjectRange(tbl, off, byte_len) else {
            _ = self.InsertFreeRun(removed)
            break
        }
        self.l_decommitted_pages = self.l_decommitted_pages +% u64(removed.page_count)
        decommitted = decommitted +% u64(removed.page_count)
        _ = self.CoalesceAndReturnRun(c, tbl, mut *bt, removed.chunk_idx, removed.start_page, removed.page_count, false, false, hook)
    }
    return decommitted
}

/// Records a live allocation for `FreeLarge`; false when the record cannot be kept.
LargeAllocator.TryRecord(mut self, rec: LargeAllocRec): bool {
    self.active.Push(rec) else {
        return false
    }
    return true
}

/// The one rollback of a failed `AllocLarge`: once its pages are committed, the cell's start bit and run record are
/// cleared; a span inside one chunk returns to the free runs, committed or not. A multi-chunk span stays with this
/// allocator, as its chunks have no way back to the `ChunkPool` at L1.
LargeAllocator.Rollback(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    span: &LargeSpan,
    committed: bool,
    is_public: bool,
    hook: ?Hv4FailHook,
) {
    if committed {
        ClearLargeStart(mut *bt, span.CageIdx())
    }
    if span.num_chunks == 1 {
        _ = self.CoalesceAndReturnRun(c, tbl, mut *bt, span.chunk_idx, span.start_page, span.pages, committed, is_public, hook)
    }
}

/// Clears a large cell's start bit and its descriptor's run record, on free or when its allocation fails (AL6).
ClearLargeStart(bt: mut trusted.BlockTable, cage_idx: u32) {
    _ = bt.ClearStartBit(cage_idx)
    _ = bt.StoreLargeRun(cage_idx, 0)
}

LargeAllocator.CoalesceAndReturnRun(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    chunk_idx: u32,
    start_page: u32,
    page_count: u32,
    committed: bool,
    is_public: bool,
    hook: ?Hv4FailHook,
): bool {
    var cur_start := start_page
    var cur_count := page_count
    var cur_committed := committed

    if !is_public && cur_committed {
        // : check the committed cache budget BEFORE coalescing with adjacent committed runs so an over-budget
        // return decommits ONLY the incoming run and never evicts already-cached warm neighbors.
        in_bytes := u64(cur_count) *% LargePageBytes
        if cur_count >= LargeDecommitPages && (self.l_committed_free_bytes +% in_bytes) > self.cache_max_bytes {
            off := (u64(chunk_idx) *% cage.ChunkSize) +% (u64(cur_start) *% LargePageBytes)
            c.DecommitObjectRange(tbl, off, in_bytes) else {
                return false
            }
            self.l_decommitted_pages = self.l_decommitted_pages +% u64(cur_count)
            cur_committed = false
        } else {
            // Coalesce private committed runs ONLY with adjacent committed runs so an uncommitted chunk tail
            // never triggers domino decommit of warm cached runs.
            var changed := true
            for changed {
                changed = false
                for b in 0..LargeBinCount {
                    var idx: int = 0
                    for idx < self.BinRef(b).Items().Len() {
                        r := self.BinRef(b).Items()[idx]
                        left := (r.start_page +% r.page_count) == cur_start
                        if r.chunk_idx == chunk_idx && !r.is_public && r.committed && (left || (cur_start +% cur_count) == r.start_page) {
                            removed := self.RemoveFreeRun(b, idx)
                            if left {
                                cur_start = removed.start_page
                            }
                            cur_count = cur_count +% removed.page_count
                            changed = true
                            break
                        }
                        idx = idx +% 1
                    }
                    if changed {
                        break
                    }
                }
            }
            // B1: re-check cache budget after coalescing so sub-64KiB (< LargeDecommitPages) runs that
            // coalesce past 64 KiB still enforce LargeCommittedCacheMaxBytes and AL6 decommit.
            coalesced_bytes := u64(cur_count) *% LargePageBytes
            if cur_count >= LargeDecommitPages && (self.l_committed_free_bytes +% coalesced_bytes) > self.cache_max_bytes {
                off := (u64(chunk_idx) *% cage.ChunkSize) +% (u64(cur_start) *% LargePageBytes)
                c.DecommitObjectRange(tbl, off, coalesced_bytes) else {
                    _ = self.InsertFreeRun(
                        LargeFreeRun(
                            chunk_idx: chunk_idx,
                            start_page: cur_start,
                            page_count: cur_count,
                            committed: true,
                            is_public: false,
                        ),
                    )
                    return false
                }
                self.l_decommitted_pages = self.l_decommitted_pages +% u64(cur_count)
                cur_committed = false
            }
        }
    }

    if is_public || !cur_committed {
        // Coalesce with adjacent compatible runs inside the same 4 MiB chunk: public runs coalesce across
        // commitment via MergeCommitted; uncommitted private runs coalesce only with uncommitted neighbors
        // so warm committed runs stay cached.
        var changed := true
        for changed {
            changed = false
            for b in 0..LargeBinCount {
                var idx: int = 0
                for idx < self.BinRef(b).Items().Len() {
                    r := self.BinRef(b).Items()[idx]
                    left := (r.start_page +% r.page_count) == cur_start
                    compat := is_public || !r.committed
                    if r.chunk_idx == chunk_idx && r.is_public == is_public && compat && (left || (cur_start +% cur_count) == r.start_page) {
                        removed := self.RemoveFreeRun(b, idx)
                        cur_committed = self.MergeCommitted(c, tbl, chunk_idx, &removed, cur_start, cur_count, cur_committed)
                        if left {
                            cur_start = removed.start_page
                        }
                        cur_count = cur_count +% removed.page_count
                        changed = true
                        break
                    }
                    idx = idx +% 1
                }
                if changed {
                    break
                }
            }
        }

        // AL6: decommit public free page runs >= 64 KiB (16 pages).
        if cur_committed && cur_count >= LargeDecommitPages {
            off := (u64(chunk_idx) *% cage.ChunkSize) +% (u64(cur_start) *% LargePageBytes)
            c.DecommitObjectRange(tbl, off, u64(cur_count) *% LargePageBytes) else {
                return false
            }
            self.l_decommitted_pages = self.l_decommitted_pages +% u64(cur_count)
            cur_committed = false
        }
    }

    // Transition any 32 KiB (8-page) blocks wholly covered by a decommitted free run back to BlockStateFree.
    if !cur_committed {
        first_whole_blk := (cur_start +% 7) >> 3
        end_whole_blk := (cur_start +% cur_count) >> 3
        base_blk := chunk_idx *% cage.BlocksPerChunk
        var bi := first_whole_blk
        for bi < end_whole_blk {
            block_idx := base_blk +% bi
            if bt.GetDesc(block_idx).state != trusted.BlockStateFree {
                _ = AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, hook)
            }
            bi = bi +% 1
        }
    }

    return self.InsertFreeRun(
        LargeFreeRun(chunk_idx: chunk_idx, start_page: cur_start, page_count: cur_count, committed: cur_committed, is_public: is_public),
    )
}

/// Merging a free run with a neighbour whose pages differ in commitment decommits the committed side, so the merged
/// run is committed only when both were; returns whether it is (AL6).
LargeAllocator.MergeCommitted(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    chunk_idx: u32,
    other: &LargeFreeRun,
    cur_start: u32,
    cur_count: u32,
    cur_committed: bool,
): bool {
    if other.committed == cur_committed {
        return cur_committed
    }
    // One side is committed and the other not: decommit the committed one.
    start := if other.committed { other.start_page } else { cur_start }
    count := if other.committed { other.page_count } else { cur_count }
    off := (u64(chunk_idx) *% cage.ChunkSize) +% (u64(start) *% LargePageBytes)
    c.DecommitObjectRange(tbl, off, u64(count) *% LargePageBytes) else {}
    self.l_decommitted_pages = self.l_decommitted_pages +% u64(count)
    return false
}

/// Frees a large allocation previously returned by `AllocLarge`, coalescing adjacent free page runs
/// and decommitting coalesced spans >= 64 KiB (AL6).
export LargeAllocator.FreeLarge(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    cage_idx: u32,
    hook: ?Hv4FailHook,
): bool {
    var found: int = -1
    items := self.active.Items()
    for i in 0..items.Len() {
        if items[i].cage_idx == cage_idx {
            found = i
            break
        }
    }
    if found < 0 {
        return false
    }
    rec := self.active.Remove(found)
    return self.FreeRecord(c, tbl, mut *bt, rec, hook)
}

/// Frees the pages of the allocation `rec`, already taken off the live list: its start bit and run record cleared,
/// the run coalesced or a multi-chunk span decommitted (AL6; the sweeper's OS8 path calls it directly).
LargeAllocator.FreeRecord(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    rec: LargeAllocRec,
    hook: ?Hv4FailHook,
): bool {
    if !rec.is_public {
        if self.l_live_bytes >= rec.size_bytes {
            self.l_live_bytes = self.l_live_bytes -% rec.size_bytes
        } else {
            self.l_live_bytes = 0
        }
        page_bytes := u64(rec.page_count) *% LargePageBytes
        if self.l_live_page_bytes >= page_bytes {
            self.l_live_page_bytes = self.l_live_page_bytes -% page_bytes
        } else {
            self.l_live_page_bytes = 0
        }
    }
    cage_idx := rec.cage_idx
    ClearLargeStart(mut *bt, cage_idx)

    if rec.num_chunks > 1 {
        byte_off := u64(rec.chunk_idx) *% cage.ChunkSize
        byte_len := u64(rec.page_count) *% LargePageBytes
        c.DecommitObjectRange(tbl, byte_off, byte_len) else {
            return false
        }
        self.l_decommitted_pages = self.l_decommitted_pages +% u64(rec.page_count)
        var ci: u32 = 0
        for ci < rec.num_chunks {
            for bi in 0..Cast[int](cage.BlocksPerChunk) {
                block_idx := ((rec.chunk_idx +% ci) *% cage.BlocksPerChunk) +% Cast[u32](bi)
                _ = AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, hook)
            }
            ci = ci +% 1
        }
        return true
    }

    return self.CoalesceAndReturnRun(c, tbl, mut *bt, rec.chunk_idx, rec.start_page, rec.page_count, true, rec.is_public, hook)
}

/// Releases arena-backed metadata owned by this LargeAllocator.
export LargeAllocator.Close(self) {
    LargeAllocator(
        owner_id,
        sweep_epoch,
        bin0,
        bin1,
        bin2,
        bin3,
        bin4,
        bin5,
        bin6,
        bin7,
        bin8,
        bin9,
        bin10,
        active,
        l_chunks_acquired,
        l_decommitted_pages,
        l_committed_free_bytes,
        l_private_allocated,
        l_live_bytes,
        l_live_page_bytes,
        backstop,
        marking_hold,
        cache_max_bytes,
    ) := self
    _ = owner_id
    _ = sweep_epoch
    _ = l_chunks_acquired
    _ = l_decommitted_pages
    _ = l_committed_free_bytes
    _ = l_private_allocated
    _ = l_live_bytes
    _ = l_live_page_bytes
    _ = backstop
    _ = marking_hold
    _ = cache_max_bytes
    _ = bin0.Done()
    _ = bin1.Done()
    _ = bin2.Done()
    _ = bin3.Done()
    _ = bin4.Done()
    _ = bin5.Done()
    _ = bin6.Done()
    _ = bin7.Done()
    _ = bin8.Done()
    _ = bin9.Done()
    _ = bin10.Done()
    _ = active.Done()
}
