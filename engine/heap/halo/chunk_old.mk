// Why: old-space cells, overflow cells, and pinned symbols need block-level Immix allocation, line-hole recycling, and filler cells so heap walks and card scans remain parseable.
// What: SizeClass, ClassifySize, WriteFillerCell, ChunkPool, BlockHoleCursor, AdvanceToNextFreeHole, OldAllocator, and PinnedSymbolAllocator.
// How: ChunkPool opens 4 MiB chunks into 32 KiB blocks on demand; OldAllocator bumps within holes found by line marks, spills medium cells to an overflow block, allocates black during marking, and PinnedSymbolAllocator places non-moving symbols in pinned-only blocks.

import barrier
import cage
import cx
import oct_platform.vm
import trusted

/// Object size classes for Immix small, medium, and large-object allocation.
export enum SizeClass {
    /// Below CellHeaderBytes (8) or not an 8-byte granule multiple.
    Invalid
    /// 8..256 bytes: Immix line-bumping fast small class.
    Small
    /// Up to a third of a block. Use the overflow block if the current hole is smaller.
    Medium
    /// Larger cells use page runs in separate 4 MiB chunks.
    Large
}

/// Minimum valid object-cage cell size in bytes (O1, AL2).
export const MinCellBytes: u64 = 8

/// Maximum small object size in bytes (<= 256 bytes, one Immix line, IM1, AL2).
export const SmallMaxBytes: u64 = 256

/// Immix line size in bytes (256 bytes, IM1).
export const LineBytes: u64 = 256

/// Number of 8-byte granules per Immix line (32, IM1).
export const GranulesPerLine: u32 = 32

/// Number of Immix lines per 32 KiB block (128, IM1).
export const LinesPerBlock: u32 = 128

// Keep space for three full-sized cells per overflow block. Rounding
// down to lines leaves the remaining lines available for small cells.
const MinMediumCellsPerBlock: u32 = 3

/// Largest heap cell placed by the nursery and Immix allocators (AL2, AL4).
export const MediumMaxBytes: u64 = u64(LinesPerBlock / MinMediumCellsPerBlock) * LineBytes

/// Number of 8-byte granules per 32 KiB block (4096, IM1).
export const GranulesPerBlock: u32 = 4096

/// OS/cage page size in bytes (4 KiB, AL6).
export const LargePageBytes: u64 = 4096

/// Number of 4 KiB pages per 4 MiB chunk (1024, AL6).
export const PagesPerChunk: u32 = 1024

/// Number of 8-byte granules per 4 KiB page (512).
export const GranulesPerPage: u32 = trusted.GranulesPerPage

/// Number of power-of-two large free-run bins inside a 4 MiB chunk (2^0..2^10 pages = 4 KiB..4 MiB, AL6).
export const LargeBinCount: int = 11

/// Decommit threshold for coalesced free large page runs (64 KiB = 16 pages, AL6).
export const LargeDecommitPages: u32 = 16

/// Internal `aux8` layout tag for an 8-byte single-word filler cell.
export const InternalLayoutFiller8: u8 = 1

/// Internal `aux8` layout tag for a >= 16-byte variable-sized filler cell carrying its granule count in word 1.
export const InternalLayoutFillerVar: u8 = 2

/// Classifies `size_bytes` into Invalid, Small, Medium, or Large.
export ClassifySize(size_bytes: u64): SizeClass {
    if size_bytes < MinCellBytes || (size_bytes & 7) != 0 {
        return SizeClass.Invalid
    }
    if size_bytes <= SmallMaxBytes {
        return SizeClass.Small
    }
    if size_bytes <= MediumMaxBytes {
        return SizeClass.Medium
    }
    return SizeClass.Large
}

/// Writes an Immix filler cell at `cage_idx` covering `size_bytes` bytes (multiples of 8, <= 32 KiB) so heap walks
/// and card scans stay parseable.
export WriteFillerCell(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    cage_idx: u32,
    size_bytes: u64,
    is_public: bool,
): bool {
    if size_bytes < MinCellBytes || (size_bytes & 7) != 0 || size_bytes > cage.BlockSize {
        return false
    }
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    desc := bt.GetDescForIndex(cage_idx)
    if desc.state == trusted.BlockStateFree {
        return false
    }
    layout_tag := if size_bytes == MinCellBytes { InternalLayoutFiller8 } else { InternalLayoutFillerVar }
    gc_bits: u8 = if is_public { cage.GcPublic } else { 0 }
    write_w1 := size_bytes > MinCellBytes
    granules := if write_w1 { Trunc[u32](size_bytes >> 3) } else { 0 }
    if !bt.PlaceCellWords(c, cage_idx, size_bytes, 0, layout_tag, gc_bits, 0, write_w1, granules, 0) {
        return false
    }
    if desc.state != trusted.BlockStateNursery {
        if !bt.SetStartBit(cage_idx) {
            return false
        }
    }
    return true
}

// A swept block can stay committed for fast reuse. Chunk alignment gaps and
// explicitly decommitted blocks have no pages to return on agent teardown.
struct FreeBlock {
    index: u32
    committed: bool
}

/// Maximum 32 KiB blocks retained committed in `ChunkPool.free_blocks` (8 MiB, while `TrimIdle` decommits when idle).
const ChunkPoolMaxCommittedFreeBlocks: int = 256

/// Manages 4 MiB chunks `[cage.FirstHeapChunk() .. cage.TotalChunks())` and dispenses 32 KiB Immix blocks and contiguous
/// whole chunks for large objects (02-heap.md IM1, IM2, AL4, AL6; hard private memory_limit).
export linear view struct ChunkPool {
    free_blocks: List[FreeBlock]
    committed_free_blocks: int
    next_chunk: u32
    max_chunks: u32
    next_block_in_chunk: u32
    c_chunks_opened: u32
    /// Hard post-bootstrap private Halo byte budget (`0` = unlimited).
    mem_limit_bytes: u64
    /// Private committed bytes (`nursery + old + large`) recorded when `SetMemoryLimit` armed the budget.
    baseline_bytes: u64
    /// Currently held private Immix block bytes (`BlockStateNursery` + `BlockStateOldPrivate`).
    active_block_bytes: u64
    /// Most recently synced live private large-object committed page bytes.
    active_large_bytes: u64
    /// Coupled external reservations (Data-Cage SAB / WebAssembly.Memory) sharing `mem_limit_bytes` (`[B-6]`).
    external_reserved_bytes: u64
    /// Reentrant GC reserve depth: copying/evacuating GC may acquire to-space blocks before freeing from-space.
    in_gc_reserve: u32
    /// True while a caller can synchronously run a full GC and retry once on budget exceed.
    sync_retry_armed: bool
    /// True once private usage crossed the soft threshold and needs a full collection at the next safepoint.
    gc_retry_requested: bool
    /// True once a full collection completed with private usage still at or above the soft threshold.
    gc_attempted_over_soft: bool
    /// True once hard `mem_limit_bytes` refused a private allocation (clean OOM termination).
    oom_triggered: bool
}

/// Creates a ChunkPool starting at `c.FirstHeapChunk()` (after the 4 MiB null region and cluster image region).
export ChunkPool.New(a: &Arena, c: &cage.Cage): ChunkPool from a {
    return ChunkPool.NewRange(a, c, c.FirstHeapChunk(), c.TotalChunks())
}

/// Creates a bounded ChunkPool covering `[start_chunk, max_chunks)` inside `c`'s heap chunk range (`C8`).
export ChunkPool.NewRange(a: &Arena, c: &cage.Cage, start_chunk: u32, max_chunks: u32): ChunkPool from a {
    first := c.FirstHeapChunk()
    total := c.TotalChunks()
    s := if start_chunk < first { first } else if start_chunk > total { total } else { start_chunk }
    e := if max_chunks < s { s } else if max_chunks > total { total } else { max_chunks }
    return ChunkPool(
        free_blocks: List[FreeBlock].New(a),
        committed_free_blocks: 0,
        next_chunk: s,
        max_chunks: e,
        next_block_in_chunk: 0,
        c_chunks_opened: 0,
        mem_limit_bytes: 0,
        baseline_bytes: 0,
        active_block_bytes: 0,
        active_large_bytes: 0,
        external_reserved_bytes: 0,
        in_gc_reserve: 0,
        sync_retry_armed: false,
        gc_retry_requested: false,
        gc_attempted_over_soft: false,
        oom_triggered: false,
    )
}

/// Returns total 4 MiB chunks initialized so far by this pool.
export ChunkPool.ChunksOpened(&self): u32 {
    return self.c_chunks_opened
}

/// Returns total recycled single 32 KiB blocks waiting in the free list.
export ChunkPool.FreeBlockCount(&self): int {
    return self.free_blocks.Items().Len()
}

/// Acquires one 32 KiB Immix block, commits it in the object cage, ensures chunk side-metadata in `bt`,
/// and transitions the block descriptor from Free to `new_state` under HV4 checks.
export ChunkPool.AcquireBlock(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    new_state: u8,
    owner: u32,
    flags: u8,
    hook: ?Hv4FailHook,
): vm.Error!u32 {
    return try self.AcquireBlockWithOpenHook(c, tbl, pool, mut *bt, new_state, owner, flags, none, hook)
}

ChunkPool.AcquireBlockWithOpenHook(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    new_state: u8,
    owner: u32,
    flags: u8,
    open_pub: ?&PublicBlockPool,
    hook: ?Hv4FailHook,
): vm.Error!u32 {
    is_private := IsPrivateBlockState(new_state)
    if is_private && !self.CheckPrivateBudget(cage.BlockSize) {
        fail OutOfMemory
    }
    var block_idx: u32 = 0
    if self.free_blocks.Items().Len() > 0 {
        if popped := self.free_blocks.Pop() {
            block_idx = popped.index
            if popped.committed && self.committed_free_blocks > 0 {
                self.committed_free_blocks -= 1
            }
        }
    } else {
        if self.next_chunk >= self.max_chunks {
            fail vm.RangeError
        }
        chunk_idx := self.next_chunk
        try bt.EnsureChunkMeta(pool, chunk_idx)
        if self.next_block_in_chunk == 0 {
            self.c_chunks_opened = self.c_chunks_opened +% 1
        }
        block_idx = (chunk_idx *% cage.BlocksPerChunk) +% self.next_block_in_chunk
        self.next_block_in_chunk = self.next_block_in_chunk +% 1
        if self.next_block_in_chunk >= cage.BlocksPerChunk {
            self.next_chunk = self.next_chunk +% 1
            self.next_block_in_chunk = 0
        }
    }

    block_off := u64(block_idx) *% cage.BlockSize
    try c.CommitObjectRange(tbl, block_off, cage.BlockSize)
    _ = bt.ClearAllStartBits(block_idx)
    _ = bt.ClearMarkBitmap(block_idx)
    _ = bt.SetFreeLines(block_idx, 128)
    _ = bt.SetSweepEpoch(block_idx, 0)
    _ = bt.StoreLiveBytes(block_idx, 0)
    // Mark public block open BEFORE publishing BlockStatePublic so SweepPublicSpace never sweeps a freshly acquired cursor.
    if p := open_pub {
        if !p.MarkBlockOpen(block_idx) {
            c.DecommitObjectRange(tbl, block_off, cage.BlockSize) else {}
            self.free_blocks.Push(FreeBlock(index: block_idx, committed: false)) else {}
            fail vm.RangeError
        }
    }
    st := AssertHv4BlockTransition(mut *bt, block_idx, new_state, owner, flags, hook)
    if st != Hv4HaloStatus.Ok {
        if p := open_pub {
            p.UnmarkOpenBlock(block_idx)
        }
        c.DecommitObjectRange(tbl, block_off, cage.BlockSize) else {}
        fail vm.RangeError
    }
    if is_private {
        self.active_block_bytes = self.active_block_bytes +% cage.BlockSize
    }
    return block_idx
}

/// Releases one 32 KiB block back to `BlockStateFree`, clearing start/mark bitmaps and optionally decommitting it.
export ChunkPool.ReleaseBlock(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    block_idx: u32,
    decommit: bool,
    hook: ?Hv4FailHook,
): bool {
    prev_state := bt.GetDesc(block_idx).state
    _ = bt.ClearAllStartBits(block_idx)
    _ = bt.ClearMarkBitmap(block_idx)
    if AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, hook) != Hv4HaloStatus.Ok {
        return false
    }
    if IsPrivateBlockState(prev_state) {
        if self.active_block_bytes >= cage.BlockSize {
            self.active_block_bytes = self.active_block_bytes -% cage.BlockSize
        } else {
            self.active_block_bytes = 0
        }
    }
    var do_decommit := decommit
    if !do_decommit && self.committed_free_blocks >= ChunkPoolMaxCommittedFreeBlocks {
        do_decommit = true
    }
    if do_decommit {
        block_off := u64(block_idx) *% cage.BlockSize
        c.DecommitObjectRange(tbl, block_off, cage.BlockSize) else {
            return false
        }
    } else {
        self.committed_free_blocks += 1
    }
    self.free_blocks.Push(FreeBlock(index: block_idx, committed: !do_decommit)) else {
        if !do_decommit {
            if self.committed_free_blocks > 0 {
                self.committed_free_blocks -= 1
            }
            c.DecommitObjectRange(tbl, u64(block_idx) *% cage.BlockSize, cage.BlockSize) else {}
        }
        return false
    }
    return true
}

/// Reserves `num_chunks` contiguous fresh 4 MiB chunks aligned on a 4 MiB boundary (for AL6 large spans),
/// initializing `BlockTable` side metadata for each chunk and returning the starting `chunk_idx`.
export ChunkPool.AcquireWholeChunks(
    mut self,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    num_chunks: u32,
): vm.Error!u32 {
    if num_chunks == 0 {
        fail vm.RangeError
    }
    // Skip remainder of a partially opened chunk so large chunks start cleanly on a 4 MiB boundary.
    if self.next_block_in_chunk != 0 {
        chunk_idx := self.next_chunk
        for self.next_block_in_chunk < cage.BlocksPerChunk {
            rem_block := (chunk_idx *% cage.BlocksPerChunk) +% self.next_block_in_chunk
            try self.free_blocks.Push(FreeBlock(index: rem_block, committed: false))
            self.next_block_in_chunk = self.next_block_in_chunk +% 1
        }
        self.next_chunk = self.next_chunk +% 1
        self.next_block_in_chunk = 0
    }
    if num_chunks > self.max_chunks || self.next_chunk > (self.max_chunks -% num_chunks) {
        fail vm.RangeError
    }
    start_chunk := self.next_chunk
    var i: u32 = 0
    for i < num_chunks {
        try bt.EnsureChunkMeta(pool, start_chunk +% i)
        i = i +% 1
    }
    self.c_chunks_opened = self.c_chunks_opened +% num_chunks
    self.next_chunk = self.next_chunk +% num_chunks
    return start_chunk
}

/// Return swept pages that an agent cached before it exited. Another agent
/// can keep public blocks in this window alive, preventing wholesale reuse.
/// Only decommit blocks still on this private free list and still free in
/// the block table. Repeated drains are harmless and never touch live cells.
export ChunkPool.DecommitCachedBlocks(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: &trusted.BlockTable): u64 {
    var bytes: u64 = 0
    for i in 0..self.free_blocks.Len() {
        entry := self.free_blocks.Items()[i]
        if !entry.committed || bt.GetDesc(entry.index).state != trusted.BlockStateFree {
            continue
        }
        c.DecommitObjectRange(tbl, u64(entry.index) *% cage.BlockSize, cage.BlockSize) else {
            continue
        }
        self.free_blocks.ItemsMut()[i].committed = false
        if self.committed_free_blocks > 0 {
            self.committed_free_blocks -= 1
        }
        bytes = bytes +% cage.BlockSize
    }
    return bytes
}

/// Releases arena-backed metadata owned by this ChunkPool.
export ChunkPool.Close(self) {
    ChunkPool(
        free_blocks,
        committed_free_blocks: _,
        next_chunk,
        max_chunks,
        next_block_in_chunk,
        c_chunks_opened,
        mem_limit_bytes: _,
        baseline_bytes: _,
        active_block_bytes: _,
        active_large_bytes: _,
        external_reserved_bytes: _,
        in_gc_reserve: _,
        sync_retry_armed: _,
        gc_retry_requested: _,
        gc_attempted_over_soft: _,
        oom_triggered: _,
    ) := self
    _ = next_chunk
    _ = max_chunks
    _ = next_block_in_chunk
    _ = c_chunks_opened
    _ = free_blocks.Done()
}

/// Active Immix hole cursor inside a 32 KiB recyclable block (IM1, AL4).
export struct BlockHoleCursor {
    /// Block number inside the object cage.
    export block_idx: u32
    /// Current bump granule offset within `[0, 4096)` of this block.
    export hole_cur_gran: u32
    /// Exclusive end granule offset of the current contiguous free line hole.
    export hole_end_gran: u32
    /// Next line index `[0..128]` to scan when the current hole is exhausted.
    export next_scan_line: u32
}

/// Opens a fresh empty 32 KiB block as a single contiguous 4096-granule free hole.
export NewFreshCursor(block_idx: u32): BlockHoleCursor {
    return BlockHoleCursor(block_idx: block_idx, hole_cur_gran: 0, hole_end_gran: GranulesPerBlock, next_scan_line: LinesPerBlock)
}

/// Advances `cur` to the next contiguous unmarked-line hole in `cur.block_idx` for `sweep_epoch`,
/// clearing stale IM4 object-start bits across recycled lines (IM5, AL4). Returns false when block is exhausted.
export AdvanceToNextFreeHole(bt: &trusted.BlockTable, cur: mut BlockHoleCursor, sweep_epoch: u8): bool {
    var line := cur.next_scan_line
    for line < LinesPerBlock && bt.GetLineMark(cur.block_idx, line) == sweep_epoch {
        line = line +% 1
    }
    if line >= LinesPerBlock {
        cur.hole_cur_gran = GranulesPerBlock
        cur.hole_end_gran = GranulesPerBlock
        cur.next_scan_line = LinesPerBlock
        return false
    }
    start_line := line
    for line < LinesPerBlock && bt.GetLineMark(cur.block_idx, line) != sweep_epoch {
        _ = bt.ClearLineStartBits(cur.block_idx, line)
        line = line +% 1
    }
    cur.hole_cur_gran = start_line *% GranulesPerLine
    cur.hole_end_gran = line *% GranulesPerLine
    cur.next_scan_line = line
    return true
}

BlockBumpInitCell(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    agent_cx: &cx.Cx,
    cur: mut BlockHoleCursor,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    sweep_epoch: u8,
    mark_mask: u32,
    force_black: bool,
): ?u32 {
    need_gran := Trunc[u32](size_bytes >> 3)
    if cur.hole_cur_gran > cur.hole_end_gran || need_gran > (cur.hole_end_gran -% cur.hole_cur_gran) {
        return none
    }
    block_base_idx := cur.block_idx *% GranulesPerBlock
    cell_idx := block_base_idx +% cur.hole_cur_gran
    write_w1 := size_bytes >= cage.ObjectHeaderBytes
    if !bt.PlaceCellWords(c, cell_idx, size_bytes, shape_id, aux8, gc, 0, write_w1, 0, 0) {
        return none
    }
    if !bt.SetStartBit(cell_idx) {
        return none
    }
    cur.hole_cur_gran = cur.hole_cur_gran +% need_gran

    _ = bt.AddLiveBytes(cur.block_idx, Trunc[u32](size_bytes))

    // OS7 allocation black: when marking for the matching phase (`PrivateMark` or `PublicMark`) is active,
    // new cells outside nursery are allocated marked.
    if (agent_cx.barrier_state & mark_mask) != 0 || force_black {
        _ = bt.MarkGranuleAtomic(cell_idx)
        _ = bt.MarkCellLines(cell_idx, size_bytes, sweep_epoch)
    }
    return some(cell_idx)
}

FillHoleTail(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    cur: &BlockHoleCursor,
    is_public: bool,
) {
    if cur.hole_cur_gran < cur.hole_end_gran {
        tail_bytes := u64(cur.hole_end_gran -% cur.hole_cur_gran) *% 8
        tail_idx := (cur.block_idx *% GranulesPerBlock) +% cur.hole_cur_gran
        _ = WriteFillerCell(c, mut *bt, tail_idx, tail_bytes, is_public)
    }
}

/// Per-agent OS13 credit for dedicated private symbol placements.
export struct PinnedSymbolCredit {
    owner_id: u32
    bytes: u64
}

/// Old-space allocator implementing Immix line-hole recycling, medium overflow blocks, pretenuring,
/// and allocation-black placement during marking. 100% safe Mk.
export linear view struct OldAllocator {
    owner_id: u32
    o_sweep_epoch: u8
    has_active: bool
    active: BlockHoleCursor
    has_overflow: bool
    overflow: BlockHoleCursor
    recycled: List[u32]
    all_blocks: List[u32]
    /// Bytes `AllocOld` has placed since `New`: the old-space allocation-ratio trigger reads its growth.
    o_allocated: u64
    /// The nursery promotion targets already in `o_allocated`. OS13 excludes these relocations.
    o_promotion_bytes: u64
    /// Logical bytes placed in this agent's dedicated private symbol blocks. Used only for OS13.
    export pinned_credit: PinnedSymbolCredit
    /// WK7 hold: true while `OldCycle` is in `PhaseWk7Wait` so promoted/pretenured cells stay marked until sweep.
    marking_hold: bool
}

/// Enables or disables allocation-black hold for old-private placements while waiting on `PhaseWk7Wait`.
export OldAllocator.SetMarkingHold(mut self, hold: bool) {
    self.marking_hold = hold
}

/// True while old-private placements during `PhaseWk7Wait` allocate black.
export OldAllocator.MarkingHold(&self): bool {
    return self.marking_hold
}

/// Creates a per-agent OldAllocator owned by `owner_id`.
export OldAllocator.New(a: &Arena, owner_id: u32, sweep_epoch: u8): OldAllocator from a {
    empty := BlockHoleCursor(block_idx: 0, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: LinesPerBlock)
    return OldAllocator(
        owner_id: owner_id,
        o_sweep_epoch: sweep_epoch,
        has_active: false,
        active: empty,
        has_overflow: false,
        overflow: empty,
        recycled: List[u32].New(a),
        all_blocks: List[u32].New(a),
        o_allocated: 0,
        o_promotion_bytes: 0,
        pinned_credit: PinnedSymbolCredit(owner_id: owner_id, bytes: 0),
        marking_hold: false,
    )
}

/// Bytes placed by `AllocOld` (promotion and pretenuring) since `New` (OS1).
export OldAllocator.AllocatedBytes(&self): u64 {
    return self.o_allocated
}

/// Returns current sweep epoch used for line-mark scanning and OS7 black allocation.
export OldAllocator.SweepEpoch(&self): u8 {
    return self.o_sweep_epoch
}

/// Advances the sweep epoch (wrapping around cleanly avoiding 0 if desired) and enqueues `block_idx` for recycling.
export OldAllocator.AddRecycledBlock(mut self, bt: &trusted.BlockTable, block_idx: u32): bool {
    desc := bt.GetDesc(block_idx)
    if desc.state != trusted.BlockStateOldPrivate && desc.state != trusted.BlockStateMixed {
        return false
    }
    self.recycled.Push(block_idx) else {
        return false
    }
    return true
}

/// Updates the sweep epoch for future black allocations and recycled-block scans.
export OldAllocator.SetSweepEpoch(mut self, epoch: u8) {
    self.o_sweep_epoch = epoch
}

/// Returns total number of old/overflow blocks acquired by this allocator.
export OldAllocator.BlockCount(&self): int {
    return self.all_blocks.Items().Len()
}

/// Returns the block index currently serving medium overflow allocations, or none if unallocated (AL4).
export OldAllocator.OverflowBlockIndex(&self): ?u32 {
    if !self.has_overflow {
        return none
    }
    return some(self.overflow.block_idx)
}

/// Returns the block index currently serving active bump allocations, or none if unallocated.
export OldAllocator.ActiveBlockIndex(&self): ?u32 {
    if !self.has_active {
        return none
    }
    return some(self.active.block_idx)
}

OldAllocator.ActivateNextBlock(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    hook: ?Hv4FailHook,
): AllocError!void {
    for self.recycled.Items().Len() > 0 {
        if bidx := self.recycled.Pop() {
            var cur := BlockHoleCursor(block_idx: bidx, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: 0)
            if AdvanceToNextFreeHole(&*bt, mut cur, self.o_sweep_epoch) {
                self.active = cur
                self.has_active = true
                return
            }
        }
    }
    new_blk := chunks.AcquireBlock(c, tbl, pool, mut *bt, trusted.BlockStateOldPrivate, self.owner_id, 0, hook) else {
        fail OutOfMemory
    }
    self.all_blocks.Push(new_blk) else {
        _ = chunks.ReleaseBlock(c, tbl, mut *bt, new_blk, false, hook)
        fail OutOfMemory
    }
    self.active = NewFreshCursor(new_blk)
    self.has_active = true
}

OldAllocator.AllocInOverflow(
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
    hook: ?Hv4FailHook,
): AllocError!u32 {
    if self.has_overflow {
        if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.overflow, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
            return idx
        }
        FillHoleTail(c, mut *bt, &self.overflow, false)
        self.has_overflow = false
    }
    ov_blk := chunks.AcquireBlock(c, tbl, pool, mut *bt, trusted.BlockStateOldPrivate, self.owner_id, trusted.BlockFlagOverflow, hook) else {
        fail OutOfMemory
    }
    self.all_blocks.Push(ov_blk) else {
        _ = chunks.ReleaseBlock(c, tbl, mut *bt, ov_blk, false, hook)
        fail OutOfMemory
    }
    self.overflow = NewFreshCursor(ov_blk)
    self.has_overflow = true
    idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.overflow, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) else {
        fail OutOfMemory
    }
    return idx
}

/// Allocates a small or medium cell in old space (`AL4`), routing medium cells that miss the active hole
/// into a dedicated `BlockFlagOverflow` block, filling unused tail gaps with filler cells, and allocating black under OS7.
/// The bytes placed count toward OS1's trigger.
export OldAllocator.AllocOld(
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
    hook: ?Hv4FailHook,
): AllocError!u32 {
    idx := try self.PlaceOld(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, hook)
    self.o_allocated = self.o_allocated +% size_bytes
    return idx
}

/// `AllocOld`'s placement.
OldAllocator.PlaceOld(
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
    hook: ?Hv4FailHook,
): AllocError!u32 {
    cls := ClassifySize(size_bytes)
    if cls == SizeClass.Invalid || cls == SizeClass.Large {
        fail InvalidSize
    }
    if self.has_active {
        if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
            return idx
        }
        if cls == SizeClass.Medium {
            // AL4: medium cell that does not fit the current active hole routes to the dedicated overflow block.
            return try self.AllocInOverflow(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, hook)
        }
        FillHoleTail(c, mut *bt, &self.active, false)
        if AdvanceToNextFreeHole(&*bt, mut self.active, self.o_sweep_epoch) {
            if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
                return idx
            }
        }
        self.has_active = false
    }

    try self.ActivateNextBlock(c, tbl, pool, mut *bt, mut *chunks, hook)
    if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
        return idx
    }
    if cls == SizeClass.Medium {
        return try self.AllocInOverflow(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, hook)
    }
    fail OutOfMemory
}

/// Pre-tenured old-space allocation entry point (AL4: arrays/allocations routed straight into old space).
export OldAllocator.AllocPretenured(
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
    hook: ?Hv4FailHook,
): AllocError!u32 {
    return try self.AllocOld(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, hook)
}

/// Allocates a small/medium cell at a specific line offset `[0..31]` granules inside the active old block
/// by emitting a filler cell over any skipped preceding granules (AL2, IM1 — useful for exact line-offset coverage).
export OldAllocator.AllocAtLineOffset(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: &cx.Cx,
    target_gran_in_line: u32,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    cls := ClassifySize(size_bytes)
    if cls == SizeClass.Invalid || cls == SizeClass.Large || target_gran_in_line >= GranulesPerLine {
        fail InvalidSize
    }
    need_gran := Trunc[u32](size_bytes >> 3)
    for _ in 0..2 {
        if !self.has_active {
            try self.ActivateNextBlock(c, tbl, pool, mut *bt, mut *chunks, hook)
        }
        for true {
            cur_in_line := self.active.hole_cur_gran & (GranulesPerLine -% 1)
            pad_gran := if target_gran_in_line >= cur_in_line {
                target_gran_in_line -% cur_in_line
            } else {
                (GranulesPerLine -% cur_in_line) +% target_gran_in_line
            }
            avail := self.active.hole_end_gran -% self.active.hole_cur_gran
            if pad_gran +% need_gran <= avail {
                if pad_gran > 0 {
                    pad_idx := (self.active.block_idx *% GranulesPerBlock) +% self.active.hole_cur_gran
                    if !WriteFillerCell(c, mut *bt, pad_idx, u64(pad_gran) *% 8, false) {
                        fail OutOfMemory
                    }
                    self.active.hole_cur_gran = self.active.hole_cur_gran +% pad_gran
                }
                if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
                    return idx
                }
            }
            if cls == SizeClass.Medium {
                // AL4: medium cell that misses the current hole uses a fresh overflow block at the requested line offset.
                if target_gran_in_line == 0 {
                    return try self.AllocInOverflow(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, hook)
                }
                ov_blk := chunks.AcquireBlock(c, tbl, pool, mut *bt, trusted.BlockStateOldPrivate, self.owner_id, trusted.BlockFlagOverflow, hook) else {
                    fail OutOfMemory
                }
                self.all_blocks.Push(ov_blk) else {
                    _ = chunks.ReleaseBlock(c, tbl, mut *bt, ov_blk, false, hook)
                    fail OutOfMemory
                }
                if self.has_overflow {
                    FillHoleTail(c, mut *bt, &self.overflow, false)
                }
                self.overflow = NewFreshCursor(ov_blk)
                self.has_overflow = true
                pad_idx := ov_blk *% GranulesPerBlock
                if !WriteFillerCell(c, mut *bt, pad_idx, u64(target_gran_in_line) *% 8, false) {
                    fail OutOfMemory
                }
                self.overflow.hole_cur_gran = target_gran_in_line
                if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.overflow, size_bytes, shape_id, aux8, cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, self.marking_hold) {
                    return idx
                }
                fail OutOfMemory
            }
            FillHoleTail(c, mut *bt, &self.active, false)
            if !AdvanceToNextFreeHole(&*bt, mut self.active, self.o_sweep_epoch) {
                self.has_active = false
                break
            }
        }
    }
    fail OutOfMemory
}

/// Decommits and frees any remaining private `BlockStateOldPrivate` blocks owned by this allocator on agent exit,
/// leaving `Mixed`/`Public`/`Image` blocks intact in `ClusterBlockMeta`.
export OldAllocator.ReleasePrivate(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    hook: ?Hv4FailHook,
) {
    self.has_active = false
    self.has_overflow = false
    items := self.all_blocks.Items()
    for i in 0..items.Len() {
        blk := items[i]
        d := bt.GetDesc(blk)
        if d.state == trusted.BlockStateOldPrivate && d.owner == self.owner_id {
            _ = chunks.ReleaseBlock(c, tbl, mut *bt, blk, true, hook)
        }
    }
}

/// Releases arena-backed metadata lists owned by this OldAllocator.
export OldAllocator.Close(self) {
    OldAllocator(owner_id, o_sweep_epoch, has_active, active, has_overflow, overflow, recycled, all_blocks, o_allocated, o_promotion_bytes, pinned_credit, marking_hold) := self
    _ = o_allocated
    _ = o_promotion_bytes
    _ = pinned_credit
    _ = marking_hold
    _ = owner_id
    _ = o_sweep_epoch
    _ = has_active
    _ = active
    _ = has_overflow
    _ = overflow
    _ = recycled.Done()
    _ = all_blocks.Done()
}

/// Allocates non-moving pinned symbol cells in dedicated `BlockFlagPinnedOnly` blocks.
export linear view struct PinnedSymbolAllocator {
    owner_id: u32
    o_sweep_epoch: u8
    has_active: bool
    active: BlockHoleCursor
    blocks: List[u32]
}

/// Creates a PinnedSymbolAllocator for `owner_id`.
export PinnedSymbolAllocator.New(a: &Arena, owner_id: u32, sweep_epoch: u8): PinnedSymbolAllocator from a {
    empty := BlockHoleCursor(block_idx: 0, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: LinesPerBlock)
    return PinnedSymbolAllocator(owner_id: owner_id, o_sweep_epoch: sweep_epoch, has_active: false, active: empty, blocks: List[u32].New(a))
}

/// Returns number of pinned-symbol blocks opened by this allocator.
export PinnedSymbolAllocator.BlockCount(&self): int {
    return self.blocks.Items().Len()
}

/// Allocates a private symbol cell (`GcPinned | GcBarrier`) in a `BlockFlagPinnedOnly` block, increments
/// `pinned_count` and credits the same agent's old allocator for OS13. A mismatched owner refuses placement.
export PinnedSymbolAllocator.AllocPinned(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    credit: mut PinnedSymbolCredit,
    agent_cx: &cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    if credit.owner_id != self.owner_id {
        fail OutOfMemory
    }
    cls := ClassifySize(size_bytes)
    if cls == SizeClass.Invalid || cls == SizeClass.Large {
        fail InvalidSize
    }
    if self.has_active {
        if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcPinned | cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, false) {
            _ = bt.IncPinned(self.active.block_idx)
            credit.bytes = credit.bytes +% size_bytes
            return idx
        }
        FillHoleTail(c, mut *bt, &self.active, false)
        self.has_active = false
    }
    blk := chunks.AcquireBlock(c, tbl, pool, mut *bt, trusted.BlockStateOldPrivate, self.owner_id, trusted.BlockFlagPinnedOnly, hook) else {
        fail OutOfMemory
    }
    self.blocks.Push(blk) else {
        _ = chunks.ReleaseBlock(c, tbl, mut *bt, blk, false, hook)
        fail OutOfMemory
    }
    self.active = NewFreshCursor(blk)
    self.has_active = true
    idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, cage.GcPinned | cage.GcBarrier, self.o_sweep_epoch, barrier.BarrierStatePrivateMark, false) else {
        fail OutOfMemory
    }
    _ = bt.IncPinned(blk)
    credit.bytes = credit.bytes +% size_bytes
    return idx
}

/// Decommits and frees any remaining private `BlockStateOldPrivate` blocks owned by this PinnedSymbolAllocator.
export PinnedSymbolAllocator.ReleasePrivate(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    hook: ?Hv4FailHook,
) {
    self.has_active = false
    items := self.blocks.Items()
    for i in 0..items.Len() {
        blk := items[i]
        d := bt.GetDesc(blk)
        if d.state == trusted.BlockStateOldPrivate && d.owner == self.owner_id {
            _ = chunks.ReleaseBlock(c, tbl, mut *bt, blk, true, hook)
        }
    }
}

/// Releases arena-backed metadata owned by this PinnedSymbolAllocator.
export PinnedSymbolAllocator.Close(self) {
    PinnedSymbolAllocator(owner_id, o_sweep_epoch, has_active, active, blocks) := self
    _ = owner_id
    _ = o_sweep_epoch
    _ = has_active
    _ = active
    _ = blocks.Done()
}
