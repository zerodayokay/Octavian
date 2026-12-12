// Why: every 32 KiB object-cage block and 4 MiB chunk needs trusted-space descriptors, start/mark bitmaps, line marks, and guarded cell accessors.
// What: BlockDesc, ClusterBlockMeta, BlockTable, state/flag/geometry constants, and cell/bitmap/transition methods.
// How: pairs a power-of-two masked BlockDesc table with a 36-page per-chunk side-metadata table committed on demand, shares Public/Mixed/Image metadata lock-free via ClusterBlockMeta, and enforces HV4 checks on guarded cell operations.

import cage
import oct_base.bits
import oct_platform.vm
import std.atomic
import std.mem

// Immix block metadata in trusted space (02-heap.md IM1 to IM3; 07 SX8): the block geometry, the 64-byte `BlockDesc`
// and its IM2 state machine, and the two trusted tables behind them, descriptors by block and side-metadata runs by
// 4 MiB chunk, held per agent (`BlockTable`) and, for `Public`, `Mixed` and `Image` blocks, cluster-wide
// (`ClusterBlockMeta`). A write that gives a block a shared state, or takes one away, mirrors into the cluster table
// under its growth lock. The side bitmaps and line marks are read and written in `block_side_meta.mk`; HV4's cell
// check and the per-field cell accesses are in `cell_fields.mk`.

/// Maximum number of 32 KiB Immix blocks in the 32 GiB usable object cage (2^20 blocks, IM1, IM3).
export const DefaultMaxBlocks: u32 = 1_048_576

/// Default initial committed block descriptors (power of two; 1024 blocks = 8 chunks).
export const DefaultInitBlocks: u32 = 1024

/// Maximum number of 4 MiB chunks in the 32 GiB usable object cage (8192 chunks, C8).
export const DefaultMaxChunks: u32 = 8192

/// Default initial committed chunk side-metadata table entries (power of two).
export const DefaultInitChunks: u32 = 16

/// Number of 32 KiB blocks per 4 MiB chunk (IM1).
export const BlocksPerChunk: u32 = 128

/// Number of 256-byte lines per 32 KiB Immix block (IM1).
export const LinesPerBlock: u32 = 128

/// Byte size of one Immix line (IM1).
export const LineBytes: u64 = 256

/// Number of 8-byte granules per 256-byte Immix line (IM1).
export const GranulesPerLine: u32 = 32

/// Number of 8-byte granules per 32 KiB Immix block (IM1).
export const GranulesPerBlock: u32 = 4096

/// Number of 64-bit bitmap words per 32 KiB block (512 bytes, one bit per granule).
export const BitmapWordsPerBlock: u32 = 64

/// Number of 4 KiB pages per 32 KiB block, each a possible large-cell start (AL6).
export const PagesPerBlock: u32 = 8

/// Number of 8-byte granules per 4 KiB page (AL6).
export const GranulesPerPage: u32 = 512

/// Byte size of per-block side bitmaps and line marks: 128 line marks + 512B mark bitmap + 512B start bitmap (IM3).
export const BlockSideMetaBytes: u64 = 1152

/// Number of 4 KiB pages of side bitmaps/line marks per 4 MiB chunk (128 * 1152 = 147,456 = 36 * 4096, IM3).
export const ChunkSideMetaPages: u32 = 36

/// Block state: free block in cluster pool, possibly decommitted (IM2).
export const BlockStateFree: u8 = 0

/// Block state: agent-owned nursery block (IM2).
export const BlockStateNursery: u8 = 1

/// Block state: agent-owned old-private block (IM2).
export const BlockStateOldPrivate: u8 = 2

/// Block state: agent-owned mixed block holding private and public cells (IM2, H6, H8).
export const BlockStateMixed: u8 = 3

/// Block state: cluster-owned public block.
export const BlockStatePublic: u8 = 4

/// Block state: read-only cluster image block (IM2, IMG1, IMG3).
export const BlockStateImage: u8 = 5

/// Block descriptor flag bit 0: block holds remembered cells after remembered-set overflow (BR3).
export const BlockFlagDirty: u8 = 1 << 0

/// Block descriptor flag bit 1: block holds marked cells needing rescan after SATB flush fallback (BR3).
export const BlockFlagRescan: u8 = 1 << 1

/// Block descriptor flag bit 2: block is an evacuation candidate (IM3, OS9).
export const BlockFlagEvacCandidate: u8 = 1 << 2

/// Block descriptor flag bit 3: block belongs to a large-object chunk (AL6).
export const BlockFlagLarge: u8 = 1 << 3

/// Block descriptor flag bit 4: block holds pinned symbols/private names only, never evacuated.
export const BlockFlagPinnedOnly: u8 = 1 << 4

/// Block descriptor flag bit 5: old-private overflow block used for medium cells (AL4).
export const BlockFlagOverflow: u8 = 1 << 5

/// Fixed 64-byte per-block descriptor stored in trusted space.
export struct BlockDesc {
    /// Offset 0: IM2 block state (Free..Image).
    export state: u8
    /// Offset 1: IM3 flags (dirty, rescan, evac candidate, large, pinned-only, overflow).
    export flags: u8
    /// Offset 2: 8-bit marking/sweeping epoch (IM3).
    export sweep_epoch: u8
    /// Offset 3: reserved alignment byte.
    export reserved0: u8
    /// Offset 4: owning agent slot id (0 for free, public, or image blocks; IM2, S12).
    export owner: u32
    /// Offset 8: live bytes counted during the last marking cycle (IM3, IM7).
    export live_bytes: u32
    /// Offset 12: number of free lines after sweeping (IM3, IM6).
    export free_lines: u16
    /// Offset 14: number of pinned cells in this block (IM3, OS9).
    export pinned_count: u16
    /// Offsets 16..47: for each of the block's 8 pages, the committed page-run length in 4 KiB pages of the large cell
    /// that starts there, 0 where none does (AL6). Large blocks are committed only where runs lie, so the heap walk
    /// reads a large cell only inside its run.
    export large_runs: [8]u32
    /// Offsets 48..63: reserved 16 bytes padding the descriptor to 64 bytes (IM3).
    export reserved: [2]u64
}

/// Sentinel descriptor for free or uncommitted blocks (IM2, IM3, SX8).
export const FreeBlockDesc: BlockDesc = BlockDesc(
    state: BlockStateFree,
    flags: 0,
    sweep_epoch: 0,
    reserved0: 0,
    owner: 0,
    live_bytes: 0,
    free_lines: 128,
    pinned_count: 0,
    large_runs: [0; 8],
    reserved: [0; 2],
)

/// The committed run length in 4 KiB pages of the large cell starting at `cage_idx`, a granule of this block; 0 when
/// `cage_idx` is no page start or no large cell starts there (AL6).
export BlockDesc.LargeRunPages(&self, cage_idx: u32): u32 {
    if (cage_idx & (GranulesPerPage -% 1)) != 0 {
        return 0
    }
    return self.large_runs[Cast[int]((cage_idx >> 9) & (PagesPerBlock -% 1))]
}

/// Total byte size of BlockDesc (64 bytes, IM3, VH B12).
export const BlockDescSize: int = SizeOf[BlockDesc]()

/// Byte offset of BlockDesc.state (0).
export const OffBlockState: int = mem.OffsetOf[BlockDesc]("state")

/// Byte offset of BlockDesc.flags (1).
export const OffBlockFlags: int = mem.OffsetOf[BlockDesc]("flags")

/// Byte offset of BlockDesc.sweep_epoch (2).
export const OffBlockSweepEpoch: int = mem.OffsetOf[BlockDesc]("sweep_epoch")

/// Byte offset of BlockDesc.owner (4).
export const OffBlockOwner: int = mem.OffsetOf[BlockDesc]("owner")

/// Byte offset of BlockDesc.live_bytes (8).
export const OffBlockLiveBytes: int = mem.OffsetOf[BlockDesc]("live_bytes")

/// Byte offset of BlockDesc.free_lines (12).
export const OffBlockFreeLines: int = mem.OffsetOf[BlockDesc]("free_lines")

/// Byte offset of BlockDesc.pinned_count (14).
export const OffBlockPinnedCount: int = mem.OffsetOf[BlockDesc]("pinned_count")

/// Byte offset of BlockDesc.large_runs (16).
export const OffBlockLargeRuns: int = mem.OffsetOf[BlockDesc]("large_runs")

/// Returns true iff `s` is a valid IM2 block state constant.
export IsValidBlockState(s: u8): bool {
    return s <= BlockStateImage
}

IsSharedBlockState(s: u8): bool {
    return s == BlockStateMixed || s == BlockStatePublic || s == BlockStateImage
}

/// Validates a block-state transition against allowed cage/collection state edges.
export IsValidBlockTransition(from_state: u8, to_state: u8): bool {
    if !IsValidBlockState(from_state) || !IsValidBlockState(to_state) {
        return false
    }
    if from_state == BlockStateFree {
        return to_state == BlockStateNursery || to_state == BlockStateOldPrivate || to_state == BlockStatePublic || to_state == BlockStateImage
    }
    if from_state == BlockStateNursery {
        return to_state == BlockStateOldPrivate || to_state == BlockStateMixed || to_state == BlockStateFree
    }
    if from_state == BlockStateOldPrivate {
        return to_state == BlockStateMixed || to_state == BlockStateFree
    }
    if from_state == BlockStateMixed {
        return to_state == BlockStatePublic || to_state == BlockStateFree
    }
    if from_state == BlockStatePublic {
        return to_state == BlockStateFree
    }
    // BlockStateImage blocks are read-only for the cluster's lifetime (IMG3).
    return false
}

struct ChunkSideMeta {
    // First, so LocalBlockSideBase reads this word alone: it is all a cell check needs of the entry.
    bitmaps_base: u64
    run: PageRun
}

const EmptyChunkSideMeta: ChunkSideMeta = ChunkSideMeta(
    run: PageRun(p_start: 0, p_count: 0, p_offset: 0, p_addr: 0),
    bitmaps_base: 0,
)

ValidateBlockTableBounds(max_blocks: u32, init_blocks: u32): vm.Error!void {
    if max_blocks < BlocksPerChunk || max_blocks > DefaultMaxBlocks || !bits.IsPowerOfTwo(u64(max_blocks)) {
        fail vm.Misaligned
    }
    if init_blocks < BlocksPerChunk || init_blocks > max_blocks || !bits.IsPowerOfTwo(u64(init_blocks)) {
        fail vm.Misaligned
    }
}

CreateBlockTablePair(
    max_blocks: u32,
    init_blocks: u32,
): vm.Error!(descs: vm.TrustedTable[BlockDesc], chunk_sides: vm.TrustedTable[ChunkSideMeta]) {
    try ValidateBlockTableBounds(max_blocks, init_blocks)
    max_chunks := max_blocks >> 7
    init_chunks := init_blocks >> 7
    descs := try vm.TrustedTable[BlockDesc].New(max_blocks, init_blocks, FreeBlockDesc)
    chunk_sides := vm.TrustedTable[ChunkSideMeta].New(max_chunks, init_chunks, EmptyChunkSideMeta) else err {
        descs.Release()
        fail err
    }
    return (descs: descs, chunk_sides: chunk_sides)
}

ReleaseBlockTablePair(
    pool: &TrustedPool,
    descs: vm.TrustedTable[BlockDesc],
    chunk_sides: vm.TrustedTable[ChunkSideMeta],
) {
    n := chunk_sides.CommittedLen()
    var i: u32 = 0
    for i < n {
        cs := chunk_sides.Get(i)
        if cs.bitmaps_base != 0 {
            pool.FreePages(cs.run) else {}
        }
        i = i +% 1
    }
    chunk_sides.Release()
    descs.Release()
}

/// Cluster-shared side-metadata table (`Send + Share`) for `BlockStatePublic`, `BlockStateMixed`, and
/// `BlockStateImage` blocks. Private `Nursery` and `OldPrivate` blocks stay
/// local to each agent's `BlockTable`. Growth serializes under `grow_lock`; readers inspect `descs` and chunk
/// side bitmaps lock-free via `Acquire` loads paired with `Release` publication.
export linear view struct ClusterBlockMeta {
    pool: &TrustedPool
    descs: vm.TrustedTable[BlockDesc]
    chunk_sides: vm.TrustedTable[ChunkSideMeta]
    // lock ClusterBlockMeta growth lock
    grow_lock: atomic.Spin[u32]
}

/// Reserves and initializes a cluster-shared `ClusterBlockMeta` backed by `pool` (`CS17`).
export ClusterBlockMeta.New(
    pool: &TrustedPool,
    max_blocks: u32,
    init_blocks: u32,
): vm.Error!ClusterBlockMeta from pool {
    (descs, chunk_sides) := try CreateBlockTablePair(max_blocks, init_blocks)
    return ClusterBlockMeta(
        pool: pool,
        descs: descs,
        chunk_sides: chunk_sides,
        grow_lock: atomic.Spin[u32].New(0),
    )
}

/// Reserves and initializes a `ClusterBlockMeta` with full 2^20 block capacity (32 GiB object cage, IM3).
export ClusterBlockMeta.NewDefault(pool: &TrustedPool): vm.Error!ClusterBlockMeta from pool {
    return try ClusterBlockMeta.New(pool, DefaultMaxBlocks, DefaultInitBlocks)
}

/// Releases all committed chunk side-metadata PageRuns back to `self.pool` and frees both `TrustedTable`s.
export ClusterBlockMeta.Release(self) {
    ClusterBlockMeta(pool, descs, chunk_sides, grow_lock) := self
    _ = grow_lock
    ReleaseBlockTablePair(pool, descs, chunk_sides)
}

/// Reads the state byte of `block_idx` in `ClusterBlockMeta` with an `Acquire` load (`CS17`).
export ClusterBlockMeta.LoadState(&self, block_idx: u32): u8 {
    return TableLoadState(&self.descs, block_idx)
}

/// Trusted-space side-metadata table indexed by 32 KiB block number.
/// Stores 64-byte BlockDesc records in vm.TrustedTable[BlockDesc] and per-chunk 36-page line/mark/start bitmaps
/// in TrustedSpace. Every descriptor read uses TrustedTable.Get's power-of-two mask (SX8).
/// When attached to a `ClusterBlockMeta`, `Public`/`Mixed`/`Image` blocks mirror into the cluster table while
/// private `Nursery` and `OldPrivate` blocks stay isolated per agent.
export linear view struct BlockTable {
    descs: vm.TrustedTable[BlockDesc]
    chunk_sides: vm.TrustedTable[ChunkSideMeta]
    cluster_pub: ?&ClusterBlockMeta
    obj_usable_size: u64
}

/// Reserves and initializes a BlockTable with power-of-two `max_blocks` and `init_blocks` (IM3, SX8).
export BlockTable.New(max_blocks: u32, init_blocks: u32): vm.Error!BlockTable {
    (descs, chunk_sides) := try CreateBlockTablePair(max_blocks, init_blocks)
    return BlockTable(descs: descs, chunk_sides: chunk_sides, cluster_pub: none, obj_usable_size: cage.UsableCageSize)
}

/// Reserves and initializes a BlockTable with full 2^20 block capacity (32 GiB object cage, IM3).
export BlockTable.NewDefault(): vm.Error!BlockTable {
    return try BlockTable.New(DefaultMaxBlocks, DefaultInitBlocks)
}

/// Reserves and initializes a `BlockTable` attached to cluster-shared `cm`.
export BlockTable.NewWithCluster(
    max_blocks: u32,
    init_blocks: u32,
    cm: &ClusterBlockMeta,
): vm.Error!BlockTable from cm {
    (descs, chunk_sides) := try CreateBlockTablePair(max_blocks, init_blocks)
    return BlockTable(descs: descs, chunk_sides: chunk_sides, cluster_pub: some(cm), obj_usable_size: cage.UsableCageSize)
}

/// Reserves and initializes a full-capacity `BlockTable` attached to cluster-shared `cm`.
export BlockTable.NewDefaultWithCluster(cm: &ClusterBlockMeta): vm.Error!BlockTable from cm {
    return try BlockTable.NewWithCluster(DefaultMaxBlocks, DefaultInitBlocks, cm)
}

/// Binds this `BlockTable`'s HV4 usable object-cage bound to `usable_bytes` (e.g. `c.ObjUsableSize()`, `[B-1]`).
export BlockTable.SetObjUsableSize(mut self, usable_bytes: u64) {
    if usable_bytes > cage.NullRegionSize && usable_bytes <= cage.UsableCageSize {
        self.obj_usable_size = usable_bytes
    }
}

/// Returns this `BlockTable`'s active HV4 usable object-cage bound in bytes.
export BlockTable.ObjUsableSize(&self): u64 {
    return self.obj_usable_size
}

/// Returns the currently published power-of-two committed descriptor count across local and cluster metadata.
export BlockTable.CommittedLen(&self): u32 {
    local_n := self.descs.CommittedLen()
    if cm := self.cluster_pub {
        cm_n := cm.descs.CommittedLen()
        if cm_n > local_n {
            return cm_n
        }
    }
    return local_n
}

/// Returns the maximum reserved block descriptor count.
export BlockTable.MaxLen(&self): u32 {
    return self.descs.MaxLen()
}

/// The first block at or after `b` and below `end` whose 4 MiB chunk has side metadata in this agent's table or the
/// cluster's, else `end`: what a loop over the committed descriptors visits. `EnsureChunkMetaIn` sets a chunk's side
/// metadata before any block of the chunk is placed (`AcquireBlock`, the large chunks, `MirrorDescriptor`), so every
/// block of a chunk without it reads Free in both tables, and the loop steps past the whole chunk without reading its
/// 128 descriptors. The descriptor pages of chunks no agent placed a block in (the image region below the first agent
/// chunk, other agents' chunks) then stay untouched, where a full walk made each of them resident in every agent's
/// table at its first old-generation cycle. Reads only the chunk side tables' first words.
export BlockTable.NextPlacedBlock(&self, b: u32, end: u32): u32 {
    var cur := b
    for cur < end {
        chunk := cur >> 7
        if ChunkHasSideMeta(&self.chunk_sides, chunk) {
            return cur
        }
        if cm := self.cluster_pub {
            if ChunkHasSideMeta(&cm.chunk_sides, chunk) {
                return cur
            }
        }
        cur = (chunk +% 1) *% BlocksPerChunk
    }
    return end
}

/// The first block at or after `b` and below `end` whose 4 MiB chunk has side metadata in this agent's own table, else
/// `end`: what a loop over the agent's own blocks (old private, its mixed, its nursery) visits. Every block an agent
/// places comes from its own chunk pool, which sets the chunk's side metadata in this table first (`AcquireBlock`,
/// `AcquireWholeChunks`), so a chunk without it holds none of the agent's blocks. Unlike `NextPlacedBlock`, chunks that
/// only the cluster table knows (the image region, other agents' chunks, the public pool's) are stepped over, so their
/// descriptor pages in this table and in the cluster's stay untouched by the agent's old-generation cycle.
export BlockTable.NextOwnBlock(&self, b: u32, end: u32): u32 {
    var cur := b
    for cur < end {
        chunk := cur >> 7
        if ChunkHasSideMeta(&self.chunk_sides, chunk) {
            return cur
        }
        cur = (chunk +% 1) *% BlocksPerChunk
    }
    return end
}

/// Whether the 4 MiB chunk of block `b` has side metadata in this agent's own table: true for every block the agent
/// placed (`NextOwnBlock`'s premise, which HV1's walk checks for each nursery and old-private block).
export BlockTable.OwnChunkHasSideMeta(&self, b: u32): bool {
    return ChunkHasSideMeta(&self.chunk_sides, b >> 7)
}

/// Whether chunk `chunk_idx` has side metadata in `chunk_sides`: its entry's first word, as `LocalBlockSideBase`
/// reads it; false past the committed entries.
ChunkHasSideMeta(chunk_sides: &vm.TrustedTable[ChunkSideMeta], chunk_idx: u32): bool {
    entry := chunk_sides.ExactEntryAddr(chunk_idx) else {
        return false
    }
    // relaxed; the entry's first word, read as LocalBlockSideBase reads it: EnsureChunkMetaIn sets it
    // before any block of the chunk is placed (IM3a)
    return RawAtomicU64(entry).Load(atomic.Relaxed) != 0
}

EnsureChunkMetaIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    pool: &TrustedPool,
    chunk_idx: u32,
): vm.Error!void {
    if chunk_idx >= chunk_sides.MaxLen() {
        fail vm.RangeError
    }
    needed_blocks := (chunk_idx +% 1) *% BlocksPerChunk
    // grow without writing entries, so the descriptors of chunks below an agent's first one (and past its
    // last) stay untouched pages instead of resident ones; a never-written entry reads Free through TableGetDesc,
    // and the side table's free entry is all zero bytes.
    for descs.CommittedLen() < needed_blocks {
        _ = try descs.GrowZeroed()
    }
    for chunk_sides.CommittedLen() <= chunk_idx {
        _ = try chunk_sides.GrowZeroed()
    }
    existing := chunk_sides.Get(chunk_idx)
    if existing.bitmaps_base != 0 {
        return
    }
    run := try pool.AllocPages(ChunkSideMetaPages)
    base := run.Addr()
    total_words := (u64(ChunkSideMetaPages) *% PageSize) >> 3
    RawZeroU64Words(base, total_words)
    _ = chunk_sides.Set(chunk_idx, ChunkSideMeta(run: run, bitmaps_base: base))
}

ClusterBlockMeta.MirrorDescriptor(
    &self,
    local_descs: &vm.TrustedTable[BlockDesc],
    local_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    next: BlockDesc,
): bool {
    var g := self.grow_lock.Lock()
    if block_idx >= self.descs.MaxLen() {
        g.Unlock()
        return false
    }
    if IsSharedBlockState(next.state) {
        chunk_idx := block_idx >> 7
        EnsureChunkMetaIn(&self.descs, &self.chunk_sides, self.pool, chunk_idx) else {
            g.Unlock()
            return false
        }
        cur_cm_state := TableLoadState(&self.descs, block_idx)
        if cur_cm_state == BlockStateFree && LocalBlockSideBase(local_descs, local_sides, block_idx) != 0 {
            var w: u32 = 0
            for w < BitmapWordsPerBlock {
                sw := StartBitsWordIn(local_descs, local_sides, block_idx, w)
                if sw != 0 {
                    _ = OrStartBitsWordIn(&self.descs, &self.chunk_sides, block_idx, w, sw)
                }
                mw := MarkBitsWordIn(local_descs, local_sides, block_idx, w)
                if mw != 0 {
                    _ = OrMarkBitsWordIn(&self.descs, &self.chunk_sides, block_idx, w, mw)
                }
                w = w +% 1
            }
            var l: u32 = 0
            for l < LinesPerBlock {
                lm := GetLineMarkIn(local_descs, local_sides, block_idx, l)
                if lm != 0 {
                    _ = SetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, l, lm)
                }
                l = l +% 1
            }
        }
        if !TableStoreDescFieldsAtomic(&self.descs, block_idx, next) {
            g.Unlock()
            return false
        }
        // release; pairs with acquire LoadState/LoadStateFlags/TableReadDescAtomic so readers observe ChunkSideMeta and all BlockDesc fields
        ok := TableStoreState(&self.descs, block_idx, next.state)
        g.Unlock()
        return ok
    }
    if next.state == BlockStateFree && TableLoadState(&self.descs, block_idx) != BlockStateFree {
        // release; publish Free state before clearing descriptor fields and side bitmaps so lock-free readers stop treating it as shared
        _ = TableStoreState(&self.descs, block_idx, BlockStateFree)
        _ = TableStoreDescFieldsAtomic(&self.descs, block_idx, FreeBlockDesc)
        _ = ClearAllStartBitsIn(&self.descs, &self.chunk_sides, block_idx)
        _ = ClearMarkBitmapIn(&self.descs, &self.chunk_sides, block_idx)
        var l: u32 = 0
        for l < LinesPerBlock {
            _ = SetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, l, 0)
            l = l +% 1
        }
    }
    g.Unlock()
    return true
}

ClusterBlockMeta.SetFreeLinesLocked(&self, block_idx: u32, free_lines: u16): bool {
    var g := self.grow_lock.Lock()
    if block_idx >= self.descs.CommittedLen() || TableLoadState(&self.descs, block_idx) == BlockStateFree {
        g.Unlock()
        return false
    }
    ok := TableStoreFreeLines(&self.descs, block_idx, free_lines)
    g.Unlock()
    return ok
}

ClusterBlockMeta.SetSweepEpochLocked(&self, block_idx: u32, epoch: u8): bool {
    var g := self.grow_lock.Lock()
    if block_idx >= self.descs.CommittedLen() || TableLoadState(&self.descs, block_idx) == BlockStateFree {
        g.Unlock()
        return false
    }
    ok := TableStoreSweepEpoch(&self.descs, block_idx, epoch)
    g.Unlock()
    return ok
}

BlockTable.SharedMetaFor(&self, block_idx: u32): ?&ClusterBlockMeta from self {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return none
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) != BlockStateFree {
            return some(cm)
        }
    }
    return none
}

/// Commits descriptor entries and the 36-page chunk side-metadata run (line marks, mark bitmap, start bitmap)
/// for 4 MiB chunk `chunk_idx`. Idempotent if already committed.
export BlockTable.EnsureChunkMeta(mut self, pool: &TrustedPool, chunk_idx: u32): vm.Error!void {
    try EnsureChunkMetaIn(&self.descs, &self.chunk_sides, pool, chunk_idx)
}

/// Reads the 64-byte descriptor for `block_idx` atomically from ClusterBlockMeta for shared/cluster-committed
/// blocks, or from agent-local storage for private/non-cluster blocks (IM3, SX8).
export BlockTable.GetDesc(&self, block_idx: u32): BlockDesc {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableGetDesc(&self.descs, block_idx)
    }
    if cm := self.cluster_pub {
        if block_idx < cm.descs.CommittedLen() {
            return TableReadDescAtomic(&cm.descs, block_idx)
        }
    }
    return TableGetDesc(&self.descs, block_idx)
}

/// Reads the 64-byte descriptor for the block containing `cage_idx` (`cage_idx >> 12`).
export BlockTable.GetDescForIndex(&self, cage_idx: u32): BlockDesc {
    return self.GetDesc(cage_idx >> 12)
}

/// Writes `desc` at `block_idx` if within committed descriptor bounds; returns false if out of range.
export BlockTable.SetDesc(mut self, block_idx: u32, desc: BlockDesc): bool {
    if !IsValidBlockState(desc.state) || block_idx >= self.CommittedLen() {
        return false
    }
    if IsSharedBlockState(desc.state) || desc.state == BlockStateFree {
        if cm := self.cluster_pub {
            if !cm.MirrorDescriptor(&self.descs, &self.chunk_sides, block_idx, desc) {
                return false
            }
        }
    }
    if block_idx < self.descs.CommittedLen() {
        return self.descs.Set(block_idx, desc)
    }
    return true
}

/// Transitions `block_idx` from its current state to `new_state`, enforcing IM2's valid transitions (HV4).
/// Returns false without mutating the descriptor if the transition or owner invariant is invalid.
export BlockTable.TryTransitionState(
    mut self,
    block_idx: u32,
    new_state: u8,
    new_owner: u32,
    new_flags: u8,
): bool {
    local_committed := self.descs.CommittedLen()
    if block_idx >= self.CommittedLen() {
        return false
    }
    local_s := TableLoadState(&self.descs, block_idx)
    var cur := FreeBlockDesc
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        if block_idx >= local_committed {
            return false
        }
        cur = TableGetDesc(&self.descs, block_idx)
    } else if cm := self.cluster_pub {
        if block_idx < cm.descs.CommittedLen() {
            cur = TableReadDescAtomic(&cm.descs, block_idx)
        } else if block_idx < local_committed {
            cur = TableGetDesc(&self.descs, block_idx)
        } else {
            return false
        }
    } else {
        cur = TableGetDesc(&self.descs, block_idx)
    }
    if !IsValidBlockTransition(cur.state, new_state) {
        return false
    }
    needs_owner := new_state == BlockStateNursery || new_state == BlockStateOldPrivate || new_state == BlockStateMixed
    if needs_owner && new_owner == 0 {
        return false
    }
    if !needs_owner && new_owner != 0 {
        return false
    }
    if cur.owner != 0 && needs_owner && cur.owner != new_owner {
        return false
    }
    var next := cur
    next.state = new_state
    next.owner = new_owner
    next.flags = new_flags
    if new_state == BlockStateFree {
        next.live_bytes = 0
        next.free_lines = 128
        next.pinned_count = 0
        next.large_runs = [0; 8]
    }
    if cm := self.cluster_pub {
        if IsSharedBlockState(new_state) || IsSharedBlockState(cur.state) {
            if !cm.MirrorDescriptor(&self.descs, &self.chunk_sides, block_idx, next) {
                return false
            }
        }
    }
    if block_idx < local_committed {
        if cur.state == BlockStateFree && (new_state == BlockStateNursery || new_state == BlockStateOldPrivate) && local_s != BlockStateFree {
            _ = ClearAllStartBitsIn(&self.descs, &self.chunk_sides, block_idx)
            _ = ClearMarkBitmapIn(&self.descs, &self.chunk_sides, block_idx)
            var l: u32 = 0
            for l < LinesPerBlock {
                _ = SetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, l, 0)
                l = l +% 1
            }
        }
        return self.descs.Set(block_idx, next)
    }
    return new_state == BlockStateFree || IsSharedBlockState(new_state)
}

/// Updates `free_lines` on `block_idx`'s descriptor (IM3, IM6).
export BlockTable.SetFreeLines(mut self, block_idx: u32, free_lines: u16): bool {
    if free_lines > 128 {
        return false
    }
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s != BlockStateNursery && local_s != BlockStateOldPrivate {
        if cm := self.cluster_pub {
            if cm.LoadState(block_idx) == BlockStateFree {
                return false
            }
            cm_ok := cm.SetFreeLinesLocked(block_idx, free_lines)
            if local_s != BlockStateFree {
                var cur := FreeBlockDesc
                cur = TableGetDesc(&self.descs, block_idx)
                cur.free_lines = free_lines
                _ = self.descs.Set(block_idx, cur)
            }
            return cm_ok
        }
    }
    if block_idx >= self.descs.CommittedLen() {
        return false
    }
    var cur := FreeBlockDesc
    cur = TableGetDesc(&self.descs, block_idx)
    cur.free_lines = free_lines
    return self.descs.Set(block_idx, cur)
}

/// Updates `sweep_epoch` on `block_idx`'s descriptor (IM3, IM6).
export BlockTable.SetSweepEpoch(mut self, block_idx: u32, epoch: u8): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s != BlockStateNursery && local_s != BlockStateOldPrivate {
        if cm := self.cluster_pub {
            if cm.LoadState(block_idx) == BlockStateFree {
                return false
            }
            cm_ok := cm.SetSweepEpochLocked(block_idx, epoch)
            if local_s != BlockStateFree {
                var cur := FreeBlockDesc
                cur = TableGetDesc(&self.descs, block_idx)
                cur.sweep_epoch = epoch
                _ = self.descs.Set(block_idx, cur)
            }
            return cm_ok
        }
    }
    if block_idx >= self.descs.CommittedLen() {
        return false
    }
    var cur := FreeBlockDesc
    cur = TableGetDesc(&self.descs, block_idx)
    cur.sweep_epoch = epoch
    return self.descs.Set(block_idx, cur)
}

/// Releases all committed chunk side-metadata PageRuns back to `pool` and releases both TrustedTables.
export BlockTable.Release(self, pool: &TrustedPool) {
    BlockTable(descs, chunk_sides, cluster_pub, obj_usable_size: _) := self
    _ = cluster_pub
    ReleaseBlockTablePair(pool, descs, chunk_sides)
}
