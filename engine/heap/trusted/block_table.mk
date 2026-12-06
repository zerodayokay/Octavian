// Why: every 32 KiB object-cage block and 4 MiB chunk needs trusted-space descriptors, start/mark bitmaps, line marks, and guarded cell accessors.
// What: BlockDesc, ClusterBlockMeta, BlockTable, state/flag/geometry constants, and cell/bitmap/transition methods.
// How: pairs a power-of-two masked BlockDesc table with a 36-page per-chunk side-metadata table committed on demand, shares Public/Mixed/Image metadata lock-free via ClusterBlockMeta, and enforces HV4 checks on guarded cell operations.

import cage
import oct_base.bits
import oct_platform.vm
import std.atomic
import std.build
import std.mem
import word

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
    run: PageRun
    bitmaps_base: u64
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
}

/// Reserves and initializes a BlockTable with power-of-two `max_blocks` and `init_blocks` (IM3, SX8).
export BlockTable.New(max_blocks: u32, init_blocks: u32): vm.Error!BlockTable {
    (descs, chunk_sides) := try CreateBlockTablePair(max_blocks, init_blocks)
    return BlockTable(descs: descs, chunk_sides: chunk_sides, cluster_pub: none)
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
    return BlockTable(descs: descs, chunk_sides: chunk_sides, cluster_pub: some(cm))
}

/// Reserves and initializes a full-capacity `BlockTable` attached to cluster-shared `cm`.
export BlockTable.NewDefaultWithCluster(cm: &ClusterBlockMeta): vm.Error!BlockTable from cm {
    return try BlockTable.NewWithCluster(DefaultMaxBlocks, DefaultInitBlocks, cm)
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
    for descs.CommittedLen() < needed_blocks {
        _ = try descs.Grow(FreeBlockDesc)
    }
    for chunk_sides.CommittedLen() <= chunk_idx {
        _ = try chunk_sides.Grow(EmptyChunkSideMeta)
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

LocalBlockSideBase(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
): u64 {
    if block_idx >= descs.CommittedLen() {
        return 0
    }
    chunk_idx := block_idx >> 7
    if chunk_idx >= chunk_sides.CommittedLen() {
        return 0
    }
    cs := chunk_sides.Get(chunk_idx)
    if cs.bitmaps_base == 0 {
        return 0
    }
    in_chunk := u64(block_idx & (BlocksPerChunk -% 1))
    return cs.bitmaps_base +% (in_chunk *% BlockSideMetaBytes)
}

const OffSideMarkBitmap: u64 = 128
const OffSideStartBitmap: u64 = 640

LoadBitmapWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    bitmap_off: u64,
    w: u32,
): u64 {
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 || w >= BitmapWordsPerBlock {
        return 0
    }
    addr := base +% bitmap_off +% (u64(w) *% 8)
    // acquire; pairs with release FetchOr in OrBitmapWordIn and MarkGranuleAtomicIn across agents/collector (IM3, IM4)
    return RawAtomicU64(addr).Load(atomic.Acquire)
}

OrBitmapWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    bitmap_off: u64,
    w: u32,
    mask: u64,
): bool {
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 || w >= BitmapWordsPerBlock {
        return false
    }
    addr := base +% bitmap_off +% (u64(w) *% 8)
    // release; pairs with the acquire in LoadBitmapWordIn
    _ = RawAtomicU64(addr).FetchOr(mask, atomic.Release)
    return true
}

HasStartBitIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    cage_idx: u32,
): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    block_idx := cage_idx >> 12
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u32(gran >> 6)
    bit_mask := u64(1) << (gran & 63)
    return (LoadBitmapWordIn(descs, chunk_sides, block_idx, OffSideStartBitmap, word_idx) & bit_mask) != 0
}

StartBitsWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    w: u32,
): u64 {
    return LoadBitmapWordIn(descs, chunk_sides, block_idx, OffSideStartBitmap, w)
}

OrStartBitsWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    w: u32,
    mask: u64,
): bool {
    return OrBitmapWordIn(descs, chunk_sides, block_idx, OffSideStartBitmap, w, mask)
}

MarkBitsWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    w: u32,
): u64 {
    return LoadBitmapWordIn(descs, chunk_sides, block_idx, OffSideMarkBitmap, w)
}

OrMarkBitsWordIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    w: u32,
    mask: u64,
): bool {
    return OrBitmapWordIn(descs, chunk_sides, block_idx, OffSideMarkBitmap, w, mask)
}

ClearStartBitIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    cage_idx: u32,
): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    block_idx := cage_idx >> 12
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return false
    }
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u64(gran >> 6)
    clear_mask := 0xFFFF_FFFF_FFFF_FFFF ^ (u64(1) << (gran & 63))
    addr := base +% 640 +% (word_idx *% 8)
    // relaxed; clears start bit on sweep (IM4)
    _ = RawAtomicU64(addr).FetchAnd(clear_mask, atomic.Relaxed)
    return true
}

ClearLineStartBitsIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    line_idx: u32,
): bool {
    if line_idx >= LinesPerBlock {
        return false
    }
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return false
    }
    // 32 granules per line -> half of one 64-bit word (even line = low 32 bits, odd line = high 32 bits).
    word_idx := u64(line_idx >> 1)
    hi_mask: u64 = 0xFFFF_FFFF_0000_0000
    lo_mask: u64 = 0x0000_0000_FFFF_FFFF
    clear_mask := if (line_idx & 1) == 0 { hi_mask } else { lo_mask }
    addr := base +% 640 +% (word_idx *% 8)
    // relaxed; sweeper clears start bits on reclaimed line (IM4)
    _ = RawAtomicU64(addr).FetchAnd(clear_mask, atomic.Relaxed)
    return true
}

ClearBitmapIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    bitmap_off: u64,
): bool {
    if bitmap_off != OffSideMarkBitmap && bitmap_off != OffSideStartBitmap {
        return false
    }
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return false
    }
    RawZeroAtomicU64Words(base +% bitmap_off, Cast[int](BitmapWordsPerBlock))
    return true
}

ClearAllStartBitsIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
): bool {
    return ClearBitmapIn(descs, chunk_sides, block_idx, OffSideStartBitmap)
}

MarkGranuleAtomicIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    cage_idx: u32,
): (ok: bool, newly_marked: bool) {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return (ok: false, newly_marked: false)
    }
    block_idx := cage_idx >> 12
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return (ok: false, newly_marked: false)
    }
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u64(gran >> 6)
    bit_mask := u64(1) << (gran & 63)
    addr := base +% 128 +% (word_idx *% 8)
    // acq_rel; pairs with concurrent markers and final-pause drain checks (IM3, OS2)
    old := RawAtomicU64(addr).FetchOr(bit_mask, atomic.AcqRel)
    return (ok: true, newly_marked: (old & bit_mask) == 0)
}

HasMarkBitIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    cage_idx: u32,
): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    block_idx := cage_idx >> 12
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u32(gran >> 6)
    bit_mask := u64(1) << (gran & 63)
    return (LoadBitmapWordIn(descs, chunk_sides, block_idx, OffSideMarkBitmap, word_idx) & bit_mask) != 0
}

ClearMarkBitmapIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
): bool {
    return ClearBitmapIn(descs, chunk_sides, block_idx, OffSideMarkBitmap)
}

SetLineMarkIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    line_idx: u32,
    epoch: u8,
): bool {
    if line_idx >= LinesPerBlock {
        return false
    }
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return false
    }
    addr := base +% u64(line_idx)
    // relaxed; single byte store for line-mark epoch (IM3, IM5)
    RawAtomicU8(addr).Store(epoch, atomic.Relaxed)
    return true
}

GetLineMarkIn(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
    line_idx: u32,
): u8 {
    if line_idx >= LinesPerBlock {
        return 0
    }
    base := LocalBlockSideBase(descs, chunk_sides, block_idx)
    if base == 0 {
        return 0
    }
    addr := base +% u64(line_idx)
    // relaxed; single byte load for line-mark epoch (IM3, IM6)
    return RawAtomicU8(addr).Load(atomic.Relaxed)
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
        return self.descs.Get(block_idx)
    }
    if cm := self.cluster_pub {
        if block_idx < cm.descs.CommittedLen() {
            return TableReadDescAtomic(&cm.descs, block_idx)
        }
    }
    return self.descs.Get(block_idx)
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
        cur = self.descs.Get(block_idx)
    } else if cm := self.cluster_pub {
        if block_idx < cm.descs.CommittedLen() {
            cur = TableReadDescAtomic(&cm.descs, block_idx)
        } else if block_idx < local_committed {
            cur = self.descs.Get(block_idx)
        } else {
            return false
        }
    } else {
        cur = self.descs.Get(block_idx)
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
                var cur := self.descs.Get(block_idx)
                cur.free_lines = free_lines
                _ = self.descs.Set(block_idx, cur)
            }
            return cm_ok
        }
    }
    if block_idx >= self.descs.CommittedLen() {
        return false
    }
    var cur := self.descs.Get(block_idx)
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
                var cur := self.descs.Get(block_idx)
                cur.sweep_epoch = epoch
                _ = self.descs.Set(block_idx, cur)
            }
            return cm_ok
        }
    }
    if block_idx >= self.descs.CommittedLen() {
        return false
    }
    var cur := self.descs.Get(block_idx)
    cur.sweep_epoch = epoch
    return self.descs.Set(block_idx, cur)
}

BlockTable.BlockSideBase(&self, block_idx: u32): u64 {
    if cm := self.SharedMetaFor(block_idx) {
        return LocalBlockSideBase(&cm.descs, &cm.chunk_sides, block_idx)
    }
    return LocalBlockSideBase(&self.descs, &self.chunk_sides, block_idx)
}

/// Returns true iff `cage_idx` has its object-start bit set in its block's IM4 start bitmap.
export BlockTable.HasStartBit(&self, cage_idx: u32): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    if cm := self.SharedMetaFor(cage_idx >> 12) {
        return HasStartBitIn(&cm.descs, &cm.chunk_sides, cage_idx)
    }
    return HasStartBitIn(&self.descs, &self.chunk_sides, cage_idx)
}

/// Returns word `w` (0..63) of `block_idx`'s IM4 start bitmap, whose bit `i` is granule `64 * w + i` of the block; 0
/// when the block's side metadata is not committed. A walk reads 64 starts per call and skips empty words (HV1).
export BlockTable.StartBitsWord(&self, block_idx: u32, w: u32): u64 {
    if cm := self.SharedMetaFor(block_idx) {
        return StartBitsWordIn(&cm.descs, &cm.chunk_sides, block_idx, w)
    }
    return StartBitsWordIn(&self.descs, &self.chunk_sides, block_idx, w)
}

/// Sets the IM4 object-start bit for `cage_idx` (must be called on cell placement in old/mixed/public/image blocks).
export BlockTable.SetStartBit(&self, cage_idx: u32): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    block_idx := cage_idx >> 12
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u32(gran >> 6)
    bit_mask := u64(1) << (gran & 63)
    if cm := self.SharedMetaFor(block_idx) {
        ok := OrStartBitsWordIn(&cm.descs, &cm.chunk_sides, block_idx, word_idx, bit_mask)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = OrStartBitsWordIn(&self.descs, &self.chunk_sides, block_idx, word_idx, bit_mask)
        }
        return ok
    }
    return OrStartBitsWordIn(&self.descs, &self.chunk_sides, block_idx, word_idx, bit_mask)
}

/// Clears the IM4 object-start bit for `cage_idx`.
export BlockTable.ClearStartBit(&self, cage_idx: u32): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    block_idx := cage_idx >> 12
    if cm := self.SharedMetaFor(block_idx) {
        ok := ClearStartBitIn(&cm.descs, &cm.chunk_sides, cage_idx)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = ClearStartBitIn(&self.descs, &self.chunk_sides, cage_idx)
        }
        return ok
    }
    return ClearStartBitIn(&self.descs, &self.chunk_sides, cage_idx)
}

/// Clears all 32 start bits belonging to line `line_idx` (0..127) in `block_idx` (IM4 sweep).
export BlockTable.ClearLineStartBits(&self, block_idx: u32, line_idx: u32): bool {
    if cm := self.SharedMetaFor(block_idx) {
        ok := ClearLineStartBitsIn(&cm.descs, &cm.chunk_sides, block_idx, line_idx)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = ClearLineStartBitsIn(&self.descs, &self.chunk_sides, block_idx, line_idx)
        }
        return ok
    }
    return ClearLineStartBitsIn(&self.descs, &self.chunk_sides, block_idx, line_idx)
}

/// Clears all 512 bytes of `block_idx`'s IM4 object-start bitmap.
export BlockTable.ClearAllStartBits(&self, block_idx: u32): bool {
    if cm := self.SharedMetaFor(block_idx) {
        ok := ClearAllStartBitsIn(&cm.descs, &cm.chunk_sides, block_idx)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = ClearAllStartBitsIn(&self.descs, &self.chunk_sides, block_idx)
        }
        return ok
    }
    return ClearAllStartBitsIn(&self.descs, &self.chunk_sides, block_idx)
}

/// Atomically sets the mark bit for `cage_idx` in its block's 512-byte mark bitmap (IM3).
/// Returns `(ok: true, newly_marked: true)` if this call transitioned the bit from 0 to 1.
export BlockTable.MarkGranuleAtomic(&self, cage_idx: u32): (ok: bool, newly_marked: bool) {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return (ok: false, newly_marked: false)
    }
    block_idx := cage_idx >> 12
    if cm := self.SharedMetaFor(block_idx) {
        res := MarkGranuleAtomicIn(&cm.descs, &cm.chunk_sides, cage_idx)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = MarkGranuleAtomicIn(&self.descs, &self.chunk_sides, cage_idx)
        }
        return res
    }
    return MarkGranuleAtomicIn(&self.descs, &self.chunk_sides, cage_idx)
}

/// Returns true iff `cage_idx`'s mark bit is set in its block's mark bitmap (IM3).
export BlockTable.HasMarkBit(&self, cage_idx: u32): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    if cm := self.SharedMetaFor(cage_idx >> 12) {
        return HasMarkBitIn(&cm.descs, &cm.chunk_sides, cage_idx)
    }
    return HasMarkBitIn(&self.descs, &self.chunk_sides, cage_idx)
}

/// Clears all 512 bytes of `block_idx`'s mark bitmap at the start of a collection cycle (IM3).
export BlockTable.ClearMarkBitmap(&self, block_idx: u32): bool {
    if cm := self.SharedMetaFor(block_idx) {
        ok := ClearMarkBitmapIn(&cm.descs, &cm.chunk_sides, block_idx)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = ClearMarkBitmapIn(&self.descs, &self.chunk_sides, block_idx)
        }
        return ok
    }
    return ClearMarkBitmapIn(&self.descs, &self.chunk_sides, block_idx)
}

/// Stores `epoch` into line-mark byte `line_idx` (0..127) of `block_idx` (IM3, IM5).
export BlockTable.SetLineMark(&self, block_idx: u32, line_idx: u32, epoch: u8): bool {
    if cm := self.SharedMetaFor(block_idx) {
        ok := SetLineMarkIn(&cm.descs, &cm.chunk_sides, block_idx, line_idx, epoch)
        if TableLoadState(&self.descs, block_idx) != BlockStateFree {
            _ = SetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, line_idx, epoch)
        }
        return ok
    }
    return SetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, line_idx, epoch)
}

/// Marks all Immix lines overlapped by a cell at `cage_idx` of `cell_size` bytes with `epoch` (IM5, OS7).
/// Cells <= 256 bytes mark only their first line per Immix conservative line marking (IM5).
export BlockTable.MarkCellLines(&self, cage_idx: u32, cell_size: u64, epoch: u8): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) || cell_size < cage.CellHeaderBytes {
        return false
    }
    block_idx := cage_idx >> 12
    gran := cage_idx & (GranulesPerBlock -% 1)
    first_line := gran >> 5
    if cell_size <= LineBytes {
        return self.SetLineMark(block_idx, first_line, epoch)
    }
    end_gran := u64(gran) +% ((cell_size +% 7) >> 3) -% 1
    var last_line_u64 := end_gran >> 5
    if last_line_u64 >= u64(LinesPerBlock) {
        last_line_u64 = u64(LinesPerBlock -% 1)
    }
    var line := first_line
    for u64(line) <= last_line_u64 {
        if !self.SetLineMark(block_idx, line, epoch) {
            return false
        }
        line = line +% 1
    }
    return true
}

/// Reads the line-mark epoch byte for `line_idx` (0..127) in `block_idx` (IM3, IM6).
export BlockTable.GetLineMark(&self, block_idx: u32, line_idx: u32): u8 {
    if cm := self.SharedMetaFor(block_idx) {
        return GetLineMarkIn(&cm.descs, &cm.chunk_sides, block_idx, line_idx)
    }
    return GetLineMarkIn(&self.descs, &self.chunk_sides, block_idx, line_idx)
}

/// Validates a cell access against `BlockTable` (a committed non-Free block descriptor, IM4 object-start bit for
/// old/mixed/public/image blocks, usable cage bounds, field alignment, and cell_size bounds; HV4, C8, CS20).
export BlockTable.CheckCellAccess(
    &self,
    cage_idx: u32,
    offset: u64,
    width: u64,
    cell_size: u64,
): cage.Hv4Status {
    if cage_idx == 0 {
        return cage.Hv4Status.BadIndex
    }
    byte_start := bits.CageOffset(cage_idx)
    if byte_start < cage.NullRegionSize || byte_start >= cage.UsableCageSize {
        return cage.Hv4Status.BadIndex
    }
    if cell_size < cage.CellHeaderBytes || (cell_size & 7) != 0 || cell_size > (cage.UsableCageSize -% byte_start) {
        return cage.Hv4Status.BadIndex
    }
    // The state byte in place, not the 64-byte entry: this runs on every guarded cell access. A block past the
    // committed descriptors reads free, never as the block its masked index aliases (a nursery block's would skip the
    // start-bit test and pass an uncommitted cell).
    state := self.LoadState(cage_idx >> 12)
    if state == BlockStateFree {
        return cage.Hv4Status.BadIndex
    }
    if state != BlockStateNursery && !self.HasStartBit(cage_idx) {
        return cage.Hv4Status.BadIndex
    }
    valid_width := width == 1 || width == 2 || width == 4 || width == 8
    if !valid_width || offset > cell_size || width > (cell_size -% offset) {
        return cage.Hv4Status.BadOffset
    }
    if (offset & (width -% 1)) != 0 {
        return cage.Hv4Status.BadAlignment
    }
    return cage.Hv4Status.Ok
}

BlockCellFieldAddr(
    bt: &BlockTable,
    c: &cage.Cage,
    idx: u32,
    offset: u64,
    width: u64,
    cell_size: u64,
): ?uint {
    st := bt.CheckCellAccess(idx, offset, width, cell_size)
    if st != cage.Hv4Status.Ok {
        if build.Profile != build.ProfileKind.Release {
            // INVARIANT HV4: every BlockTable-guarded cell access in non-Release builds targets a valid cell start and aligned offset inside a live block.
            Assert(st == cage.Hv4Status.Ok)
        }
        return none
    }
    return some(Trunc[uint](c.DecodeOffset(idx, offset)))
}

InitWord0At(addr: uint, shape_id: u32, aux8: u8, gc: u8, aux16: u16) {
    base := u64(addr)
    RawWrite[u32](base +% cage.OffShapeId, shape_id)
    RawWrite[u8](base +% cage.OffAux8, aux8)
    RawWrite[u8](base +% cage.OffGc, gc)
    RawWrite[u16](base +% cage.OffAux16, aux16)
}

InitWord1At(addr: uint, elements: u32, overflow: u32) {
    base := u64(addr)
    RawWrite[u32](base, elements)
    RawWrite[u32](base +% 4, overflow)
}

/// Initializes words 0 and optionally 1 of a fresh unpublished cell BEFORE setting its IM4 start bit, so
/// concurrent `StartBitsWord` (`Acquire`) + `SetStartBit` (`Release`) readers never observe a zero header.
export BlockTable.PlaceCellWords(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
    write_word1: bool,
    elements: u32,
    overflow: u32,
): bool {
    if idx == 0 {
        return false
    }
    byte_start := bits.CageOffset(idx)
    if byte_start < cage.NullRegionSize || byte_start >= cage.UsableCageSize {
        return false
    }
    need := if write_word1 { cage.ObjectHeaderBytes } else { cage.CellHeaderBytes }
    if cell_size < need || (cell_size & 7) != 0 || cell_size > (cage.UsableCageSize -% byte_start) {
        return false
    }
    if self.LoadState(idx >> 12) == BlockStateFree {
        return false
    }
    addr := Trunc[uint](c.DecodeOffset(idx, 0))
    InitWord0At(addr, shape_id, aux8, gc, aux16)
    if write_word1 {
        InitWord1At(addr +% Trunc[uint](cage.CellHeaderBytes), elements, overflow)
    }
    return true
}

/// Initializes word 0 of a newly placed cell in any live block (old, pinned, public, large, or nursery)
/// at exact field widths without touching word 0 with an 8-byte store (O2, AL4, AL6, HV4).
export BlockTable.CellInitWord0(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, cage.CellHeaderBytes, cell_size) else {
        return false
    }
    InitWord0At(addr, shape_id, aux8, gc, aux16)
    return true
}

/// Initializes word 1 (elements at +8, overflow at +12) at 4-byte widths in any live block.
export BlockTable.CellInitWord1(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    elements: u32,
    overflow: u32,
): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffElements, 8, cell_size) else {
        return false
    }
    InitWord1At(addr, elements, overflow)
    return true
}

LoadAtomicU32Relaxed(addr: uint): u32 {
    // relaxed; concurrent-marker-safe 4-byte cell load
    return RawAtomicU32(u64(addr)).Load(atomic.Relaxed)
}

StoreAtomicU32(addr: uint, val: u32, release: bool) {
    p := RawAtomicU32(u64(addr))
    if release {
        // release; pairs with acquire loads in markers/readers (O2, OS5)
        p.Store(val, atomic.Release)
    } else {
        // relaxed; concurrent-marker-safe 4-byte ref32 store
        p.Store(val, atomic.Relaxed)
    }
}

/// Reads word 0 shape_id (bytes 0..3) with a 4-byte relaxed atomic load in any live block (O2, HV4).
export BlockTable.CellLoadShapeId(&self, c: &cage.Cage, idx: u32, cell_size: u64): u32 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, 4, cell_size) else {
        return 0
    }
    return LoadAtomicU32Relaxed(addr)
}

/// Writes word 0 shape_id (bytes 0..3) with a 4-byte release atomic store in any live block (O2, OS5, HV4).
export BlockTable.CellStoreShapeId(&self, c: &cage.Cage, idx: u32, cell_size: u64, shape_id: u32): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, 4, cell_size) else {
        return false
    }
    StoreAtomicU32(addr, shape_id, true)
    return true
}

/// Reads word 0 gc byte (byte 5) with a 1-byte acquire atomic load in any live block (O2, O3, HV4).
export BlockTable.CellLoadGc(&self, c: &cage.Cage, idx: u32, cell_size: u64): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // acquire; pairs with release FetchOr on gc byte (O2, O3, O6)
    return RawAtomicU8(u64(addr)).Load(atomic.Acquire)
}

/// Sets bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-or in any live block (O2, O3, HV4).
export BlockTable.CellFetchOrGc(&self, c: &cage.Cage, idx: u32, cell_size: u64, flag_bits: u8): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // relaxed; 1-byte atomic bit set on gc byte (O2, O3)
    return RawAtomicU8(u64(addr)).FetchOr(flag_bits, atomic.Relaxed)
}

/// Clears bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-and in any live block (O2, O3, HV4).
export BlockTable.CellFetchAndGc(&self, c: &cage.Cage, idx: u32, cell_size: u64, mask: u8): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // relaxed; 1-byte atomic bit clear on gc byte (O2, O3)
    return RawAtomicU8(u64(addr)).FetchAnd(mask, atomic.Relaxed)
}

/// Reads a 4-byte ref32 field at `field_off >= 8` with a relaxed atomic load in any live block.
export BlockTable.CellLoadRef32(&self, c: &cage.Cage, idx: u32, cell_size: u64, field_off: u64): u32 {
    if field_off < cage.CellHeaderBytes {
        return 0
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return 0
    }
    return LoadAtomicU32Relaxed(addr)
}

/// Writes a 4-byte ref32 field at `field_off >= 8` with a relaxed atomic store in any live block.
export BlockTable.CellStoreRef32(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    ref_idx: u32,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return false
    }
    StoreAtomicU32(addr, ref_idx, false)
    return true
}

/// Compare-and-swaps word 0's `hash16` (bytes 6..7) at 2-byte width in any live block: O5's once-only publication
/// of an identity hash's low 16 bits from 0 (O2, HV4). A field that already differs from `expected` is only loaded:
/// no locked write to a line other agents read, and none at all to a read-only image page, where even a
/// failing compare-and-swap writes and so faults.
export BlockTable.CellCasAux16(&self, c: &cage.Cage, idx: u32, cell_size: u64, expected: u16, desired: u16): (ok: bool, value: u16) {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffAux16, 2, cell_size) else {
        return (ok: false, value: 0)
    }
    p := RawAtomicU16(u64(addr))
    // relaxed; hash16 is a cache of the full hash, which the overflow word or the pinned-hash table orders (O5)
    cur := p.Load(atomic.Relaxed)
    if cur != expected {
        return (ok: false, value: cur)
    }
    // relaxed/relaxed; as above
    res := p.CompareExchange(expected, desired, atomic.Relaxed, atomic.Relaxed)
    return (ok: res.ok, value: res.value)
}

/// Atomically compares-and-swaps a 4-byte u32 field at `field_off >= 8` in any live block.
export BlockTable.CellCasU32(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    expected: u32,
    desired: u32,
): (ok: bool, value: u32) {
    if field_off < cage.CellHeaderBytes {
        return (ok: false, value: 0)
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return (ok: false, value: 0)
    }
    // acq_rel/acquire; pairs with a racing CellCasU32 on the same word (a loser's acquire reads the
    // winner's hash, cell.PinnedObjectIdentityHash); one-time 4-byte CAS for O5 overflow identity hash
    // publication
    res := RawAtomicU32(u64(addr)).CompareExchange(expected, desired, atomic.AcqRel, atomic.Acquire)
    return (ok: res.ok, value: res.value)
}

/// Initializes an 8-byte Value word at `field_off >= 8` with a plain store before publication (BR4, AL1, V5). Offset 8
/// is the first internal word of a layout without word 1 (O9); an object's word 1 is two `ref32` fields that no caller
/// may pass here, since only the caller knows the layout.
export BlockTable.CellInitValue(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return false
    }
    RawWrite[u64](u64(addr), val)
    return true
}

/// Reads an 8-byte Value word at `field_off >= 8` with a relaxed atomic load in any live block (V5, OS5, HV4).
/// Offset 8 is the first internal word of a layout without word 1 (O9); an object's word 1 is two `ref32` fields and
/// is never read through this 8-byte load.
export BlockTable.CellLoadValue(&self, c: &cage.Cage, idx: u32, cell_size: u64, field_off: u64): word.Value {
    if field_off < cage.CellHeaderBytes {
        return word.Undefined
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return word.Undefined
    }
    // relaxed; tear-free 8-byte value load safe under concurrent marking (V5, OS5)
    return RawAtomicU64(u64(addr)).Load(atomic.Relaxed)
}

/// Writes an 8-byte Value word at `field_off >= 8` with a relaxed atomic store in any live block (V5, OS5, HV4), with
/// `CellInitValue`'s caveat: offset 8 only for a layout without word 1.
export BlockTable.CellStoreValue(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return false
    }
    // relaxed; tear-free 8-byte value store safe under concurrent marking (V5, OS5)
    RawAtomicU64(u64(addr)).Store(val, atomic.Relaxed)
    return true
}

/// Releases all committed chunk side-metadata PageRuns back to `pool` and releases both TrustedTables.
export BlockTable.Release(self, pool: &TrustedPool) {
    BlockTable(descs, chunk_sides, cluster_pub) := self
    _ = cluster_pub
    ReleaseBlockTablePair(pool, descs, chunk_sides)
}
