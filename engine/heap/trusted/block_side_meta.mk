import cage
import oct_platform.vm
import std.atomic

// Per-block side metadata (02-heap.md IM3 to IM5): each block's 1,152 bytes in its chunk's side run, 128 line-mark
// epoch bytes, then the 512-byte mark bitmap and the 512-byte object-start bitmap, one bit per 8-byte granule. Every
// access is atomic at its word or byte width, since markers, the sweeper and other agents touch the same words. The
// `*In` helpers address one table's run through `LocalBlockSideBase`, so they serve an agent's `BlockTable` and the
// cluster's `ClusterBlockMeta` alike; the `BlockTable` methods pick the table through `SharedMetaFor` (the cluster's
// for a shared block) and also write a shared block's bits into the agent's own table while that table's descriptor
// for the block is not Free.

LocalBlockSideBase(
    descs: &vm.TrustedTable[BlockDesc],
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    block_idx: u32,
): u64 {
    if block_idx >= descs.CommittedLen() {
        return 0
    }
    chunk_idx := block_idx >> 7
    entry := chunk_sides.ExactEntryAddr(chunk_idx) else {
        return 0
    }
    // The entry's first word, not the 40-byte entry. EnsureChunkMetaIn sets it before any block of the
    // chunk is placed, and a caller reaches here only for a block it read as placed (relaxed suffices; as Get's read).
    bitmaps_base := RawAtomicU64(entry).Load(atomic.Relaxed)
    if bitmaps_base == 0 {
        return 0
    }
    in_chunk := u64(block_idx & (BlocksPerChunk -% 1))
    return bitmaps_base +% (in_chunk *% BlockSideMetaBytes)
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

const BlockChunkShift: u32 = 7
const BitmapWordShift: u32 = 6
const BitmapBitMask: u32 = 63
const BitmapWordBytes: u64 = 8

HasStartBitForBlockIn(
    chunk_sides: &vm.TrustedTable[ChunkSideMeta],
    cage_idx: u32,
    block_idx: u32,
): bool {
    entry := chunk_sides.ExactEntryAddr(block_idx >> BlockChunkShift) else {
        return false
    }
    // relaxed; EnsureChunkMetaIn sets bitmaps_base before any block of the chunk is placed
    bitmaps_base := RawAtomicU64(entry).Load(atomic.Relaxed)
    if bitmaps_base == 0 {
        return false
    }
    in_chunk := u64(block_idx & (BlocksPerChunk -% 1))
    base := bitmaps_base +% (in_chunk *% BlockSideMetaBytes)
    gran := cage_idx & (GranulesPerBlock -% 1)
    word_idx := u64(gran >> BitmapWordShift)
    bit_mask := u64(1) << (gran & BitmapBitMask)
    addr := base +% OffSideStartBitmap +% (word_idx *% BitmapWordBytes)
    // acquire; pairs with release FetchOr in OrBitmapWordIn across agents/collector (IM4)
    return (RawAtomicU64(addr).Load(atomic.Acquire) & bit_mask) != 0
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
