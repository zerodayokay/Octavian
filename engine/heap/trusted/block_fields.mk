// Why: block descriptor fields written concurrently by barriers, allocators, and collectors must be modified at their exact byte/word widths without clobbering adjacent fields.
// What: BlockTable field-level atomic accessors (LoadState, LoadStateFlags, FetchOrFlags, FetchAndFlags, StoreLargeRun, LoadLargeRun, StoreLiveBytes, AddLiveBytes, IncPinned, DecPinned).
// How: computes the exact committed descriptor address in TrustedTable and issues atomic operations at u8, u16, or u32 width rather than read-modify-writing the 64-byte BlockDesc.

import oct_platform.vm
import std.atomic

// Field-wide atomic accessors on block descriptors. The flags, the large runs, the live
// bytes and the pinned count are written by more than one task (barriers set `dirty` and `rescan`, the collector and
// allocators count), so each is read and written in place at its own width through the descriptor's exact address,
// never by a read-modify-write of the whole 64-byte entry, which would lose a racing writer's field. State and owner
// change only in `TryTransitionState`, by the block's one owner; HV4's cell check and the barriers read the state byte
// in place (`LoadState`, `LoadStateFlags`).

/// The address of descriptor `block_idx`'s field at byte `field`, none past the committed descriptors.
TableDescFieldAddr(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int): ?u64 {
    base := descs.ExactEntryAddr(block_idx) else {
        return none
    }
    return some(base +% Cast[u64](field))
}

/// The byte at `field` (0..BlockDescSize-1) of the committed descriptor at `base`, as an atomic.
TableDescByte(descs: &vm.TrustedTable[BlockDesc], base: u64, field: int): ?&atomic.Atomic[u8] from descs {
    if field < 0 || field >= BlockDescSize {
        return none
    }
    return some(RawRef[vm.TrustedTable[BlockDesc], atomic.Atomic[u8]](descs, base +% Cast[u64](field)))
}

TableByteWord(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int): ?&atomic.Atomic[u8] from descs {
    base := descs.ExactEntryAddr(block_idx) else {
        return none
    }
    return TableDescByte(descs, base, field)
}

TableStoreByte(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, val: u8): bool {
    if bw := TableByteWord(descs, block_idx, field) {
        // release; pairs with the acquire load in TableLoadByte and TableLoadStateFlags
        bw.Store(val, atomic.Release)
        return true
    }
    return false
}

TableLoadByte(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, fallback: u8): u8 {
    if bw := TableByteWord(descs, block_idx, field) {
        // acquire; pairs with the release store in TableStoreByte
        return bw.Load(atomic.Acquire)
    }
    return fallback
}

TableStoreState(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, state: u8): bool {
    return TableStoreByte(descs, block_idx, OffBlockState, state)
}

TableStoreSweepEpoch(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, epoch: u8): bool {
    return TableStoreByte(descs, block_idx, OffBlockSweepEpoch, epoch)
}

/// The flags byte of `block_idx`'s descriptor as an atomic, none past the committed descriptors (IM3).
TableFlagsWord(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): ?&atomic.Atomic[u8] from descs {
    return TableByteWord(descs, block_idx, OffBlockFlags)
}

TableLoadState(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): u8 {
    base := descs.ExactEntryAddr(block_idx) else {
        return BlockStateFree
    }
    // acquire; pairs with the release store in TableStoreState
    return RawAtomicU8(base +% Cast[u64](OffBlockState)).Load(atomic.Acquire)
}

TableLoadStateFlags(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): (state: u8, flags: u8) {
    base := descs.ExactEntryAddr(block_idx) else {
        return (state: BlockStateFree, flags: 0)
    }
    // acquire; pairs with the release stores in TableStoreState and TableFetch*Flags
    state := RawAtomicU8(base +% Cast[u64](OffBlockState)).Load(atomic.Acquire)
    // acquire; pairs with the release stores in TableFetch*Flags
    flags := RawAtomicU8(base +% Cast[u64](OffBlockFlags)).Load(atomic.Acquire)
    return (state: state, flags: flags)
}

TableFetchOrFlags(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, bits: u8): bool {
    if fw := TableFlagsWord(descs, block_idx) {
        // release; pairs with the acquire in LoadStateFlags: a barrier's remembered entry precedes its `dirty` bit (BR3)
        _ = fw.FetchOr(bits, atomic.Release)
        return true
    }
    return false
}

TableFetchAndFlags(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, keep: u8): bool {
    if fw := TableFlagsWord(descs, block_idx) {
        // release; pairs with the acquire in LoadStateFlags, as FetchOrFlags's fetch-or does
        _ = fw.FetchAnd(keep, atomic.Release)
        return true
    }
    return false
}

TableLargeRunWord(descs: &vm.TrustedTable[BlockDesc], cage_idx: u32): ?&atomic.Atomic[u32] from descs {
    if (cage_idx & (GranulesPerPage -% 1)) != 0 {
        return none
    }
    page := Cast[int]((cage_idx >> 9) & (PagesPerBlock -% 1))
    addr := TableDescFieldAddr(descs, cage_idx >> 12, OffBlockLargeRuns + 4 * page) else {
        return none
    }
    return some(RawRef[vm.TrustedTable[BlockDesc], atomic.Atomic[u32]](descs, addr))
}

TableStoreLargeRun(descs: &vm.TrustedTable[BlockDesc], cage_idx: u32, pages: u32): bool {
    if lw := TableLargeRunWord(descs, cage_idx) {
        // release; pairs with the acquire in LoadLargeRun: the run's pages are committed before a walk reads its length
        lw.Store(pages, atomic.Release)
        return true
    }
    return false
}

TableLoadLargeRun(descs: &vm.TrustedTable[BlockDesc], cage_idx: u32): u32 {
    if lw := TableLargeRunWord(descs, cage_idx) {
        // acquire; pairs with the release in StoreLargeRun
        return lw.Load(atomic.Acquire)
    }
    return 0
}

TableU32Word(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int): ?&atomic.Atomic[u32] from descs {
    if field < 0 || field + 4 > BlockDescSize || (field & 3) != 0 {
        return none
    }
    addr := TableDescFieldAddr(descs, block_idx, field) else {
        return none
    }
    return some(RawRef[vm.TrustedTable[BlockDesc], atomic.Atomic[u32]](descs, addr))
}

TableLiveBytesWord(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): ?&atomic.Atomic[u32] from descs {
    return TableU32Word(descs, block_idx, OffBlockLiveBytes)
}

TableStoreLiveBytes(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, live_bytes: u32): bool {
    if lb := TableLiveBytesWord(descs, block_idx) {
        // relaxed; a statistic read by the collector at its pause, which orders it (IM7)
        lb.Store(live_bytes, atomic.Relaxed)
        return true
    }
    return false
}

TableAddLiveBytes(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, n: u32): bool {
    if lb := TableLiveBytesWord(descs, block_idx) {
        // relaxed; as StoreLiveBytes
        _ = lb.FetchAdd(n, atomic.Relaxed)
        return true
    }
    return false
}

TableU16Word(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int): ?&atomic.Atomic[u16] from descs {
    if field < 0 || field + 2 > BlockDescSize || (field & 1) != 0 {
        return none
    }
    addr := TableDescFieldAddr(descs, block_idx, field) else {
        return none
    }
    return some(RawRef[vm.TrustedTable[BlockDesc], atomic.Atomic[u16]](descs, addr))
}

TablePinnedWord(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): ?&atomic.Atomic[u16] from descs {
    return TableU16Word(descs, block_idx, OffBlockPinnedCount)
}

TableStoreFreeLines(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, free_lines: u16): bool {
    if fl := TableU16Word(descs, block_idx, OffBlockFreeLines) {
        // release; pairs with acquire reads of free_lines in TableReadDescAtomic across sweeping/allocation
        fl.Store(free_lines, atomic.Release)
        return true
    }
    return false
}

TableStepPinned(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, up: bool): bool {
    if pw := TablePinnedWord(descs, block_idx) {
        // relaxed; the count is read by the evacuation planner at its pause (OS9)
        var cur := pw.Load(atomic.Relaxed)
        for {
            if (up && cur == 0xFFFF) || (!up && cur == 0) {
                return true
            }
            next := if up { cur +% 1 } else { cur -% 1 }
            // relaxed/relaxed; as above
            res := pw.CompareExchange(cur, next, atomic.Relaxed, atomic.Relaxed)
            if res.ok {
                return true
            }
            cur = res.value
        }
    }
    return false
}

TableStoreU32Field(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, val: u32, is_release: bool): bool {
    if w := TableU32Word(descs, block_idx, field) {
        if is_release {
            // release; pairs with the acquire load in TableLoadU32Field
            w.Store(val, atomic.Release)
        } else {
            // relaxed; statistic read at pauses (IM7)
            w.Store(val, atomic.Relaxed)
        }
        return true
    }
    return false
}

TableLoadU32Field(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, is_acquire: bool): u32 {
    if w := TableU32Word(descs, block_idx, field) {
        if is_acquire {
            // acquire; pairs with the release store in TableStoreU32Field
            return w.Load(atomic.Acquire)
        }
        // relaxed; statistic read at pauses (IM7)
        return w.Load(atomic.Relaxed)
    }
    return 0
}

TableStoreU16Field(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, val: u16, is_release: bool): bool {
    if w := TableU16Word(descs, block_idx, field) {
        if is_release {
            // release; pairs with the acquire load in TableLoadU16Field
            w.Store(val, atomic.Release)
        } else {
            // relaxed; statistic read at pauses (OS9)
            w.Store(val, atomic.Relaxed)
        }
        return true
    }
    return false
}

TableLoadU16Field(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, field: int, is_acquire: bool): u16 {
    if w := TableU16Word(descs, block_idx, field) {
        if is_acquire {
            // acquire; pairs with the release store in TableStoreU16Field
            return w.Load(atomic.Acquire)
        }
        // relaxed; statistic read at pauses (OS9)
        return w.Load(atomic.Relaxed)
    }
    return 0
}

TableStoreDescFieldsAtomic(descs: &vm.TrustedTable[BlockDesc], block_idx: u32, desc: BlockDesc): bool {
    if !TableStoreByte(descs, block_idx, OffBlockFlags, desc.flags) {
        return false
    }
    if !TableStoreByte(descs, block_idx, OffBlockSweepEpoch, desc.sweep_epoch) {
        return false
    }
    if !TableStoreU32Field(descs, block_idx, OffBlockOwner, desc.owner, true) {
        return false
    }
    if !TableStoreU32Field(descs, block_idx, OffBlockLiveBytes, desc.live_bytes, false) {
        return false
    }
    if !TableStoreU16Field(descs, block_idx, OffBlockFreeLines, desc.free_lines, true) {
        return false
    }
    if !TableStoreU16Field(descs, block_idx, OffBlockPinnedCount, desc.pinned_count, false) {
        return false
    }
    var p: int = 0
    for p < Cast[int](PagesPerBlock) {
        if !TableStoreU32Field(descs, block_idx, OffBlockLargeRuns + 4 * p, desc.large_runs[p], true) {
            return false
        }
        p = p + 1
    }
    return true
}

/// Reads a descriptor of a table grown by `GrowZeroed`, where an entry never written reads all zero bytes: that is
/// Free with every field of `FreeBlockDesc` except `free_lines`, which a free block has all of. A Free
/// entry with zero free lines is therefore read as one with all lines free; no path stores zero free lines on a
/// free block, since a block turns Free with all of them free and only sweeping, which skips free blocks, lowers it.
TableGetDesc(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): BlockDesc {
    var d := descs.Get(block_idx)
    if d.state == BlockStateFree && d.free_lines == 0 {
        d.free_lines = FreeBlockDesc.free_lines
    }
    return d
}

TableReadDescAtomic(descs: &vm.TrustedTable[BlockDesc], block_idx: u32): BlockDesc {
    state := TableLoadByte(descs, block_idx, OffBlockState, BlockStateFree)
    if state == BlockStateFree {
        return FreeBlockDesc
    }
    flags := TableLoadByte(descs, block_idx, OffBlockFlags, 0)
    epoch := TableLoadByte(descs, block_idx, OffBlockSweepEpoch, 0)
    owner := TableLoadU32Field(descs, block_idx, OffBlockOwner, true)
    live_bytes := TableLoadU32Field(descs, block_idx, OffBlockLiveBytes, false)
    free_lines := TableLoadU16Field(descs, block_idx, OffBlockFreeLines, true)
    pinned_count := TableLoadU16Field(descs, block_idx, OffBlockPinnedCount, false)
    var runs: [8]u32 = [0; 8]
    var p: int = 0
    for p < Cast[int](PagesPerBlock) {
        runs[p] = TableLoadU32Field(descs, block_idx, OffBlockLargeRuns + 4 * p, true)
        p = p + 1
    }
    return BlockDesc(
        state: state,
        flags: flags,
        sweep_epoch: epoch,
        reserved0: 0,
        owner: owner,
        live_bytes: live_bytes,
        free_lines: free_lines,
        pinned_count: pinned_count,
        large_runs: runs,
        reserved: [0; 2],
    )
}

/// The state byte of `block_idx`'s descriptor, read in place with nothing else of the 64 bytes copied; free past the
/// committed descriptors (IM2), where the masked `GetDesc` would alias another block. What HV4's cell check, the SATB
/// fallback and the barriers read of a cell's own block.
export BlockTable.LoadState(&self, block_idx: u32): u8 {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return local_s
    }
    if cm := self.cluster_pub {
        return TableLoadState(&cm.descs, block_idx)
    }
    return local_s
}

/// The state and flags bytes of `block_idx`'s descriptor, its address formed once and nothing else of the 64 bytes
/// copied: what a barrier reads of a referent. A block past the committed
/// descriptors is free, with no flags (IM2).
export BlockTable.LoadStateFlags(&self, block_idx: u32): (state: u8, flags: u8) {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableLoadStateFlags(&self.descs, block_idx)
    }
    if cm := self.cluster_pub {
        if TableLoadState(&cm.descs, block_idx) == BlockStateFree {
            return (state: BlockStateFree, flags: 0)
        }
        return TableLoadStateFlags(&cm.descs, block_idx)
    }
    return TableLoadStateFlags(&self.descs, block_idx)
}

/// Sets `bits` in `block_idx`'s flags by a 1-byte release fetch-or; false past the committed descriptors (BR3, AL6).
export BlockTable.FetchOrFlags(&self, block_idx: u32, bits: u8): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableFetchOrFlags(&self.descs, block_idx, bits)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableFetchOrFlags(&cm.descs, block_idx, bits)
        if local_s != BlockStateFree {
            _ = TableFetchOrFlags(&self.descs, block_idx, bits)
        }
        return ok
    }
    return TableFetchOrFlags(&self.descs, block_idx, bits)
}

/// Clears the bits of `block_idx`'s flags not in `keep` by a 1-byte release fetch-and; false past the committed
/// descriptors (IM3, OS9).
export BlockTable.FetchAndFlags(&self, block_idx: u32, keep: u8): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableFetchAndFlags(&self.descs, block_idx, keep)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableFetchAndFlags(&cm.descs, block_idx, keep)
        if local_s != BlockStateFree {
            _ = TableFetchAndFlags(&self.descs, block_idx, keep)
        }
        return ok
    }
    return TableFetchAndFlags(&self.descs, block_idx, keep)
}

/// Records the committed run of `pages` 4 KiB pages of the large cell at page start `cage_idx` by a 4-byte release
/// store, 0 to clear it; false when `cage_idx` is no page start or its block is not committed.
export BlockTable.StoreLargeRun(&self, cage_idx: u32, pages: u32): bool {
    block_idx := cage_idx >> 12
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableStoreLargeRun(&self.descs, cage_idx, pages)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableStoreLargeRun(&cm.descs, cage_idx, pages)
        if local_s != BlockStateFree {
            _ = TableStoreLargeRun(&self.descs, cage_idx, pages)
        }
        return ok
    }
    return TableStoreLargeRun(&self.descs, cage_idx, pages)
}

/// The committed run length in pages of the large cell at page start `cage_idx` by a 4-byte acquire load; 0 when no
/// run starts there or its block is not committed (AL6).
export BlockTable.LoadLargeRun(&self, cage_idx: u32): u32 {
    block_idx := cage_idx >> 12
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableLoadLargeRun(&self.descs, cage_idx)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return 0
        }
        return TableLoadLargeRun(&cm.descs, cage_idx)
    }
    return TableLoadLargeRun(&self.descs, cage_idx)
}

/// Stores `block_idx`'s live bytes (IM3, IM7); false past the committed descriptors.
export BlockTable.StoreLiveBytes(&self, block_idx: u32, live_bytes: u32): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableStoreLiveBytes(&self.descs, block_idx, live_bytes)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableStoreLiveBytes(&cm.descs, block_idx, live_bytes)
        if local_s != BlockStateFree {
            _ = TableStoreLiveBytes(&self.descs, block_idx, live_bytes)
        }
        return ok
    }
    return TableStoreLiveBytes(&self.descs, block_idx, live_bytes)
}

/// Adds `n` to `block_idx`'s live bytes, wrapping, by one fetch-add, so racing allocators and markers lose no count
/// (IM3, IM7); false past the committed descriptors.
export BlockTable.AddLiveBytes(&self, block_idx: u32, n: u32): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableAddLiveBytes(&self.descs, block_idx, n)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableAddLiveBytes(&cm.descs, block_idx, n)
        if local_s != BlockStateFree {
            _ = TableAddLiveBytes(&self.descs, block_idx, n)
        }
        return ok
    }
    return TableAddLiveBytes(&self.descs, block_idx, n)
}

/// Increments `block_idx`'s pinned count, saturating at 0xFFFF (OS9); false past the committed descriptors.
export BlockTable.IncPinned(&self, block_idx: u32): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableStepPinned(&self.descs, block_idx, true)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableStepPinned(&cm.descs, block_idx, true)
        if local_s != BlockStateFree {
            _ = TableStepPinned(&self.descs, block_idx, true)
        }
        return ok
    }
    return TableStepPinned(&self.descs, block_idx, true)
}

/// Decrements `block_idx`'s pinned count if nonzero (OS9); false past the committed descriptors.
export BlockTable.DecPinned(&self, block_idx: u32): bool {
    local_s := TableLoadState(&self.descs, block_idx)
    if local_s == BlockStateNursery || local_s == BlockStateOldPrivate {
        return TableStepPinned(&self.descs, block_idx, false)
    }
    if cm := self.cluster_pub {
        if cm.LoadState(block_idx) == BlockStateFree {
            return false
        }
        ok := TableStepPinned(&cm.descs, block_idx, false)
        if local_s != BlockStateFree {
            _ = TableStepPinned(&self.descs, block_idx, false)
        }
        return ok
    }
    return TableStepPinned(&self.descs, block_idx, false)
}
