// Why: ArrayBuffer, SharedArrayBuffer, TypedArray, DataView, and external-string backing metadata must live in trusted space with tear-free concurrent access.
// What: StoreIndex, NoStore, BackingStore, StoreView, BackingStoreTable, field offset constants, and StoreFlag*/StoreClass* constants.
// How: stores 64-byte descriptors in a power-of-two TrustedTable where readers mask indexes and load offset/length atomically at field width, while index 0 remains permanently zeroed for detached buffers.

import oct_platform.vm
import std.atomic
import std.mem

// The backing-store table: one 64-byte entry per ArrayBuffer, SharedArrayBuffer, and external string
// store, in trusted space, so a corrupted cage word can never enlarge a buffer. An ArrayBuffer, its typed
// arrays, and its DataViews hold the entry's index in a raw internal field.
//
// Readers mask the index to the committed power-of-two length (as C12's), so any index reaches a committed entry, and
// read each field in place by one atomic load at its width: the typed-array hot path reads the data-cage offset and
// the byte length, two adjacent words of one cache line, and nothing else. Writers name an exact index, read the entry
// they write by that index (GetExact, never the masked Get), take the table `mut` and serialize under the cluster's
// backing-store lock (the `mut` the data cage's `Stores` holds); every field they write is a field-wide atomic store,
// because a growable shared store's length is read by other agents while it grows (C13).
//
// Index 0 is the empty entry: length 0, offset 0, flags 0, never live, never handed out; only its mark byte changes,
// when the marker marks a cell holding a cleared index. A cleared index (a detached or transferred buffer's
// field) is 0, so every view of it is out of bounds with no separate check. Freed entries hold zero except their
// free-list link and generation, so a stale index reads length 0 too.
//
// A reader's offset and length are two loads, not one snapshot. A legitimate reader never sees them torn: a non-shared
// store's entry changes only on its owner agent's thread, a shared store only grows with its offset fixed, and an entry
// is freed and reused only when no cell names it (XM2, XM4). A forged index can pair one store's offset with another's
// length while another thread rewrites the entry; that reaches other bytes of the data cage or a page that faults to
// status 71, never outside it, since every data access masks or is bounded (C9).

/// An index into the backing-store table: the raw 32-bit word a cell's internal field holds.
export struct StoreIndex {
    export raw: u32
}

/// The empty index: a buffer with no store, or one whose store was detached or transferred away.
export const NoStore: StoreIndex = StoreIndex(raw: 0)

/// Flag bit 0: the entry names a live store (cleared on the free list).
export const StoreFlagLive: u8 = 1 << 0

/// Flag bit 1: the store was detached or transferred away; its length is 0 and it owns no bytes.
export const StoreFlagDetached: u8 = 1 << 1

/// Flag bit 2: a SharedArrayBuffer's store, reference counted by the agents whose objects name it (XM2).
export const StoreFlagShared: u8 = 1 << 2

/// Flag bit 3: a resizable ArrayBuffer's or growable SharedArrayBuffer's store, reserved at its maximum (XM1).
export const StoreFlagResizable: u8 = 1 << 3

/// Flag bit 4: allocated through the host's buffer API and accounted to the host (XM3, XM6).
export const StoreFlagHost: u8 = 1 << 4

/// Flag bit 5: an external string's bytes, not an ArrayBuffer's.
export const StoreFlagString: u8 = 1 << 5

/// The `class` of a store that is a page run of the data cage rather than a size-class slot (XM1).
export const StoreClassPageRun: u8 = 0xFF

/// The `class` of a store that owns no data-cage bytes (length and maximum 0, or detached).
export const StoreClassNone: u8 = 0xFE

/// One backing-store entry, 64 bytes, one cache line (C13). Field order is the hot path's: offset and byte length
/// first. Free entries are zero but for `generation` and `next_free`.
export struct BackingStore {
    /// Offset 0: data-cage offset of the store's first byte (C9: every address is `data_base + (offset & mask)`).
    export offset: u64
    /// Offset 8: current byte length; for a growable shared store, read by other agents while it grows (C13).
    export byte_len: u64
    /// Offset 16: maximum byte length (a fixed store's is its byte length; XM1).
    export max_len: u64
    /// Offset 24: data-cage bytes reserved for the store (a slot's class size, or its page run's pages; XM1).
    export reserved: u64
    /// Offset 32: data-cage bytes committed for the store, the bytes charged to its owner (XM3).
    export committed: u64
    /// Offset 40: the owner agent's slot id; 0 is the cluster (XM2, XM3).
    export owner: u32
    /// Offset 44: incremented each time the entry is freed, so a reused entry differs from the store it named (C13).
    export generation: u32
    /// Offset 48: a shared store's reference count, the agents whose objects name it (XM2).
    export refs: u32
    /// Offset 52: the StoreFlag bits.
    export flags: u8
    /// Offset 53: the size class of a slot (0..), StoreClassPageRun or StoreClassNone (XM1).
    export class: u8
    /// Offset 54: the mark epoch of the last cycle whose marker marked an owner cell of the entry (XM4).
    export mark: u8
    /// Offset 55: reserved.
    export pad0: u8
    /// Offset 56: next free entry while the entry is on the free list, else 0.
    export next_free: u32
    /// Offset 60: reserved.
    export pad1: u32
}

/// The all-zero entry: index 0's, and every entry's before first use.
export const EmptyBackingStore: BackingStore = BackingStore(
    offset: 0,
    byte_len: 0,
    max_len: 0,
    reserved: 0,
    committed: 0,
    owner: 0,
    generation: 0,
    refs: 0,
    flags: 0,
    class: 0,
    mark: 0,
    pad0: 0,
    next_free: 0,
    pad1: 0,
)

/// Byte size of one entry (64).
export const BackingStoreSize: int = SizeOf[BackingStore]()

/// Byte offset of `offset` (0), for generated code inline paths.
export const OffStoreOffset: int = mem.OffsetOf[BackingStore]("offset")

/// Byte offset of `byte_len` (8), for generated code.
export const OffStoreByteLen: int = mem.OffsetOf[BackingStore]("byte_len")

/// Byte offset of `max_len` (16).
export const OffStoreMaxLen: int = mem.OffsetOf[BackingStore]("max_len")

/// Byte offset of `reserved` (24).
export const OffStoreReserved: int = mem.OffsetOf[BackingStore]("reserved")

/// Byte offset of `committed` (32).
export const OffStoreCommitted: int = mem.OffsetOf[BackingStore]("committed")

/// Byte offset of `owner` (40).
export const OffStoreOwner: int = mem.OffsetOf[BackingStore]("owner")

/// Byte offset of `generation` (44).
export const OffStoreGeneration: int = mem.OffsetOf[BackingStore]("generation")

/// Byte offset of `refs` (48).
export const OffStoreRefs: int = mem.OffsetOf[BackingStore]("refs")

/// Byte offset of `flags` (52).
export const OffStoreFlags: int = mem.OffsetOf[BackingStore]("flags")

/// Byte offset of `class` (53).
export const OffStoreClass: int = mem.OffsetOf[BackingStore]("class")

/// Byte offset of `mark` (54).
export const OffStoreMark: int = mem.OffsetOf[BackingStore]("mark")

/// Byte offset of `next_free` (56).
export const OffStoreNextFree: int = mem.OffsetOf[BackingStore]("next_free")

/// Default maximum entries (2^20, 64 MiB of reservation; a target).
export const DefaultMaxStores: u32 = 1_048_576

/// Default initially committed entries (one 64 KiB granule's worth).
export const DefaultInitStores: u32 = 1024

/// The data-cage offset and byte length of a store, the two words a typed-array access reads.
export struct StoreView {
    export offset: u64
    export byte_len: u64
}

/// The cluster's backing-store table (C13). Readers share it by `&`; writers hold it `mut` under the cluster's
/// backing-store lock.
export linear struct BackingStoreTable {
    entries: vm.TrustedTable[BackingStore]
    free_head: u32
    live: u32
}

/// Reserves a table of `max_entries` and commits `init_entries` (both powers of two, at least 2), all zero.
export BackingStoreTable.New(max_entries: u32, init_entries: u32): vm.Error!BackingStoreTable {
    if init_entries < 2 {
        fail vm.Misaligned
    }
    t := try vm.TrustedTable[BackingStore].New(max_entries, init_entries, EmptyBackingStore)
    return BackingStoreTable(entries: t, free_head: 0, live: 0)
}

/// Reserves a table at the default sizes.
export BackingStoreTable.NewDefault(): vm.Error!BackingStoreTable {
    return try BackingStoreTable.New(DefaultMaxStores, DefaultInitStores)
}

/// Releases the table's reservation. The stores' data-cage bytes are the data cage's to free.
export BackingStoreTable.Release(self) {
    BackingStoreTable(entries, free_head, live) := self
    _ = free_head
    _ = live
    entries.Release()
}

/// The table's base address, page-aligned and fixed for the table's life, for generated code that masks and loads
/// entries itself for generated code.
export BackingStoreTable.EntryBase(&self): u64 {
    return self.entries.EntryAddr(0)
}

/// The committed entry count, a power of two; indexes are masked with it minus one. It doubles as the table grows, so
/// a mask read from it holds only until the next store is allocated: an index at or past the old count would mask to
/// an older entry for generated-code reloads.
export BackingStoreTable.CommittedLen(&self): u32 {
    return self.entries.CommittedLen()
}

/// The number of live entries (allocated and not freed; detached entries waiting for their sweep count).
export BackingStoreTable.LiveCount(&self): u32 {
    return self.live
}

// ---- in-place field access ----

// The 8-byte field at `field` of the entry at `base` as an atomic. Callers pass a base from EntryAddr or ExactBase and
// an OffStore constant of an 8-byte field.
BackingStoreTable.Word64(&self, base: u64, field: int): &atomic.Atomic[u64] from self {
    return RawRef[BackingStoreTable, atomic.Atomic[u64]](self, base +% Cast[u64](field))
}

// The 4-byte field at `field` of the entry at `base` as an atomic; callers as Word64's, with a 4-byte field.
BackingStoreTable.Word32(&self, base: u64, field: int): &atomic.Atomic[u32] from self {
    return RawRef[BackingStoreTable, atomic.Atomic[u32]](self, base +% Cast[u64](field))
}

// The byte field at `field` of the entry at `base` as an atomic; callers as Word64's, with a byte field.
BackingStoreTable.Word8(&self, base: u64, field: int): &atomic.Atomic[u8] from self {
    return RawRef[BackingStoreTable, atomic.Atomic[u8]](self, base +% Cast[u64](field))
}

// ---- readers: any index, masked (C13, SX8) ----

/// The data-cage offset and byte length of `idx`'s store, the typed-array hot path's two loads. A detached,
/// cleared or freed index reads length 0.
export BackingStoreTable.View(&self, idx: StoreIndex): StoreView {
    base := self.entries.EntryAddr(idx.raw)
    // relaxed; the offset is fixed while the store lives (a store never moves, C13)
    off := self.Word64(base, OffStoreOffset).Load(atomic.Relaxed)
    // acquire; pairs with the seq-cst store in SetByteLength and Update, so a grown shared store's new pages are
    // committed and zero before another agent reads past the old length; element bounds checks need
    // no more
    len := self.Word64(base, OffStoreByteLen).Load(atomic.Acquire)
    return StoreView(offset: off, byte_len: len)
}

/// The byte length of `idx`'s store; 0 for a detached, cleared, or freed index. A seq-cst read, as the
/// `byteLength` getters of a growable shared buffer need; a plain `mov` on x86-64.
export BackingStoreTable.ByteLength(&self, idx: StoreIndex): u64 {
    // seq_cst; pairs with the seq-cst store in SetByteLength and Update (ECMA-262 25.2.5.1)
    return self.Word64(self.entries.EntryAddr(idx.raw), OffStoreByteLen).Load(atomic.SeqCst)
}

/// The data-cage offset of `idx`'s store's first byte (C9).
export BackingStoreTable.Offset(&self, idx: StoreIndex): u64 {
    // relaxed; as View
    return self.Word64(self.entries.EntryAddr(idx.raw), OffStoreOffset).Load(atomic.Relaxed)
}

/// The maximum byte length of `idx`'s store (a fixed store's is its byte length; XM1).
export BackingStoreTable.MaxByteLength(&self, idx: StoreIndex): u64 {
    // relaxed; set once when the store is made
    return self.Word64(self.entries.EntryAddr(idx.raw), OffStoreMaxLen).Load(atomic.Relaxed)
}

/// The StoreFlag bits of `idx`'s entry; 0 for the empty or a freed entry.
export BackingStoreTable.Flags(&self, idx: StoreIndex): u8 {
    // relaxed; flags change under the writers' lock and order nothing a reader relies on
    return self.Word8(self.entries.EntryAddr(idx.raw), OffStoreFlags).Load(atomic.Relaxed)
}

/// True iff `idx` names a store that was detached or transferred away, or no store at all (XM2).
export BackingStoreTable.IsDetached(&self, idx: StoreIndex): bool {
    f := self.Flags(idx)
    return (f & StoreFlagLive) == 0 || (f & StoreFlagDetached) != 0
}

/// The owner agent of `idx`'s store; 0 is the cluster (XM2, XM3).
export BackingStoreTable.Owner(&self, idx: StoreIndex): u32 {
    // relaxed; as Flags
    return self.Word32(self.entries.EntryAddr(idx.raw), OffStoreOwner).Load(atomic.Relaxed)
}

/// The generation of `idx`'s entry, incremented each time it is freed (C13).
export BackingStoreTable.Generation(&self, idx: StoreIndex): u32 {
    // relaxed; as Flags
    return self.Word32(self.entries.EntryAddr(idx.raw), OffStoreGeneration).Load(atomic.Relaxed)
}

/// The reference count of `idx`'s shared store (XM2); 0 for a store that is not shared.
export BackingStoreTable.Refs(&self, idx: StoreIndex): u32 {
    // relaxed; as Flags
    return self.Word32(self.entries.EntryAddr(idx.raw), OffStoreRefs).Load(atomic.Relaxed)
}

/// The whole entry of `idx`, each field read in place (masked): for readers and tests. Writers use GetExact.
export BackingStoreTable.Get(&self, idx: StoreIndex): BackingStore {
    return self.ReadEntry(self.entries.EntryAddr(idx.raw))
}

/// The whole entry of `idx` if `idx` names a committed entry other than 0, else none: for writers, which must decide on
/// the entry Update and Remove then write by that exact index, not on the one a masked index reaches (an index past
/// the committed entries comes only from a corrupted cell).
export BackingStoreTable.GetExact(&self, idx: StoreIndex): ?BackingStore {
    base := self.ExactBase(idx) else {
        return none
    }
    return some(self.ReadEntry(base))
}

BackingStoreTable.ReadEntry(&self, base: u64): BackingStore {
    // Each load is relaxed: a whole-entry read orders nothing, and the writers' lock serializes the fields' writers.
    var e := EmptyBackingStore
    // relaxed; as above
    e.offset = self.Word64(base, OffStoreOffset).Load(atomic.Relaxed)
    // relaxed; as above
    e.byte_len = self.Word64(base, OffStoreByteLen).Load(atomic.Relaxed)
    // relaxed; as above
    e.max_len = self.Word64(base, OffStoreMaxLen).Load(atomic.Relaxed)
    // relaxed; as above
    e.reserved = self.Word64(base, OffStoreReserved).Load(atomic.Relaxed)
    // relaxed; as above
    e.committed = self.Word64(base, OffStoreCommitted).Load(atomic.Relaxed)
    // relaxed; as above
    e.owner = self.Word32(base, OffStoreOwner).Load(atomic.Relaxed)
    // relaxed; as above
    e.generation = self.Word32(base, OffStoreGeneration).Load(atomic.Relaxed)
    // relaxed; as above
    e.refs = self.Word32(base, OffStoreRefs).Load(atomic.Relaxed)
    // relaxed; as above
    e.flags = self.Word8(base, OffStoreFlags).Load(atomic.Relaxed)
    // relaxed; as above
    e.class = self.Word8(base, OffStoreClass).Load(atomic.Relaxed)
    // relaxed; as above
    e.mark = self.Word8(base, OffStoreMark).Load(atomic.Relaxed)
    // relaxed; as above
    e.next_free = self.Word32(base, OffStoreNextFree).Load(atomic.Relaxed)
    return e
}

// ---- the marker (XM4) ----

/// Marks `idx`'s entry for the cycle of `epoch`: the marker calls it when it marks a cell that names the entry
/// (C13, XM4, OS2 step 2). Masked, so a corrupted index marks some committed entry and nothing else.
export BackingStoreTable.Mark(&self, idx: StoreIndex, epoch: u8) {
    // relaxed; markers race only with each other, all storing the same epoch, and the final pause orders them before
    // the sweep (OS2)
    self.Word8(self.entries.EntryAddr(idx.raw), OffStoreMark).Store(epoch, atomic.Relaxed)
}

/// The mark epoch of `idx`'s entry (XM4).
export BackingStoreTable.MarkEpoch(&self, idx: StoreIndex): u8 {
    // relaxed; as Mark
    return self.Word8(self.entries.EntryAddr(idx.raw), OffStoreMark).Load(atomic.Relaxed)
}

// ---- writers: exact index, under the writers' lock ----

// The exact address of entry `idx`, none for 0 or past the committed entries.
BackingStoreTable.ExactBase(&self, idx: StoreIndex): ?u64 {
    if idx.raw == 0 {
        return none
    }
    return self.entries.ExactEntryAddr(idx.raw)
}

// True iff the entry at `base` is live.
BackingStoreTable.LiveAt(&self, base: u64): bool {
    // relaxed; under the writers' lock
    return (self.Word8(base, OffStoreFlags).Load(atomic.Relaxed) & StoreFlagLive) != 0
}

/// Takes an entry from the free list, or the next never-used one, growing the table when it is full, and writes
/// `entry` into it, its generation and free link kept as the table's. Fails OutOfMemory at the table's maximum.
export BackingStoreTable.Insert(mut self, entry: BackingStore): vm.Error!StoreIndex {
    idx := try self.TakeFree()
    // TakeFree returns an index in 1..CommittedLen, so ExactBase has its entry; none is unreachable, failed as OOM.
    base := self.ExactBase(idx) else {
        fail OutOfMemory
    }
    self.WriteEntry(base, entry)
    // relaxed; the entry is unpublished, and later only the marker writes its mark (Mark)
    self.Word8(base, OffStoreMark).Store(entry.mark, atomic.Relaxed)
    self.live = self.live +% 1
    return idx
}

// Pops the free list, or takes entry `live + 1`, growing the table when needed: with the free list empty every used
// entry is live, so entries 1..=live are the used ones.
BackingStoreTable.TakeFree(mut self): vm.Error!StoreIndex {
    if self.free_head != 0 {
        idx := StoreIndex(raw: self.free_head)
        base := self.ExactBase(idx) else {
            fail OutOfMemory
        }
        // relaxed; the writers' lock orders the free list
        next_free := self.Word32(base, OffStoreNextFree).Load(atomic.Relaxed)
        // relaxed; as above
        self.Word32(base, OffStoreNextFree).Store(0, atomic.Relaxed)
        self.free_head = next_free
        return idx
    }
    next := self.live +% 1
    for next >= self.entries.CommittedLen() {
        _ = try self.entries.GrowZeroed()
    }
    return StoreIndex(raw: next)
}

// Writes every field of `e` but generation and next_free, which stay the entry's own, and mark, which after Insert only
// the marker writes (an Update racing a concurrent marker must not undo its mark).
BackingStoreTable.WriteEntry(&self, base: u64, e: BackingStore) {
    // Each store is relaxed: the entry's index reaches a cell only after this, by the caller's own ordered store, and
    // the writers' lock serializes writers.
    // relaxed; as above
    self.Word64(base, OffStoreOffset).Store(e.offset, atomic.Relaxed)
    // relaxed; as above
    self.Word64(base, OffStoreByteLen).Store(e.byte_len, atomic.Relaxed)
    // relaxed; as above
    self.Word64(base, OffStoreMaxLen).Store(e.max_len, atomic.Relaxed)
    // relaxed; as above
    self.Word64(base, OffStoreReserved).Store(e.reserved, atomic.Relaxed)
    // relaxed; as above
    self.Word64(base, OffStoreCommitted).Store(e.committed, atomic.Relaxed)
    // relaxed; as above
    self.Word32(base, OffStoreOwner).Store(e.owner, atomic.Relaxed)
    // relaxed; as above
    self.Word32(base, OffStoreRefs).Store(e.refs, atomic.Relaxed)
    // relaxed; as above
    self.Word8(base, OffStoreFlags).Store(e.flags, atomic.Relaxed)
    // relaxed; as above
    self.Word8(base, OffStoreClass).Store(e.class, atomic.Relaxed)
}

/// Frees entry `idx`: zeroes it but its generation, which it increments, and pushes it on the free list (C13). False
/// for 0, past the committed entries, or an entry not live. The store's bytes are the caller's to free first.
export BackingStoreTable.Remove(mut self, idx: StoreIndex): bool {
    base := self.ExactBase(idx) else {
        return false
    }
    if !self.LiveAt(base) {
        return false
    }
    self.WriteEntry(base, EmptyBackingStore)
    // relaxed; under the writers' lock, the entry unreachable by the marker once its owners died
    self.Word8(base, OffStoreMark).Store(0, atomic.Relaxed)
    generation := self.Word32(base, OffStoreGeneration)
    // relaxed; under the writers' lock
    generation.Store(generation.Load(atomic.Relaxed) +% 1, atomic.Relaxed)
    // relaxed; under the writers' lock
    self.Word32(base, OffStoreNextFree).Store(self.free_head, atomic.Relaxed)
    self.free_head = idx.raw
    self.live = self.live -% 1
    return true
}

/// Rewrites live entry `idx` but its generation, free link and mark, the byte length last by a seq-cst store:
/// detaching, transferring and resizing write through it (XM1, XM2). False for 0, past the committed entries, or not
/// live.
export BackingStoreTable.Update(mut self, idx: StoreIndex, entry: BackingStore): bool {
    base := self.ExactBase(idx) else {
        return false
    }
    if !self.LiveAt(base) {
        return false
    }
    len_word := self.Word64(base, OffStoreByteLen)
    var rest := entry
    // relaxed; under the writers' lock
    rest.byte_len = len_word.Load(atomic.Relaxed)
    self.WriteEntry(base, rest)
    // seq_cst; pairs with the acquire in View and the seq-cst load in ByteLength: a grow's length write is a seq-cst
    // seq_cst store for ECMA-262 25.2.2.4, an xchg on x86-64
    len_word.Store(entry.byte_len, atomic.SeqCst)
    return true
}

/// Stores `idx`'s byte length by a seq-cst store, after the caller committed and zeroed the bytes up to it (XM1); the
/// one write other agents race for a growable shared store. False for 0, past the committed entries, not live, or a
/// length past the entry's maximum or its committed bytes: no length ever exceeds what is committed,
/// nor reaches a slot's bytes past the maximum, which a reused slot does not zero (XM1).
export BackingStoreTable.SetByteLength(mut self, idx: StoreIndex, len: u64): bool {
    base := self.ExactBase(idx) else {
        return false
    }
    // relaxed; under the writers' lock
    limit := self.Word64(base, OffStoreMaxLen).Load(atomic.Relaxed)
    // relaxed; as above
    committed := self.Word64(base, OffStoreCommitted).Load(atomic.Relaxed)
    if !self.LiveAt(base) || len > limit || len > committed {
        return false
    }
    // seq_cst; pairs with the acquire in View and the seq-cst load in ByteLength, as in Update
    self.Word64(base, OffStoreByteLen).Store(len, atomic.SeqCst)
    return true
}
