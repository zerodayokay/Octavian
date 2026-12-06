// Why: dynamic shapes need reference-counted property descriptor arrays, own-key hash maps, and striped writer locks backed by ClusterTrustedAlloc.
// What: Mix64, StoreRetained, ShapeStore, LeakCensus.Excluding, DescArray, NoDescArray, OwnKeyTable, ShapeStripeCount, and ShapeStripes.
// How: DescArray appends in place when uniquely owned or copies on shared growth with atomic retain/release counts, OwnKeyTable provides immutable open-addressed key lookups, and ShapeStripes offers 256 spinlocks.

import oct_base.bits
import oct_platform.vm
import std.atomic
import std.build

/// splitmix64's finalizer: spreads every input bit over the word, for the unkeyed tables keyed by trusted words
/// (root-shape keys, cage indexes of pinned cells, transition edges) and for cache indexes.
export Mix64(x: u64): u64 {
    var h := (x ^ (x >> 30)) *% 0xBF58_476D_1CE4_E5B9
    h = (h ^ (h >> 27)) *% 0x94D0_49BB_1331_11EB
    return h ^ (h >> 31)
}

/// Blocks and bytes a store keeps, in the cluster allocator's charge units, so its census can subtract them (AL8).
export struct StoreRetained {
    export blocks: u64
    export bytes: u64
}

/// The shape space's store: the cluster's trusted allocator, so shape tables
/// count against the cluster's trusted-byte cap, plus the count of what the space allocated from it. Nothing a shape
/// table names is freed before the space ends (replaced tables stay for lock-free readers), so the count is
/// what the space retains, which the cluster's release subtracts from its leak census until epoch reclamation frees them.
export view struct ShapeStore {
    alloc: &ClusterTrustedAlloc
    blocks: atomic.Atomic[u64]
    bytes: atomic.Atomic[u64]
}

/// A store over the cluster's allocator, retaining nothing yet.
export ShapeStore.New(alloc: &ClusterTrustedAlloc): ShapeStore from alloc {
    return ShapeStore(alloc: alloc, blocks: atomic.Atomic[u64].New(0), bytes: atomic.Atomic[u64].New(0))
}

/// A fresh 8-aligned block of `size` bytes from the cluster allocator under its cap (ML3), counted as retained.
ShapeStore.AllocBlock(&self, size: u64): OutOfMemory!u64 {
    // The charge AllocBytes takes for this request (AL8); a request with none is one AllocBytes refuses too.
    charge := ChargeForRequest(size, 8) else {
        fail OutOfMemory
    }
    addr := try self.alloc.AllocBytes(size, 8)
    // relaxed; counters read once, when the space is released after its last writer (AL8)
    _ = self.blocks.FetchAdd(1, atomic.Relaxed)
    // relaxed; as above
    _ = self.bytes.FetchAdd(charge, atomic.Relaxed)
    return addr
}

/// Returns a block previously allocated via `AllocBlock(size)` to the cluster allocator and subtracts its charge.
ShapeStore.FreeBlock(&self, addr: u64, size: u64): bool {
    charge := ChargeForRequest(size, 8) else {
        return false
    }
    if !self.alloc.FreeBytes(addr, size, 8) {
        return false
    }
    // relaxed; paired with AllocBlock's counters, read after the space's last writer (AL8)
    _ = self.blocks.FetchSub(1, atomic.Relaxed)
    // relaxed; as above
    _ = self.bytes.FetchSub(charge, atomic.Relaxed)
    return true
}

/// What the space has allocated and keeps, in the allocator's charge units.
export ShapeStore.Retained(&self): StoreRetained {
    // relaxed; read after the space's last writer, which the caller's release ordered
    return StoreRetained(blocks: self.blocks.Load(atomic.Relaxed), bytes: self.bytes.Load(atomic.Relaxed))
}

/// The census without what `kept` names: blocks a store retains on purpose are no leak (AL8, objects-core Q15).
export LeakCensus.Excluding(&self, kept: StoreRetained): LeakCensus {
    return LeakCensus(
        leaked_blocks: self.leaked_blocks -% kept.blocks,
        leaked_bytes: self.leaked_bytes -% kept.bytes,
        freed_slabs: self.freed_slabs,
        freed_large_runs: self.freed_large_runs,
    )
}

/// Header of a descriptor array: its capacity, the claimed length that arbitrates appends, the published length,
/// and the reference count of live shapes sharing this array along a transition chain.
struct DescHeader {
    cap: u32
    claimed: atomic.Atomic[u32]
    len: atomic.Atomic[u32]
    refcount: atomic.Atomic[u32]
}

const DescHeaderBytes: u64 = 16

/// An S13 descriptor array in the cluster's trusted space: `DescHeader`, then `cap` 8-byte descriptors.
/// Descriptors are shared along a transition chain: a child appends when its parent owns the tail. Its field is private,
/// so only this module makes one, and every handle names a live array or none.
export struct DescArray {
    addr: u64
}

/// The empty descriptor array of a shape with no properties.
export const NoDescArray: DescArray = DescArray(addr: 0)

DescArray.Header(&self): &DescHeader from self {
    return RawRef[DescArray, DescHeader](self, self.addr)
}

DescArray.Entry(&self, i: u32): &atomic.Atomic[u64] from self {
    return RawRef[DescArray, atomic.Atomic[u64]](self, self.addr +% DescHeaderBytes +% (u64(i) *% 8))
}

/// Allocates an array of capacity `cap` holding a copy of `src`'s first `n` descriptors (all of them, when `src`
/// holds fewer), published with length and claim both at the copied count, the next append's slot.
export DescArray.NewCopy(store: &ShapeStore, cap: u32, src: DescArray, n: u32): OutOfMemory!DescArray {
    if cap == 0 {
        fail OutOfMemory
    }
    addr := try store.AllocBlock(DescHeaderBytes +% (u64(cap) *% 8))
    d := DescArray(addr: addr)
    var copied := if n < src.Cap() { n } else { src.Cap() }
    if copied > cap {
        copied = cap
    }
    for i in 0..cap {
        // relaxed; src's first n entries were published with the parent shape (S13), as in DescArray.At
        v := if i < copied { src.Entry(i).Load(atomic.Relaxed) } else { u64(0) }
        // relaxed; the array is published by the release that publishes the shape naming it
        d.Entry(i).Store(v, atomic.Relaxed)
    }
    RawWrite[u32](addr, cap)
    hdr := d.Header()
    // relaxed; as above
    hdr.claimed.Store(copied, atomic.Relaxed)
    // relaxed; as above
    hdr.len.Store(copied, atomic.Relaxed)
    // relaxed; as above
    hdr.refcount.Store(1, atomic.Relaxed)
    return d
}

/// Increments the descriptor array's reference count when a child shape shares it along a transition chain (S13).
export DescArray.Retain(&self) {
    if self.addr == 0 {
        return
    }
    // acq_rel; pairs with DescArray.Release across tasks sharing this descriptor array
    _ = self.Header().refcount.FetchAdd(1, atomic.AcqRel)
}

/// Drops one reference to this descriptor array, freeing its backing block in `store` when the last owner retires.
/// Returns true iff this call freed the backing block (signalling the caller to reclaim the paired feedback run).
export DescArray.Release(&self, store: &ShapeStore): bool {
    if self.addr == 0 {
        return false
    }
    hdr := self.Header()
    // acq_rel; pairs with Retain/Release so the final freeing task observes prior reads before FreeBlock
    prev := hdr.refcount.FetchSub(1, atomic.AcqRel)
    if prev != 1 {
        return false
    }
    cap := hdr.cap
    _ = store.FreeBlock(self.addr, DescHeaderBytes +% (u64(cap) *% 8))
    return true
}

/// Returns the array's identity, for S1's checksum of the record naming it; a token, never an address to use (SX4).
export DescArray.Token(&self): u64 {
    return self.addr
}

/// Returns true for the empty array.
export DescArray.IsNone(&self): bool {
    return self.addr == 0
}

/// Returns the capacity (0 for the empty array).
export DescArray.Cap(&self): u32 {
    if self.addr == 0 {
        return 0
    }
    return self.Header().cap
}

/// Returns the published length with acquire order (the S13 verifier's view; S13).
export DescArray.Len(&self): u32 {
    if self.addr == 0 {
        return 0
    }
    // acquire; pairs with the release store in DescArray.TryAppend
    return self.Header().len.Load(atomic.Acquire)
}

/// Returns descriptor `i`, or 0 past the capacity. A shape reads only its first n entries, which were written before
/// the shape was published (S13).
export DescArray.At(&self, i: u32): u64 {
    if i >= self.Cap() {
        return 0
    }
    // relaxed; entries below a shape's n were published with the shape
    return self.Entry(i).Load(atomic.Relaxed)
}

/// Returns the newest of the first `n` descriptors whose key is `key` (S14's scan from the newest), the descriptor
/// itself, so the caller loads it once. The bound is checked once, then the scan is one load per descriptor.
export DescArray.FindNewest(&self, n: u32, key: u32): ?u64 {
    var i := if n < self.Cap() { n } else { self.Cap() }
    for i > 0 {
        i = i -% 1
        // relaxed; entries below a shape's n were published with the shape
        d := self.Entry(i).Load(atomic.Relaxed)
        if Trunc[u32](d) == key {
            return some(d)
        }
    }
    return none
}

/// Appends `desc` at index `n` if this array's tail is unclaimed at `n` (the owner of the tail, S13); false otherwise,
/// and the caller copies. The claim is one CAS, so of two shapes sharing the array with the same n only one appends.
export DescArray.TryAppend(&self, n: u32, desc: u64): bool {
    if n >= self.Cap() {
        return false
    }
    hdr := self.Header()
    // relaxed; the claim only arbitrates slot n, whose entry is published by the release below
    if !hdr.claimed.CompareExchange(n, n +% 1, atomic.Relaxed, atomic.Relaxed).ok {
        return false
    }
    // relaxed; published by the release store of len and by the release that publishes the child shape
    self.Entry(n).Store(desc, atomic.Relaxed)
    // release; pairs with the acquire load in DescArray.Len
    hdr.len.Store(n +% 1, atomic.Release)
    return true
}

/// Overwrites descriptor `i` to plant an S13 violation for the verifier's test; refused in Release builds.
export DescArray.PlantForTest(&self, i: u32, desc: u64): bool {
    if build.Profile == build.ProfileKind.Release || i >= self.Cap() {
        return false
    }
    // relaxed; a planted value for a single-task test
    self.Entry(i).Store(desc, atomic.Relaxed)
    return true
}

/// Own-key slot: the key's cage index (low 32 bits), its descriptor index (bits 32 to 47), and the used bit.
const OwnKeyUsed: u64 = 1 << 63

/// An S14 own-key table: a power-of-two count of 8-byte slots after an 8-byte header holding the mask.
/// Built whole before a CAS publishes it, and never written after, so its readers take plain loads (S14).
export struct OwnKeyTable {
    addr: u64
}

OwnKeyTable.Word(&self, off: u64): u64 {
    return RawRead[u64](self.addr +% off)
}

OwnKeyTable.SetWord(&self, off: u64, val: u64) {
    RawWrite[u64](self.addr +% off, val)
}

/// Returns true until a table is built and published.
export OwnKeyTable.IsEmpty(&self): bool {
    return self.addr == 0
}

/// Returns a retired shape's own-key table block to `store` after epoch reclamation.
OwnKeyTable.Free(&self, store: &ShapeStore) {
    if self.addr == 0 {
        return
    }
    slots := self.Word(0) +% 1
    _ = store.FreeBlock(self.addr, 8 +% (slots *% 8))
}

/// Returns a retired shape's hash transition table block to `store` after epoch reclamation.
FreeEdgeTable(store: &ShapeStore, addr: u64) {
    if addr == 0 || (addr & InlineEdgeBit) != 0 {
        return
    }
    t := EdgeTable(addr: addr)
    slots := t.Mask() +% 1
    _ = store.FreeBlock(addr, EdgeTableHeaderBytes +% (slots *% EdgeSlotBytes))
}

/// Builds the table of `descs`' first `n` keys, slot `i`'s key hashed by `key_hashes[i]`, the key's cached hash (HS1);
/// O(n) once per shape (S14). Fails with RangeError when fewer hashes than keys are given.
export OwnKeyTable.Build(store: &ShapeStore, descs: DescArray, n: u32, key_hashes: []u32): vm.Error!OwnKeyTable {
    count := if n < descs.Cap() { n } else { descs.Cap() }
    if key_hashes.Len() < Cast[int](count) {
        fail vm.RangeError
    }
    slots := bits.NextPowerOfTwoU32(if count < 8 { u32(16) } else { count *% 2 }) else {
        fail OutOfMemory
    }
    t := OwnKeyTable(addr: try store.AllocBlock(8 +% (u64(slots) *% 8)))
    mask := u64(slots -% 1)
    t.SetWord(0, mask)
    for s in 0..slots {
        t.SetWord(8 +% (u64(s) *% 8), 0)
    }
    for i in 0..count {
        key := Trunc[u32](descs.At(i))
        var s := u64(key_hashes[Cast[int](i)]) & mask
        for (t.Word(8 +% (s *% 8)) & OwnKeyUsed) != 0 {
            s = (s +% 1) & mask
        }
        t.SetWord(8 +% (s *% 8), OwnKeyUsed | (u64(i) << 32) | u64(key))
    }
    return t
}

/// Returns the descriptor index of `key`, hashed by `key_hash`, or none; expected O(1) (S14).
export OwnKeyTable.Find(&self, key: u32, key_hash: u32): ?u32 {
    if self.addr == 0 {
        return none
    }
    mask := self.Word(0)
    var s := u64(key_hash) & mask
    for {
        w := self.Word(8 +% (s *% 8))
        if (w & OwnKeyUsed) == 0 {
            return none
        }
        if Trunc[u32](w) == key {
            return some(Trunc[u32](w >> 32) & 0xFFFF)
        }
        s = (s +% 1) & mask
    }
}

/// Number of striped transition-table writer locks.
export const ShapeStripeCount: u32 = 256

struct ShapeStripe {
    // lock transition-table stripe
    spin: atomic.Spin[u32]
}

/// The 256 transition-table writer stripes in trusted space, indexed by parent shape id (lock rank 4).
export linear struct ShapeStripes {
    run: PageRun
}

/// Allocates and initializes the stripes.
export ShapeStripes.New(pool: &TrustedPool): vm.Error!ShapeStripes {
    stride := Trunc[u64](SizeOf[ShapeStripe]())
    run := try pool.AllocPages(Trunc[u32]((u64(ShapeStripeCount) *% stride +% (PageSize -% 1)) / PageSize))
    for i in 0..ShapeStripeCount {
        RawWrite[ShapeStripe](run.Addr() +% (u64(i) *% stride), ShapeStripe(spin: atomic.Spin[u32].New(0)))
    }
    return ShapeStripes(run: run)
}

/// Locks the stripe of `shape_id` (lock rank 4): writers of one shape's transition table serialize on it.
export ShapeStripes.Lock(&self, shape_id: u32): atomic.SpinGuard[u32] from self {
    addr := self.run.Addr() +% (u64(shape_id & (ShapeStripeCount -% 1)) *% Trunc[u64](SizeOf[ShapeStripe]()))
    return RawRef[ShapeStripes, ShapeStripe](self, addr).spin.Lock()
}

/// Gives the stripes' pages back to `pool`.
export ShapeStripes.Release(self, pool: &TrustedPool) {
    ShapeStripes(run) := self
    pool.FreePages(run) else {}
}
