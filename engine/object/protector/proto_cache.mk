// Why: prototype-chain property lookups repeat across identical receiver shapes and keys and benefit from a per-realm direct-mapped cache.
// What: ProtoCacheHit, ProtoLookupCache (New, Lookup, Store, Release).
// How: indexes a power-of-two table by mixed (shape_id, key) and stamps each slot with the prototype chain cell's generation so invalidation or cell reuse invalidates stale hits automatically.

import oct_platform.vm

/// One entry of S15's cache: a key found up the prototype chain of a shape, or absent, and the chain cell it holds
/// under, stamped with the cell's generation (AssumptionTable.Stamp).
struct ProtoCacheSlot {
    stamp: u64
    shape_id: u32
    key: u32
    holder_depth: u16
    desc_idx: u16
    found: bool
}

const EmptySlot: ProtoCacheSlot = ProtoCacheSlot(stamp: NoStamp, shape_id: 0, key: 0, holder_depth: 0, desc_idx: 0, found: false)

/// A hit in S15's cache: where the key lives up the chain, or that it is absent.
export struct ProtoCacheHit {
    /// True when the key was found; false caches its absence from the whole chain.
    export found: bool
    /// Prototype hops from the receiver to the holder (1: the receiver's own prototype).
    export holder_depth: u16
    /// The key's descriptor index in the holder's shape.
    export desc_idx: u16
}

/// A realm's prototype lookup cache: (shape id, key) to (holder depth, descriptor
/// index) or absent, direct-mapped. An entry holds only while its chain cell (VC3) does: it carries the cell's stamp,
/// so it dies when VC4 breaks the cell and stays dead after the cell's number is given out again (VC1), with no sweep
/// of the cache on either. The chain cell lives in the realm of the receiver shape's subspace (VC2), which the caller
/// passes to both Lookup and Store.
export linear view struct ProtoLookupCache {
    slots: List[ProtoCacheSlot]
    mask: u32
}

/// Creates a cache of `cap` entries (a power of two) in `a`; RangeError otherwise.
export ProtoLookupCache.New(a: &Arena, cap: u32): vm.Error!ProtoLookupCache from a {
    if cap == 0 || (cap & (cap -% 1)) != 0 {
        fail vm.RangeError
    }
    var slots := List[ProtoCacheSlot].New(a)
    try slots.Resize(Cast[int](cap), EmptySlot)
    return ProtoLookupCache(slots: slots, mask: cap -% 1)
}

/// The slot of `(shape_id, key)`: a Fibonacci hash, since a collision only evicts and needs no flood resistance.
ProtoLookupCache.SlotOf(&self, shape_id: u32, key: u32): int {
    h := ((u64(shape_id) << 32) | u64(key)) *% 0x9E37_79B9_7F4A_7C15
    return Cast[int](Trunc[u32](h >> 32) & self.mask)
}

/// Returns the entry for `(shape_id, key)` if its chain cell still holds in `chain`, the assumption table of the
/// receiver shape's subspace realm (S15, VC2).
export ProtoLookupCache.Lookup(&self, shape_id: u32, key: u32, chain: &AssumptionTable): ?ProtoCacheHit {
    s := self.slots.Items()[self.SlotOf(shape_id, key)]
    if s.shape_id != shape_id || s.key != key || !chain.IsValidStamp(s.stamp) {
        return none
    }
    return some(ProtoCacheHit(found: s.found, holder_depth: s.holder_depth, desc_idx: s.desc_idx))
}

/// Caches `hit` for `(shape_id, key)` under chain cell `chain_cell` of `chain` (ProtoInfoTable.ChainCell), evicting
/// whatever held the slot.
export ProtoLookupCache.Store(mut self, shape_id: u32, key: u32, chain: &AssumptionTable, chain_cell: u32, hit: ProtoCacheHit) {
    i := self.SlotOf(shape_id, key)
    self.slots.ItemsMut()[i] = ProtoCacheSlot(
        stamp: chain.Stamp(chain_cell),
        shape_id: shape_id,
        key: key,
        holder_depth: hit.holder_depth,
        desc_idx: hit.desc_idx,
        found: hit.found,
    )
}

/// Consumes the cache; its list is the arena's.
export ProtoLookupCache.Release(self) {
    ProtoLookupCache(slots, mask) := self
    _ = slots
    _ = mask
}
