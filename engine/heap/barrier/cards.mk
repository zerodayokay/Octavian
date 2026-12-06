// Why: remembering large elements stores whole would force a nursery collection to scan every element instead of only dirty 256-byte ranges.
// What: `CardLineBytes`, `CardedStoreMin`, `DefaultCardStores`, `DefaultCardBytes`, `CardLines`, and `CardArrays` (`New`, `Release`, `Dirty`, `Has`, `Live`, `TakeDirty`, `Rekey`, `Reset`).
// How: maintains a pre-committed trusted-space open-addressed map from store cage index to packed card bytes; slow-path writes never allocate and fall back to whole-cell remembering when full.

import oct_platform.vm
import trusted

/// Bytes covered by one card.
export const CardLineBytes: u64 = 256

/// A store larger than this many bytes is carded (BR6's 4 KiB, a target).
export const CardedStoreMin: u64 = 4096

/// Stores the default map holds (a target; a store past it is remembered whole).
export const DefaultCardStores: u32 = 64

/// Card bytes the default map holds: 16 stores of 1 MiB (a target).
export const DefaultCardBytes: u32 = 65_536

// One map slot: the store's cage index (0 empty, `Tombstone` removed) and its cards' first byte and count.
struct CardSlot {
    store: u32
    base: u32
    lines: u32
    pad: u32
}

const EmptySlot: CardSlot = CardSlot(store: 0, base: 0, lines: 0, pad: 0)

const Tombstone: u32 = 0xFFFF_FFFF

/// The card arrays of one agent (BR6): an open-addressed map of `stores` slots and a bump area of card bytes.
export linear struct CardArrays {
    slots: vm.TrustedTable[CardSlot]
    bytes: vm.TrustedTable[u8]
    used_bytes: u32
    n_live: u32
}

/// Reserves and commits a map of `stores` slots and `bytes` card bytes, both powers of two.
export CardArrays.New(stores: u32, bytes: u32): vm.Error!CardArrays {
    slots := try vm.TrustedTable[CardSlot].New(stores, stores, EmptySlot)
    card_bytes := vm.TrustedTable[u8].New(bytes, bytes, 0) else err {
        slots.Release()
        fail err
    }
    return CardArrays(slots: slots, bytes: card_bytes, used_bytes: 0, n_live: 0)
}

/// Releases both reservations.
export CardArrays.Release(self) {
    CardArrays(slots, bytes, used_bytes, n_live) := self
    _ = used_bytes
    _ = n_live
    slots.Release()
    bytes.Release()
}

/// Lines of a store of `size` bytes.
export CardLines(size: u64): u64 {
    return (size +% (CardLineBytes -% 1)) / CardLineBytes
}

// The first probe slot of `store`: a multiplicative hash's high bits, masked to the power-of-two capacity.
CardArrays.Home(&self, store: u32): u32 {
    return Trunc[u32]((u64(store) *% 0x9E37_79B9_7F4A_7C15) >> 32) & (self.slots.MaxLen() -% 1)
}

// The slot holding `store`, or none; probing stops at an empty slot, passing tombstones.
CardArrays.Find(&self, store: u32): ?u32 {
    cap := self.slots.MaxLen()
    var i := self.Home(store)
    for _ in 0..cap {
        s := self.slots.Get(i)
        if s.store == store {
            return some(i)
        }
        if s.store == 0 {
            return none
        }
        i = (i +% 1) & (cap -% 1)
    }
    return none
}

// Puts `slot` in the first empty or removed slot of its probe sequence; false when every slot is taken.
CardArrays.Insert(mut self, slot: CardSlot): bool {
    cap := self.slots.MaxLen()
    var i := self.Home(slot.store)
    for _ in 0..cap {
        s := self.slots.Get(i)
        if s.store == 0 || s.store == Tombstone {
            _ = self.slots.Set(i, slot)
            self.n_live = self.n_live +% 1
            return true
        }
        i = (i +% 1) & (cap -% 1)
    }
    return false
}

/// Dirties the card of byte `field_off` of `store`, a carded store of `size` bytes, giving it cards on its first
/// dirtied line; false when the map or the card bytes are full, and the caller remembers the store whole (BR2 (c)).
export CardArrays.Dirty(mut self, store: u32, size: u64, field_off: u64): bool {
    if store == 0 || store == Tombstone || field_off >= size {
        return false
    }
    line := Trunc[u32](field_off / CardLineBytes)
    if at := self.Find(store) {
        s := self.slots.Get(at)
        return line < s.lines && self.bytes.Set(s.base +% line, 1)
    }
    lines := CardLines(size)
    if lines > u64(self.bytes.MaxLen() -% self.used_bytes) {
        return false
    }
    slot := CardSlot(store: store, base: self.used_bytes, lines: Trunc[u32](lines), pad: 0)
    if !self.Insert(slot) {
        return false
    }
    self.used_bytes = self.used_bytes +% slot.lines
    return self.bytes.Set(slot.base +% line, 1)
}

/// True when `store` has cards.
export CardArrays.Has(&self, store: u32): bool {
    return self.Find(store).IsSome()
}

/// Stores with cards.
export CardArrays.Live(&self): u32 {
    return self.n_live
}

/// Calls `visit.VisitLines` with each run of dirty lines of `store` as a byte range, clearing them, and returns the
/// lines visited; none for a store with no cards. The nursery collection re-dirties the lines that still refer to the
/// nursery (NU4).
export CardArrays.TakeDirty[V: RootVisitor](mut self, store: u32, visit: mut V): ?u32 {
    at := self.Find(store) else {
        return none
    }
    s := self.slots.Get(at)
    var visited: u32 = 0
    var line: u32 = 0
    for line < s.lines {
        if self.bytes.Get(s.base +% line) == 0 {
            line = line +% 1
            continue
        }
        first := line
        for line < s.lines && self.bytes.Get(s.base +% line) != 0 {
            _ = self.bytes.Set(s.base +% line, 0)
            line = line +% 1
        }
        visited = visited +% (line -% first)
        visit.VisitLines(store, u64(first) *% CardLineBytes, u64(line) *% CardLineBytes)
    }
    return some(visited)
}

/// The rewrite hook (RT1, OS10): the store at `from` moved to `to`, and its cards follow it.
export CardArrays.Rekey(mut self, from: u32, to: u32): bool {
    at := self.Find(from) else {
        return false
    }
    if to == 0 || to == Tombstone || self.Find(to).IsSome() {
        return false
    }
    s := self.slots.Get(at)
    _ = self.slots.Set(at, CardSlot(store: Tombstone, base: 0, lines: 0, pad: 0))
    self.n_live = self.n_live -% 1
    return self.Insert(CardSlot(store: to, base: s.base, lines: s.lines, pad: 0))
}

/// Drops keys whose cells were reclaimed before their indexes can be reused. Card bytes return at Reset (BR6).
CardArrays.DropReclaimed(mut self, bt: &trusted.BlockTable) {
    for i in 0..self.slots.MaxLen() {
        s := self.slots.Get(i)
        if s.store != 0 && s.store != Tombstone && !bt.HasStartBit(s.store) {
            _ = self.slots.Set(i, CardSlot(store: Tombstone, base: 0, lines: 0, pad: 0))
            self.n_live = self.n_live -% 1
        }
    }
}

/// Forgets every store's cards, after a full collection has re-remembered the live ones (OS11). Card bytes are
/// reclaimed only here: a store that dies keeps its bytes until then.
export CardArrays.Reset(mut self) {
    cap := self.slots.MaxLen()
    for i in 0..cap {
        _ = self.slots.Set(i, EmptySlot)
    }
    var b: u32 = 0
    for b < self.used_bytes {
        _ = self.bytes.Set(b, 0)
        b = b +% 1
    }
    self.used_bytes = 0
    self.n_live = 0
}
