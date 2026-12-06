// Why: shapes with many child transitions need a lock-free-read hash edge table in ShapeStore while maintaining accurate child counts for inline-to-hash promotion.
// What: ShapeEdge, ShapeRecord.Edge, and ShapeTable transition methods (FindTransition, AddTransition, ChildCount, RemoveTransition, HasTransitionTable).
// How: reads inline child slots or an immutable-key open-addressed EdgeTable in ShapeStore without locks, serializes writers via striped shape locks, and publishes resized EdgeTables with release/acquire stores.

import oct_platform.vm
import std.atomic

/// An edge from a parent shape: its kind, attributes byte and key.
export struct ShapeEdge {
    /// Edge kind (add data, add accessor, add private, change attributes, integrity, prototype, capacity).
    export kind: u8
    /// Attributes of the added or changed property (S13); 0 for the other kinds.
    export attrs: u8
    /// The key's cage index, the new prototype word, or the new capacity.
    export key: u64
}

/// Returns `rec`'s edge from its parent.
export ShapeRecord.Edge(&self): ShapeEdge {
    return ShapeEdge(kind: self.transition_kind, attrs: self.transition_attrs, key: self.transition_key)
}

ShapeEdge.Is(&self, other: ShapeEdge): bool {
    return self.kind == other.kind && self.attrs == other.attrs && self.key == other.key
}

ShapeEdge.Hash(&self): u64 {
    return Mix64(self.key ^ (u64(self.kind) << 56) ^ (u64(self.attrs) << 48))
}

/// A slot's transitions word is 0 (no child), `child << 1 | 1` (one inline edge, the common case), or the address of
/// an `EdgeTable` (8-aligned, so bit 0 is clear) (S14).
const InlineEdgeBit: u64 = 1

/// Edge slot meta word: used bit, removed bit, attributes (bits 40 to 47), kind (bits 32 to 39), child id (low 32).
const EdgeUsed: u64 = 1 << 63
const EdgeRemoved: u64 = 1 << 62
const EdgeTableHeaderBytes: u64 = 16
const EdgeSlotBytes: u64 = 16
const InitialEdgeSlots: u32 = 8

/// The hash form of a shape's transitions: a 16-byte header (slot mask, slots used with removed ones included, live
/// edges, and 4 bytes unused) and 16-byte slots (meta, key) in the shape store. Readers take no lock: a slot's key is
/// written before its meta's release store, and a slot is never reused in place, so a reader that sees a meta sees its
/// key (S14). Writers hold the parent's stripe. Growth copies, and the old table stays until the store is released
/// Readers never chase a partially initialized slot. The live-edge count is the parent's child count (`ShapeTable.ChildCount`).
struct EdgeTable {
    addr: u64
}

const EdgeMaskOff: u64 = 0
const EdgeUsedOff: u64 = 4
const EdgeLiveOff: u64 = 8

/// A header word: the slot mask, written once before publication, or the count of used slots or of live edges, which
/// writers holding the parent's stripe keep. All are atomic, so an exported call that skips the stripe garbles a
/// table's edges but never races a plain access, and the live count is read without the stripe (ChildCount).
EdgeTable.HeaderWord(&self, off: u64): &atomic.Atomic[u32] from self {
    return RawRef[EdgeTable, atomic.Atomic[u32]](self, self.addr +% off)
}

EdgeTable.Mask(&self): u64 {
    // relaxed; stored before the table's release publication, which the caller's acquire load of the word naming it saw
    return u64(self.HeaderWord(EdgeMaskOff).Load(atomic.Relaxed))
}

EdgeTable.Used(&self): u32 {
    // relaxed; only writers, which hold the parent's stripe, read or change it
    return self.HeaderWord(EdgeUsedOff).Load(atomic.Relaxed)
}

/// The number of live edges: put and not removed.
EdgeTable.Live(&self): u32 {
    // relaxed; a count S18's trigger reads as a threshold, never to reach an edge, so it orders nothing
    return self.HeaderWord(EdgeLiveOff).Load(atomic.Relaxed)
}

/// Stores the live-edge count; the caller holds the parent's stripe, or the table is not published yet.
EdgeTable.SetLive(&self, n: u32) {
    // relaxed; writers serialize on the stripe, and readers take it as a threshold only (EdgeTable.Live)
    self.HeaderWord(EdgeLiveOff).Store(n, atomic.Relaxed)
}

EdgeTable.Word(&self, slot: u64, off: u64): &atomic.Atomic[u64] from self {
    return RawRef[EdgeTable, atomic.Atomic[u64]](self, self.addr +% EdgeTableHeaderBytes +% (slot *% EdgeSlotBytes) +% off)
}

EdgeTable.New(store: &ShapeStore, slots: u32): OutOfMemory!EdgeTable {
    t := EdgeTable(addr: try store.AllocBlock(EdgeTableHeaderBytes +% (u64(slots) *% EdgeSlotBytes)))
    // relaxed; the table is published by the release store of the parent's transitions word
    t.HeaderWord(EdgeMaskOff).Store(slots -% 1, atomic.Relaxed)
    // relaxed; as above
    t.HeaderWord(EdgeUsedOff).Store(0, atomic.Relaxed)
    t.SetLive(0)
    var s: u64 = 0
    for s < u64(slots) {
        // relaxed; the table is published by the release store of the parent's transitions word
        t.Word(s, 0).Store(0, atomic.Relaxed)
        s = s +% 1
    }
    return t
}

/// Returns the child of edge `e`, or none (lock-free).
EdgeTable.Find(&self, e: ShapeEdge): ?u32 {
    mask := self.Mask()
    var s := e.Hash() & mask
    for {
        // acquire; pairs with the release store in EdgeTable.Put and EdgeTable.Remove
        meta := self.Word(s, 0).Load(atomic.Acquire)
        if meta == 0 {
            return none
        }
        if (meta & EdgeRemoved) == 0 && Trunc[u8](meta >> 32) == e.kind && Trunc[u8](meta >> 40) == e.attrs {
            // relaxed; written before the meta's release store and never rewritten while the slot is used
            if self.Word(s, 8).Load(atomic.Relaxed) == e.key {
                return some(Trunc[u32](meta))
            }
        }
        s = (s +% 1) & mask
    }
}

/// Puts edge `e` to `child` in the first never-used slot of its probe; the caller holds the stripe and has checked
/// that a free slot remains (used + 1 below the load limit). The child is counted before the meta's release store
/// publishes its edge, and Remove uncounts only after its mark, so the count is never below the live edges: a reader
/// that has seen an edge reads a count that includes it (unless the edge was removed since), and S18's trigger errs
/// toward dictionary mode.
EdgeTable.Put(&self, e: ShapeEdge, child: u32) {
    mask := self.Mask()
    var s := e.Hash() & mask
    // relaxed; only writers, which hold the stripe, change a used slot to another value
    for self.Word(s, 0).Load(atomic.Relaxed) != 0 {
        s = (s +% 1) & mask
    }
    // relaxed; published by the release store of the meta below
    self.Word(s, 8).Store(e.key, atomic.Relaxed)
    self.SetLive(self.Live() +% 1)
    // release; pairs with the acquire load in EdgeTable.Find
    self.Word(s, 0).Store(EdgeUsed | (u64(e.attrs) << 40) | (u64(e.kind) << 32) | u64(child), atomic.Release)
    // relaxed; as Used says
    self.HeaderWord(EdgeUsedOff).Store(self.Used() +% 1, atomic.Relaxed)
}

/// Marks edge `e` to `child` removed, then uncounts it (Put says why in that order); the slot is not reused until
/// the table is rebuilt.
EdgeTable.Remove(&self, e: ShapeEdge, child: u32): bool {
    mask := self.Mask()
    var s := e.Hash() & mask
    for {
        // relaxed; the caller holds the stripe, so no writer races this load
        meta := self.Word(s, 0).Load(atomic.Relaxed)
        if meta == 0 {
            return false
        }
        if (meta & EdgeRemoved) == 0 && Trunc[u32](meta) == child {
            // release; pairs with the acquire load in EdgeTable.Find
            self.Word(s, 0).Store(meta | EdgeRemoved, atomic.Release)
            self.SetLive(self.Live() -% 1)
            return true
        }
        s = (s +% 1) & mask
    }
}

/// Returns true for a slot meta that holds an edge: used, and not removed.
IsLiveEdge(meta: u64): bool {
    return (meta & EdgeUsed) != 0 && (meta & EdgeRemoved) == 0
}

/// Copies the live edges into a new table, which the caller publishes: of the same size while the live edges and the
/// one being added fill at most a quarter of it, else of twice the size. Either way at least a quarter of the slots
/// stay free until the next rebuild, so rebuilds cost O(1) per add, and a table whose children were freed (S20) is
/// not doubled for slots that no longer hold an edge. The live count sizes it without a scan; the new table's puts
/// count the edges again.
EdgeTable.Rebuild(&self, store: &ShapeStore): OutOfMemory!EdgeTable {
    mask := self.Mask()
    var slots := Trunc[u32](mask +% 1)
    if (u64(self.Live()) +% 1) *% 4 > u64(slots) {
        slots = slots << 1
    }
    nt := try EdgeTable.New(store, slots)
    var s: u64 = 0
    for s <= mask {
        // relaxed; the caller holds the stripe
        meta := self.Word(s, 0).Load(atomic.Relaxed)
        if IsLiveEdge(meta) {
            // relaxed; as above
            key := self.Word(s, 8).Load(atomic.Relaxed)
            nt.Put(ShapeEdge(kind: Trunc[u8](meta >> 32), attrs: Trunc[u8](meta >> 40), key: key), Trunc[u32](meta))
        }
        s = s +% 1
    }
    return nt
}

/// Returns the child of `parent_id` along `e`, or none; lock-free (S11, S14). An inline edge's child is checked against
/// its own record, its parent included, so a stale or reused id never matches.
export ShapeTable.FindTransition(&self, parent_id: u32, e: ShapeEdge): ?u32 {
    w := self.Ref(parent_id).Transitions()
    if w == 0 {
        return none
    }
    if (w & InlineEdgeBit) != 0 {
        child := Trunc[u32](w >> 1)
        rec := self.Get(child)
        if rec.IsValid() && rec.parent == parent_id && rec.Edge().Is(e) {
            return some(child)
        }
        return none
    }
    return EdgeTable(addr: w).Find(e)
}

/// Enters edge `e` from `parent_id` to `child` (S11, S14). The caller holds `parent_id`'s stripe and has checked the
/// edge is absent. The first edge is inline; the second promotes to a table; a table fills in place and, at half load,
/// is rebuilt (EdgeTable.Rebuild).
export ShapeTable.AddTransition(&self, store: &ShapeStore, parent_id: u32, e: ShapeEdge, child: u32): vm.Error!void {
    parent := self.RefExact(parent_id) else {
        fail vm.RangeError
    }
    w := parent.Transitions()
    if w == 0 {
        parent.SetTransitions((u64(child) << 1) | InlineEdgeBit)
        return
    }
    if (w & InlineEdgeBit) != 0 {
        first := Trunc[u32](w >> 1)
        t := try EdgeTable.New(store, InitialEdgeSlots)
        // The inline child comes along only while it is still this parent's: an id freed without its edge and reused
        // elsewhere must not be filed under this parent (S20), nor filed twice when it is reused as `child` itself.
        frec := self.Get(first)
        if first != child && frec.IsValid() && frec.parent == parent_id {
            t.Put(frec.Edge(), first)
        }
        t.Put(e, child)
        parent.SetTransitions(t.addr)
        return
    }
    t := EdgeTable(addr: w)
    if (u64(t.Used()) +% 1) *% 2 > t.Mask() +% 1 {
        nt := try t.Rebuild(store)
        nt.Put(e, child)
        parent.SetTransitions(nt.addr)
        return
    }
    t.Put(e, child)
}

/// Returns how many children `parent_id` has in its own transition table, lock-free (S14): an inline edge is one,
/// and a table keeps its live-edge count in its header. What S18's trigger counts: a shape about to get its 65th
/// child sends the adding object to dictionary mode. Kept with the edges under the parent's stripe (AddTransition,
/// RemoveTransition), so it takes no memory of its own and no update of it can fail.
export ShapeTable.ChildCount(&self, parent_id: u32): u32 {
    w := self.Ref(parent_id).Transitions()
    if w == 0 {
        return 0
    }
    if (w & InlineEdgeBit) != 0 {
        return 1
    }
    return EdgeTable(addr: w).Live()
}

/// Removes edge `e` from `parent_id` to `child`, if present (S20: a freed shape leaves its parent's table first).
/// The caller holds `parent_id`'s stripe.
export ShapeTable.RemoveTransition(&self, parent_id: u32, e: ShapeEdge, child: u32): bool {
    parent := self.RefExact(parent_id) else {
        return false
    }
    w := parent.Transitions()
    if w == 0 {
        return false
    }
    if (w & InlineEdgeBit) != 0 {
        if Trunc[u32](w >> 1) != child {
            return false
        }
        parent.SetTransitions(0)
        return true
    }
    return EdgeTable(addr: w).Remove(e, child)
}

/// Returns true iff `parent_id`'s transitions are in the hash form (tests of S14's promotion).
export ShapeTable.HasTransitionTable(&self, parent_id: u32): bool {
    w := self.Ref(parent_id).Transitions()
    return w != 0 && (w & InlineEdgeBit) == 0
}
