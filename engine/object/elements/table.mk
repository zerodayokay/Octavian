// Why: Dictionary element stores and property dictionaries share an ordered open-addressed hash table layout inside a traced heap cell.
// What: OffTableAux, OffTableSlots, Property, TableSlots, TableCellBytes, TableCapFor, TableView, TableRef, RemoveResult, ViewTable, NewTableCell, TableFind, TableEntryAt, TableFill, TablePut, TableUpdate, TableRemove, and metadata getters.
// How: encodes bucket headers, insertion-ordered 3-slot entries (key, value, packed hash/attrs/live metadata), and a version word as Value-compatible slots so GC traces the entire cell uniformly.

import cell
import oct_base.coll
import oct_heap.cage
import oct_heap.word
import oct_platform.vm
import shape
import std.atomic

// A hashed table cell, shared by E9's Dictionary store and S18's property dictionary (an overflow store, O7). The cell
// is O7's shape: word 0; word 1, an auxiliary 32-bit field (the identity hash for an overflow store, O5; the bound for
// a Dictionary store, E9) | the slot count, the field that sizes the cell (O1); then slots of 8 bytes, every one a
// `value` field, so the collector traces the table as any overflow store. Slots: 0, a version word (S7); 1 and 2, the
// live and used entry counts; then 2 x capacity buckets; then capacity entries of three slots: the key (a String- or
// Symbol-tagged reference for a property, the index as a number for an element), the value, and
// [hash (32) | attributes (8) | live bit]. Raw slots keep their top 16 bits zero, so each is a positive double, a valid
// value. A key word names its key exactly (atoms and symbols are interned; an element's is its index),
// so a probe compares key words alone.
//
// Note: this mirrors `oct_base.coll`'s ordered table algorithm (insertion order, deletion tombstones, in-place
// compaction above half tombstones, doubling growth that compacts, coll's bucket sentinels), written over the cell
// rather than instantiated: coll's TableStore needs `*s into s`, and a store view over the agent's heap makes that
// flow reach the arena behind the allocators and the barrier context, which then holds loans of every heap piece
// (E0503 at the owner's teardown). Delete this copy when coll can be instantiated over a heap cell.

/// Byte offset of a table cell's auxiliary field (word 1, low half): O7's hash field.
export const OffTableAux: u64 = cell.OffOverflowHash

/// Byte offset of a table cell's slot count (word 1, high half): O7's, which `cell.SlotTableLayout` sizes the cell by.
export const OffTableSlots: u64 = cell.OffOverflowCap

const TSlotVersion: u32 = 0
const TSlotLive: u32 = 1
const TSlotUsed: u32 = 2
const TSlotBuckets: u32 = 3
const TLiveBit: u64 = 1 << 40

/// Fewest entries a table holds (a power of two, as coll's first growth makes it).
const MinTableEntries: u32 = 4

/// Most entries a table holds, so its slot count `3 + 5 x capacity` never wraps a u32 (O1).
const MaxTableEntries: u32 = 0x1000_0000

/// A property's value and attributes, as a Dictionary store (E9) and a property dictionary (S18) hold them.
export struct Property {
    /// The value, or for an accessor property its accessor pair (PR2).
    export value: word.Value
    /// Attributes: writable, enumerable, configurable, accessor (S13's bits).
    export attrs: u8
}

/// Slots of a table of `ecap` entries.
export TableSlots(ecap: u32): u32 {
    return TSlotBuckets +% 5 *% ecap
}

/// Byte size of a table cell of `slots` slots (O1), wrapping so a corrupted count gives a wrong size, never a panic.
export TableCellBytes(slots: u32): u64 {
    return cage.ObjectHeaderBytes +% 8 *% u64(slots)
}

/// Returns the smallest power-of-two entry capacity of at least `n` and MinTableEntries.
export TableCapFor(n: u32): vm.Error!u32 {
    var cap := MinTableEntries
    for cap < n {
        if cap >= MaxTableEntries {
            fail vm.RangeError
        }
        cap = cap << 1
    }
    return cap
}

EntrySlot(ecap: u32, i: u32): u32 {
    return TSlotBuckets +% 2 *% ecap +% 3 *% i
}

SlotOff(s: u32): u64 {
    return cage.ObjectHeaderBytes +% 8 *% u64(s)
}

MetaOf(key_hash: u32, attrs: u8): u64 {
    return u64(key_hash) | (u64(attrs) << 32) | TLiveBit
}

/// A table cell as one operation sees it, read once: its index, entry capacity and byte size.
export struct TableView {
    /// The cell's index.
    export idx: u32
    /// Entry capacity.
    export cap: u32
    /// The cell's byte size (O1).
    export size: u64
}

/// Reads table cell `idx`'s slot count once.
export ViewTable(h: &ObjectHeap, idx: u32): TableView {
    slots := h.LoadU32(idx, cage.ObjectHeaderBytes, OffTableSlots)
    cap := if slots < TSlotBuckets { u32(0) } else { (slots -% TSlotBuckets) / 5 }
    return TableView(idx: idx, cap: cap, size: TableCellBytes(slots))
}

TableView.Slot(&self, h: &ObjectHeap, s: u32): u64 {
    return h.LoadValue(self.idx, self.size, SlotOff(s))
}

TableView.SetRaw(&self, h: &ObjectHeap, s: u32, w: u64): bool {
    return h.StoreRaw64(self.idx, self.size, SlotOff(s), w)
}

/// Returns the table's live entry count.
export TableLive(h: &ObjectHeap, t: &TableView): u32 {
    return Trunc[u32](t.Slot(&*h, TSlotLive))
}

/// Returns one past the last entry position a walk visits (live and dead entries).
export TableUsed(h: &ObjectHeap, t: &TableView): u32 {
    used := Trunc[u32](t.Slot(&*h, TSlotUsed))
    return if used > t.cap { t.cap } else { used }
}

/// Returns the table's version word (S7).
export TableVersion(h: &ObjectHeap, t: &TableView): u32 {
    return Trunc[u32](t.Slot(&*h, TSlotVersion))
}

/// Returns the table's auxiliary field (an overflow store's identity hash, O5; a Dictionary store's bound, E9).
export TableAux(h: &ObjectHeap, t: &TableView): u32 {
    return h.LoadU32(t.idx, t.size, OffTableAux)
}

/// Sets the table's auxiliary field.
export TableSetAux(h: &ObjectHeap, t: &TableView, aux: u32): bool {
    return h.StoreRaw32(t.idx, t.size, OffTableAux, aux)
}

/// Allocates a table cell of layout `layout` with `ecap` entries, auxiliary field `aux` and version `version`: every
/// bucket empty, every entry dead with `undefined` key and value (AL7). Returns its view.
export NewTableCell(h: mut ObjectHeap, layout: u32, ecap: u32, aux: u32, version: u32): vm.Error!TableView {
    slots := TableSlots(ecap)
    size := TableCellBytes(slots)
    idx := try h.Alloc(size, layout, 0)
    t := TableView(idx: idx, cap: ecap, size: size)
    if !h.StoreRaw32(idx, size, OffTableAux, aux) || !h.StoreRaw32(idx, size, OffTableSlots, slots) {
        fail vm.RangeError
    }
    if !t.SetRaw(&*h, TSlotVersion, u64(version)) || !SetCounts(&*h, &t, 0, 0) {
        fail vm.RangeError
    }
    var s := TSlotBuckets
    for s < EntrySlot(ecap, 0) {
        if !t.SetRaw(&*h, s, u64(coll.EmptyBucket)) {
            fail vm.RangeError
        }
        s = s +% 1
    }
    for s < slots {
        if !h.InitValue(idx, size, SlotOff(s), word.Undefined) {
            fail vm.RangeError
        }
        s = s +% 1
    }
    return t
}

/// The outcome of one probe sequence: the entry holding the key, or else the bucket an insert takes (the first
/// tombstone or empty bucket on the sequence, as coll's TableCommitInsert picks it).
struct Probe {
    entry: ?u32
    bucket: u32
}

/// Probes table `t` for `key` with hash `key_hash`: one sequence, one key load per live bucket, no allocation.
ProbeTable(h: &ObjectHeap, t: &TableView, key: u64, key_hash: u32): Probe {
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    var free: ?u32 = none
    for _ in 0..Cast[int](t.cap *% 2) {
        slot := Trunc[u32](t.Slot(&*h, TSlotBuckets +% b))
        if slot == coll.EmptyBucket {
            return Probe(entry: none, bucket: free else { b })
        }
        if slot == coll.TombstoneBucket {
            if free.IsNone() {
                free = some(b)
            }
        } else if slot < t.cap && t.Slot(&*h, EntrySlot(t.cap, slot)) == key {
            return Probe(entry: some(slot), bucket: b)
        }
        b = (b +% 1) & mask
    }
    return Probe(entry: none, bucket: free else { b })
}

/// Returns the first empty bucket on `key_hash`'s probe sequence, or none in a table with no empty bucket.
FreeBucket(h: &ObjectHeap, t: &TableView, key_hash: u32): ?u32 {
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](t.cap *% 2) {
        if Trunc[u32](t.Slot(&*h, TSlotBuckets +% b)) == coll.EmptyBucket {
            return some(b)
        }
        b = (b +% 1) & mask
    }
    return none
}

/// Returns entry `i`'s value and attributes.
EntryProperty(h: &ObjectHeap, t: &TableView, i: u32): Property {
    s := EntrySlot(t.cap, i)
    return Property(value: t.Slot(&*h, s +% 1), attrs: Trunc[u8](t.Slot(&*h, s +% 2) >> 32))
}

/// Finds `key` (hash `key_hash`) in table `t` without writing: one probe sequence, no allocation.
export TableFind(h: &ObjectHeap, t: &TableView, key: u64, key_hash: u32): ?Property {
    if t.cap == 0 {
        return none
    }
    i := ProbeTable(&*h, t, key, key_hash).entry else {
        return none
    }
    return some(EntryProperty(&*h, t, i))
}

/// One live entry of a table, for walks in insertion order.
export struct TableEntry {
    /// The key word.
    export key: u64
    /// The value and attributes.
    export prop: Property
}

/// Returns the entry at position `i` of the table's insertion order, or none for a dead one (HS4: never hash order).
export TableEntryAt(h: &ObjectHeap, t: &TableView, i: u32): ?TableEntry {
    if i >= t.cap {
        return none
    }
    s := EntrySlot(t.cap, i)
    meta := t.Slot(&*h, s +% 2)
    if (meta & TLiveBit) == 0 {
        return none
    }
    return some(TableEntry(key: t.Slot(&*h, s), prop: Property(value: t.Slot(&*h, s +% 1), attrs: Trunc[u8](meta >> 32))))
}

/// The table an object names: the object, the offset of its `ref32` field naming the cell, and the cell.
export struct TableRef {
    /// The owning object.
    export obj: u32
    /// The offset of the owner's field that names the table (word 1's elements or overflow half).
    export owner_off: u64
    /// The table cell.
    export idx: u32
}

/// Writes entry `i` of table `t`: key and value through the barrier, or as initializing stores into a cell allocated
/// since the last safepoint (BR4); the meta slot is a raw number.
WriteEntry(h: mut ObjectHeap, t: &TableView, i: u32, key: u64, value: word.Value, meta: u64, fresh: bool): bool {
    val_r := PushWordRoot(h.root_scope, value)
    defer val_r.Pop()
    s := EntrySlot(t.cap, i)
    stored := if fresh {
        h.InitValue(t.idx, t.size, SlotOff(s), key) && h.InitValue(t.idx, t.size, SlotOff(s +% 1), val_r.Get())
    } else {
        h.StoreValue(t.idx, t.size, SlotOff(s), key) && h.StoreValue(t.idx, t.size, SlotOff(s +% 1), val_r.Get())
    }
    return stored && t.SetRaw(&*h, s +% 2, meta)
}

/// Sets the live and used counts.
SetCounts(h: &ObjectHeap, t: &TableView, live: u32, used: u32): bool {
    return t.SetRaw(&*h, TSlotLive, u64(live)) && t.SetRaw(&*h, TSlotUsed, u64(used))
}

/// Appends an entry whose key table `t` does not hold, with meta word `meta`, to a table allocated since the last
/// safepoint and never deleted from (so its live and used counts agree): BR4's initializing stores, the first empty
/// bucket, no key probe, no growth, no version change. False when the table is full.
AppendFresh(h: mut ObjectHeap, t: &TableView, key: u64, value: word.Value, meta: u64): bool {
    used := TableUsed(&*h, t)
    if used >= t.cap {
        return false
    }
    b := FreeBucket(&*h, t, Trunc[u32](meta)) else {
        return false
    }
    return WriteEntry(h, t, used, key, value, meta, true) && t.SetRaw(&*h, TSlotBuckets +% b, u64(used)) && SetCounts(&*h, t, used +% 1, used +% 1)
}

/// Fills fresh table `t` (NewTableCell's, sized for every entry, nothing allocated since) with `key`, which it does
/// not hold yet: one write per slot, no probe for the key, no growth, no version change. False when it is full.
export TableFill(h: mut ObjectHeap, t: &TableView, key: u64, key_hash: u32, p: Property): bool {
    return AppendFresh(h, t, key, p.value, MetaOf(key_hash, p.attrs))
}

/// Rebuilds every bucket from entries `[0, live)`, which are all live and in insertion order.
ReindexBuckets(h: &ObjectHeap, t: &TableView, live: u32): bool {
    mask := t.cap *% 2 -% 1
    var b: u32 = 0
    for b <= mask {
        if !t.SetRaw(&*h, TSlotBuckets +% b, u64(coll.EmptyBucket)) {
            return false
        }
        b = b +% 1
    }
    var i: u32 = 0
    for i < live {
        at := FreeBucket(&*h, t, Trunc[u32](t.Slot(&*h, EntrySlot(t.cap, i) +% 2))) else {
            return false
        }
        if !t.SetRaw(&*h, TSlotBuckets +% at, u64(i)) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Moves the live entries to the front in insertion order and rebuilds the buckets (coll's TableCompact). Returns the
/// live count.
CompactTable(h: mut ObjectHeap, t: &TableView, used: u32): vm.Error!u32 {
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        s := EntrySlot(t.cap, src)
        meta := t.Slot(&*h, s +% 2)
        if (meta & TLiveBit) != 0 {
            if dst != src {
                if !WriteEntry(h, t, dst, t.Slot(&*h, s), t.Slot(&*h, s +% 1), meta, false) {
                    fail vm.RangeError
                }
                if !WriteEntry(h, t, src, word.Undefined, word.Undefined, 0, false) {
                    fail vm.RangeError
                }
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetCounts(&*h, t, dst, dst) || !ReindexBuckets(&*h, t, dst) {
        fail vm.RangeError
    }
    return dst
}

/// Moves the live entries, in insertion order, into a new cell of `new_cap` entries carrying the auxiliary field and
/// the version, and points the owner at it (E1: one reference swapped; coll's GrowTable). Returns the new view.
GrowTable(h: mut ObjectHeap, r: &TableRef, t: &TableView, used: u32, new_cap: u32): vm.Error!TableView {
    nt := try NewTableCell(h, h.ShapeId(t.idx), new_cap, TableAux(&*h, t), TableVersion(&*h, t))
    var src: u32 = 0
    for src < used {
        s := EntrySlot(t.cap, src)
        meta := t.Slot(&*h, s +% 2)
        if (meta & TLiveBit) != 0 && !AppendFresh(h, &nt, t.Slot(&*h, s), t.Slot(&*h, s +% 1), meta) {
            fail vm.RangeError
        }
        src = src +% 1
    }
    if !h.StoreRef32(r.obj, cage.ObjectHeaderBytes, r.owner_off, nt.idx) {
        fail vm.RangeError
    }
    return nt
}

/// Bumps the table's version word (S7, S18: with release order).
BumpVersion(h: &ObjectHeap, t: &TableView): bool {
    next := u64(TableVersion(&*h, t) +% 1)
    // release; pairs with the acquire read of the version on S19's way back: the fence makes the relaxed store below a
    // release (std/atomic/order.mk:59@0373fed2), so that reader sees the layout change the version counts; the block
    // table exports no release store of a value word.
    atomic.Fence(atomic.Release)
    return t.SetRaw(&*h, TSlotVersion, next)
}

/// Stores `value` into live entry `i` of table `t` (key hash `key_hash`), and attributes `attrs` when given; the
/// version changes only when the attributes do (S7).
UpdateEntry(h: mut ObjectHeap, t: &TableView, i: u32, key_hash: u32, value: word.Value, attrs: ?u8): bool {
    s := EntrySlot(t.cap, i)
    if !h.StoreValue(t.idx, t.size, SlotOff(s +% 1), value) {
        return false
    }
    a := attrs else {
        return true
    }
    if a == Trunc[u8](t.Slot(&*h, s +% 2) >> 32) {
        return true
    }
    return t.SetRaw(&*h, s +% 2, MetaOf(key_hash, a)) && BumpVersion(&*h, t)
}

/// What a put did: whether it added the key, and the table it ends on (a put may grow the cell).
export struct PutResult {
    /// True when the key was absent and is now added.
    export added: bool
    /// The table after the put.
    export table: TableView
}

/// Inserts or updates `key` (hash `key_hash`) in table `r` with `value` (one probe sequence). A new entry gets
/// `attrs`; an existing one keeps its attributes when `keep_attrs`, else takes `attrs`. Bumps the version (S7) when it
/// adds the key or changes its attributes. Compacts or grows the cell when it is full, keeping insertion order (HS4).
export TablePut(h: mut ObjectHeap, r: &TableRef, key: u64, key_hash: u32, value: word.Value, attrs: u8, keep_attrs: bool): vm.Error!PutResult {
    val_r := PushWordRoot(h.root_scope, value)
    defer val_r.Pop()
    var t := ViewTable(&*h, r.idx)
    if t.cap == 0 {
        fail vm.RangeError
    }
    var pr := ProbeTable(&*h, &t, key, key_hash)
    if i := pr.entry {
        if !UpdateEntry(h, &t, i, key_hash, val_r.Get(), if keep_attrs { none } else { some(attrs) }) {
            fail vm.RangeError
        }
        return PutResult(added: false, table: t)
    }
    var live := TableLive(&*h, &t)
    var used := TableUsed(&*h, &t)
    if used >= t.cap {
        // coll's TablePrepareInsert: compact when tombstones exist and at most half the entries live, else double.
        if used > live && u64(live) *% 2 <= u64(t.cap) {
            used = try CompactTable(h, &t, used)
        } else {
            if t.cap >= MaxTableEntries {
                fail vm.RangeError
            }
            t = try GrowTable(h, r, &t, used, t.cap *% 2)
            used = live
        }
        pr = ProbeTable(&*h, &t, key, key_hash)
    }
    if !WriteEntry(h, &t, used, key, val_r.Get(), MetaOf(key_hash, attrs), false) {
        fail vm.RangeError
    }
    live = live +% 1
    if !t.SetRaw(&*h, TSlotBuckets +% pr.bucket, u64(used)) || !SetCounts(&*h, &t, live, used +% 1) || !BumpVersion(&*h, &t) {
        fail vm.RangeError
    }
    return PutResult(added: true, table: t)
}

/// Writes `value` into `key`'s existing entry of table `r` (one probe sequence), with attributes `attrs` when given,
/// else keeping its own; the version changes only when the attributes do (S7). False when the key is absent.
export TableUpdate(h: mut ObjectHeap, r: &TableRef, key: u64, key_hash: u32, value: word.Value, attrs: ?u8): vm.Error!bool {
    t := ViewTable(&*h, r.idx)
    if t.cap == 0 {
        return false
    }
    i := ProbeTable(&*h, &t, key, key_hash).entry else {
        return false
    }
    if !UpdateEntry(h, &t, i, key_hash, value, attrs) {
        fail vm.RangeError
    }
    return true
}

/// What a remove did (the storage half of OrdinaryDelete, ECMA-262 10.1.10.1, esid sec-ordinarydelete).
export enum RemoveResult {
    /// 2. The key was absent: the delete succeeds.
    Absent
    /// 3. The entry was configurable and is removed.
    Removed
    /// 4. The entry is non-configurable and stays.
    Refused
}

/// Removes `key` from table `r` unless it is non-configurable once the owner's shape flags `flags` apply (S10: a
/// sealed or frozen object's entries are non-configurable, EffectiveAttrs), in one probe sequence; bumps the version
/// (S7). Compacts in place when tombstones exceed half the used entries (coll's TableDelete).
export TableRemove(h: mut ObjectHeap, r: &TableRef, key: u64, key_hash: u32, flags: u16): vm.Error!RemoveResult {
    t := ViewTable(&*h, r.idx)
    if t.cap == 0 {
        return RemoveResult.Absent
    }
    pr := ProbeTable(&*h, &t, key, key_hash)
    i := pr.entry else {
        return RemoveResult.Absent
    }
    attrs := Trunc[u8](t.Slot(&*h, EntrySlot(t.cap, i) +% 2) >> 32)
    if (shape.EffectiveAttrs(flags, attrs) & shape.AttrConfigurable) == 0 {
        return RemoveResult.Refused
    }
    if !WriteEntry(h, &t, i, word.Undefined, word.Undefined, 0, false) {
        fail vm.RangeError
    }
    live := TableLive(&*h, &t) -% 1
    used := TableUsed(&*h, &t)
    if !t.SetRaw(&*h, TSlotBuckets +% pr.bucket, u64(coll.TombstoneBucket)) || !SetCounts(&*h, &t, live, used) || !BumpVersion(&*h, &t) {
        fail vm.RangeError
    }
    if (u64(used) -% u64(live)) *% 2 > u64(used) {
        _ = try CompactTable(h, &t, used)
    }
    return RemoveResult.Removed
}
