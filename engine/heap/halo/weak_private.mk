// Why: WeakMap, WeakSet, WeakRef, FinalizationRegistry, and weak symbols require ephemeron fixed-point marking and dead-entry clearing during old-space cycles.
// What: WeakTableDesc, FrTableDesc, WeakLists, OldCycle weak cleanup methods, layout/type constants, and weak table read/clear helpers.
// How: collects weak objects during marking, iterates ephemeron fixed points (switching from linear rounds to key-indexed propagation on deep chains), clears dead weak entries and updates tombstone counts, and queues FinalizationRegistry cleanup cells.

import cage
import cx
import trusted
import word

// Weak references, ephemerons, and FinalizationRegistry handling for old-space marking cycles,
// FinalizationRegistry handling for old-space marking cycles, shared backing-table helpers,
// and per-cycle `WeakLists` (with O(1) `coll.HeapBitset` + hash-chain WK7 edge deduplication).
//
// Matching constants from oct_object.cell, oct_object.elements, and oct_exec.builtins.collections
// (oct_heap sits below oct_object, so numbers are mirrored here and cross-checked in tests):
//   InstanceWeakMap = 24, InstanceWeakSet = 25, InstanceWeakRef = 26, InstanceFinalizationRegistry = 27
//   LayoutAnyStore = 254

/// Instance type id for `WeakMap` (`oct_object.cell`).
export const WeakMapType: u16 = 24
/// Instance type id for `WeakSet` (`oct_object.cell`).
export const WeakSetType: u16 = 25
/// Instance type id for `WeakRef` (`oct_object.cell`).
export const WeakRefType: u16 = 26
/// Instance type id for `FinalizationRegistry` (`oct_object.cell`).
export const FinalizationRegistryType: u16 = 27

/// Layout id of a `LayoutAnyStore` elements store cell (oct_object.elements).
export const AnyStoreLayout: u32 = 254

/// WeakRef field offset of `[[WeakRefTarget]]`.
export const OffWeakRefTarget: u64 = cage.ObjectHeaderBytes
/// Minimum byte size of an `InstanceWeakRef` cell.
export const WeakRefMinBytes: u64 = 24

/// FinalizationRegistry field offset of `[[CleanupCallback]]`.
export const OffFrCallback: u64 = cage.ObjectHeaderBytes
/// FinalizationRegistry field offset of raw metadata (queued bit + pending count).
export const OffFrMeta: u64 = cage.ObjectHeaderBytes +% 8
/// Minimum byte size of an `InstanceFinalizationRegistry` cell.
export const FrMinBytes: u64 = 32
/// Low 32-bit mask of pending cleanup count inside `OffFrMeta`.
export const FrPendingMask: u64 = 0xFFFF_FFFF
/// Flag bit in `OffFrMeta` marking that a cleanup job is currently queued.
export const FrQueuedBit: u64 = u64(1) << 63

/// LayoutAnyStore header offsets used by weak tables (oct_object.elements/store.mk).
export const OffStoreCapacity: u64 = 12
/// Unused high 32 bits of word 2 (+20, raw) storing the owning weak collection's cage index.
export const OffTableOwner: u64 = 20
/// Byte size of the `LayoutAnyStore` header preceding element slots.
export const StoreHeaderBytes: u64 = 24

/// Tag stored in `aux8` of a `LayoutAnyStore` cell that backs a weak structure (0 = normal Array store).
export const WeakTableKindNone: u8 = 0
/// Weak table `aux8` tag for `WeakMap`.
export const WeakTableKindMap: u8 = 1
/// Weak table `aux8` tag for `WeakSet`.
export const WeakTableKindSet: u8 = 2
/// Weak table `aux8` tag for `FinalizationRegistry`.
export const WeakTableKindFr: u8 = 3

/// WeakSet entry stride in value slots (`key, meta`).
export const WStrideSet: u32 = 2
/// WeakMap entry stride in value slots (`key, value, meta`).
export const WStrideMap: u32 = 3
const WSlotLive: u32 = 0
const WSlotUsed: u32 = 1
const WSlotBuckets: u32 = 2
const WEmptyBucket: i32 = -1
const WTombstoneBucket: i32 = -2

/// FinalizationRegistry backing table constants (oct_exec.builtins.collections/weak_ref.mk).
const FrSlotUsed: u32 = 0
const FrSlotActive: u32 = 1
const FrSlotEntries: u32 = 2
const FrStride: u32 = 4
/// FinalizationRegistry entry state: free slot.
export const FrStateFree: i32 = 0
/// FinalizationRegistry entry state: live active registration.
export const FrStateLive: i32 = 1
/// FinalizationRegistry entry state: target died, cleanup pending.
export const FrStatePending: i32 = 2

/// WK2 / WK4: maximum linear scan rounds before switching to the key-indexed waiting table.
const MaxLinearEphemeronRounds: int = 4

/// Bloom filter word count & bit mask for `WeakLists.wk7_bits` (4,096 bits = 64 x u64 O(1) dedup fast filter).
const Wk7BloomWords: int = 64
const Wk7BloomMask: u32 = 4095

/// Returns true iff `inst` is one of the four weak instance types.
export IsWeakInstanceType(inst: u16): bool {
    return inst >= WeakMapType && inst <= FinalizationRegistryType
}

/// Edge in the key-indexed ephemeron waiting table (WK2 / WK4): `val_idx` waits on its bucket's key.
struct EphemeronEdge {
    val_idx: u32
    next: int
}

/// Open-addressed `u32 -> int` map over arena `List`s (key 0 = empty; `val < 0` = removed/absent).
/// Uses `List`s rather than `Map` so `OldCycle` carries only `List` loans (compatible with `AttachExternalRequests`).
view struct U32IntTable {
    keys: List[u32]
    vals: List[int]
    used: List[int]
    tmp_keys: List[u32]
    tmp_vals: List[int]
    count: int
}

U32IntTable.New(a: &Arena): U32IntTable from a {
    return U32IntTable(
        keys: List[u32].New(a),
        vals: List[int].New(a),
        used: List[int].New(a),
        tmp_keys: List[u32].New(a),
        tmp_vals: List[int].New(a),
        count: 0,
    )
}

U32IntTable.Clear(mut self) {
    ks := self.keys.ItemsMut()
    vs := self.vals.ItemsMut()
    for slot in self.used.Items() {
        ks[slot] = 0
        vs[slot] = -1
    }
    self.used.Clear()
    self.count = 0
}

U32IntTable.Done(self) {
    U32IntTable(keys, vals, used, tmp_keys, tmp_vals, count) := self
    _ = count
    _ = keys.Done()
    _ = vals.Done()
    _ = used.Done()
    _ = tmp_keys.Done()
    _ = tmp_vals.Done()
}

HashKey32(k: u32): u32 {
    x := (k ^ (k >> 16)) *% 0x45D9_F3B
    return x ^ (x >> 16)
}

HashWk7Edge(wm_idx: u32, key_idx: u32, val: word.Value): u32 {
    var x := u64(wm_idx) *% 0x9E37_79B9_7F4A_7C15
    x = (x ^ u64(key_idx)) *% 0xBF58_476D_1CE4_E5B9
    x = (x ^ u64(val)) *% 0x94D0_49BB_1331_11EB
    h := Trunc[u32](x ^ (x >> 32))
    return if h == 0 { 1 } else { h }
}

U32IntTable.EnsureCap(mut self): bool {
    cap := self.keys.Len()
    if cap != 0 && (self.count + 1) * 2 <= cap {
        return true
    }
    new_cap := if cap == 0 { 64 } else { cap * 2 }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
    for slot in self.used.Items() {
        k := self.keys.Items()[slot]
        v := self.vals.Items()[slot]
        if k != 0 && v >= 0 {
            self.tmp_keys.Push(k) else {
                return false
            }
            self.tmp_vals.Push(v) else {
                return false
            }
        }
    }
    self.keys.Clear()
    self.vals.Clear()
    self.keys.Resize(new_cap, 0) else {
        self.vals.Clear()
        self.used.Clear()
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        self.count = 0
        return false
    }
    self.vals.Resize(new_cap, -1) else {
        self.keys.Clear()
        self.vals.Clear()
        self.used.Clear()
        self.tmp_keys.Clear()
        self.tmp_vals.Clear()
        self.count = 0
        return false
    }
    self.used.Clear()
    self.count = 0
    mask := Trunc[u32](new_cap - 1)
    nks := self.keys.ItemsMut()
    nvs := self.vals.ItemsMut()
    for i in 0..self.tmp_keys.Len() {
        k := self.tmp_keys.Items()[i]
        v := self.tmp_vals.Items()[i]
        var s := HashKey32(k) & mask
        for nks[Cast[int](s)] != 0 {
            s = (s +% 1) & mask
        }
        si := Cast[int](s)
        nks[si] = k
        nvs[si] = v
        self.count += 1
        self.used.Push(si) else {}
    }
    self.tmp_keys.Clear()
    self.tmp_vals.Clear()
    return true
}

U32IntTable.Get(&self, key: u32): int {
    cap := self.keys.Len()
    if cap == 0 || key == 0 {
        return -1
    }
    mask := Trunc[u32](cap - 1)
    var s := HashKey32(key) & mask
    ks := self.keys.Items()
    vs := self.vals.Items()
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == key {
            return vs[si]
        }
        if k == 0 {
            return -1
        }
        s = (s +% 1) & mask
    }
    return -1
}

U32IntTable.Has(&self, key: u32): bool {
    return self.Get(key) >= 0
}

U32IntTable.Set(mut self, key: u32, val: int) {
    if key == 0 || !self.EnsureCap() {
        return
    }
    cap := self.keys.Len()
    mask := Trunc[u32](cap - 1)
    var s := HashKey32(key) & mask
    ks := self.keys.ItemsMut()
    vs := self.vals.ItemsMut()
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == key {
            vs[si] = val
            return
        }
        if k == 0 {
            ks[si] = key
            vs[si] = val
            self.count += 1
            self.used.Push(si) else {}
            return
        }
        s = (s +% 1) & mask
    }
}

/// Clears `key`'s value to `-1` while keeping `keys[slot]` intact so probe chains never break.
U32IntTable.ClearKey(mut self, key: u32) {
    cap := self.keys.Len()
    if cap == 0 || key == 0 {
        return
    }
    mask := Trunc[u32](cap - 1)
    var s := HashKey32(key) & mask
    ks := self.keys.Items()
    vs := self.vals.ItemsMut()
    for _ in 0..cap {
        si := Cast[int](s)
        k := ks[si]
        if k == key {
            vs[si] = -1
            return
        }
        if k == 0 {
            return
        }
        s = (s +% 1) & mask
    }
}

/// Key-indexed waiting table for O(entries + edges) ephemeron convergence after 4 linear rounds (WK2, WK4).
view struct EphemeronWaitIndex {
    head: U32IntTable
    edges: List[EphemeronEdge]
    ready: List[u32]
}

EphemeronWaitIndex.New(a: &Arena): EphemeronWaitIndex from a {
    return EphemeronWaitIndex(
        head: U32IntTable.New(a),
        edges: List[EphemeronEdge].New(a),
        ready: List[u32].New(a),
    )
}

EphemeronWaitIndex.Clear(mut self) {
    self.head.Clear()
    self.edges.Clear()
    self.ready.Clear()
}

EphemeronWaitIndex.Done(self) {
    EphemeronWaitIndex(head, edges, ready) := self
    head.Done()
    _ = edges.Done()
    _ = ready.Done()
}

EphemeronWaitIndex.AddEdge(mut self, key_idx: u32, val_idx: u32) {
    prev := self.head.Get(key_idx)
    edge_idx := self.edges.Len()
    self.edges.Push(EphemeronEdge(val_idx: val_idx, next: prev)) else {
        return
    }
    self.head.Set(key_idx, edge_idx)
}

EphemeronWaitIndex.OnKeyLive(mut self, key_idx: u32) {
    var cur := self.head.Get(key_idx)
    if cur < 0 {
        return
    }
    self.head.ClearKey(key_idx)
    for cur >= 0 {
        e := self.edges.Items()[cur]
        self.ready.Push(e.val_idx) else {
            return
        }
        cur = e.next
    }
}

/// Deferred WeakMap entry whose public key `key_idx` was not yet marked during local marking.
struct Wk7DeferredEdge {
    wm_idx: u32
    key_idx: u32
    val: word.Value
}

/// Per-cycle weak object & ephemeron tracking owned by `OldCycle` (WK1-WK3, WK6, WK7).
linear view struct WeakLists {
    weak_maps: List[u32]
    weak_sets: List[u32]
    weak_refs: List[u32]
    frs: List[u32]
    seen_obj: U32IntTable
    tracked_tables: U32IntTable
    tracked_list: List[u32]
    pending_cleanups: List[u32]
    eph: EphemeronWaitIndex
    eph_active: bool
    wk7_pending: List[Wk7DeferredEdge]
    wk7_bits: List[u64]
    wk7_head: U32IntTable
    wk7_next: List[int]
    wk7_cycle: u32
}

WeakLists.New(a: &Arena): WeakLists from a {
    return WeakLists(
        weak_maps: List[u32].New(a),
        weak_sets: List[u32].New(a),
        weak_refs: List[u32].New(a),
        frs: List[u32].New(a),
        seen_obj: U32IntTable.New(a),
        tracked_tables: U32IntTable.New(a),
        tracked_list: List[u32].New(a),
        pending_cleanups: List[u32].New(a),
        eph: EphemeronWaitIndex.New(a),
        eph_active: false,
        wk7_pending: List[Wk7DeferredEdge].New(a),
        wk7_bits: List[u64].New(a),
        wk7_head: U32IntTable.New(a),
        wk7_next: List[int].New(a),
        wk7_cycle: 0,
    )
}

WeakLists.HasWk7Bit(&self, bit: u32): bool {
    if self.wk7_bits.Len() < Wk7BloomWords {
        return false
    }
    w := Cast[int](bit >> 6)
    return (self.wk7_bits.Items()[w] & (u64(1) << u64(bit & 63))) != 0
}

WeakLists.SetWk7Bit(mut self, bit: u32) {
    if self.wk7_bits.Len() < Wk7BloomWords {
        self.wk7_bits.Resize(Wk7BloomWords, 0) else {
            return
        }
    }
    w := Cast[int](bit >> 6)
    self.wk7_bits.ItemsMut()[w] = self.wk7_bits.Items()[w] | (u64(1) << u64(bit & 63))
}

WeakLists.ClearWk7Deferred(mut self) {
    self.wk7_pending.Clear()
    for i in 0..self.wk7_bits.Len() {
        self.wk7_bits.ItemsMut()[i] = 0
    }
    self.wk7_head.Clear()
    self.wk7_next.Clear()
}

WeakLists.RebuildWk7Index(mut self) {
    for i in 0..self.wk7_bits.Len() {
        self.wk7_bits.ItemsMut()[i] = 0
    }
    self.wk7_head.Clear()
    self.wk7_next.Clear()
    n := self.wk7_pending.Len()
    for i in 0..n {
        e := self.wk7_pending.Items()[i]
        h := HashWk7Edge(e.wm_idx, e.key_idx, e.val)
        prev := self.wk7_head.Get(h)
        self.wk7_next.Push(prev) else {
            return
        }
        self.wk7_head.Set(h, i)
        self.SetWk7Bit(h & Wk7BloomMask)
    }
}

WeakLists.ClearForCycle(mut self) {
    self.seen_obj.Clear()
    self.tracked_tables.Clear()
    self.weak_maps.Clear()
    self.weak_sets.Clear()
    self.weak_refs.Clear()
    self.frs.Clear()
    self.tracked_list.Clear()
    self.eph.Clear()
    self.eph_active = false
    self.ClearWk7Deferred()
    self.wk7_cycle = 0
}

WeakLists.Done(self) {
    WeakLists(weak_maps, weak_sets, weak_refs, frs, seen_obj, tracked_tables, tracked_list, pending_cleanups, eph, eph_active, wk7_pending, wk7_bits, wk7_head, wk7_next, wk7_cycle) := self
    _ = eph_active
    _ = wk7_cycle
    eph.Done()
    _ = wk7_pending.Done()
    _ = wk7_bits.Done()
    wk7_head.Done()
    _ = wk7_next.Done()
    _ = weak_maps.Done()
    _ = weak_sets.Done()
    _ = weak_refs.Done()
    _ = frs.Done()
    seen_obj.Done()
    tracked_tables.Done()
    _ = tracked_list.Done()
    _ = pending_cleanups.Done()
}

/// Records a deferred WK7 WeakMap edge in O(1) amortized time using bitset + hash bucket chains.
WeakLists.RecordWk7Deferred(mut self, wm_idx: u32, key_idx: u32, val: word.Value) {
    h := HashWk7Edge(wm_idx, key_idx, val)
    bit := h & Wk7BloomMask
    if self.HasWk7Bit(bit) {
        var cur := self.wk7_head.Get(h)
        for cur >= 0 && cur < self.wk7_pending.Len() {
            e := self.wk7_pending.Items()[cur]
            if e.wm_idx == wm_idx && e.key_idx == key_idx && e.val == val {
                return
            }
            cur = self.wk7_next.Items()[cur]
        }
    }
    idx := self.wk7_pending.Len()
    self.wk7_pending.Push(Wk7DeferredEdge(wm_idx: wm_idx, key_idx: key_idx, val: val)) else {
        return
    }
    prev := self.wk7_head.Get(h)
    self.wk7_next.Push(prev) else {
        _ = self.wk7_pending.Pop()
        return
    }
    self.wk7_head.Set(h, idx)
    self.SetWk7Bit(bit)
}

WeakLists.RecordWeakObject(mut self, inst: u16, idx: u32) {
    if self.seen_obj.Has(idx) {
        return
    }
    self.seen_obj.Set(idx, 1)
    if inst == WeakMapType {
        self.weak_maps.Push(idx) else {}
    } else if inst == WeakSetType {
        self.weak_sets.Push(idx) else {}
    } else if inst == WeakRefType {
        self.weak_refs.Push(idx) else {}
    } else if inst == FinalizationRegistryType {
        self.frs.Push(idx) else {}
    }
}

WeakLists.RecordTrackedTable(mut self, tbl: u32) {
    if !self.tracked_tables.Has(tbl) {
        self.tracked_tables.Set(tbl, 1)
        self.tracked_list.Push(tbl) else {}
    }
}

WeakLists.IsTrackedTable(&self, tbl: u32): bool {
    return self.tracked_tables.Has(tbl)
}

WeakLists.QueuePendingCleanup(mut self, fr_idx: u32) {
    self.pending_cleanups.Push(fr_idx) else {}
}

/// Returns the number of FinalizationRegistry objects awaiting job enqueueing.
export OldCycle.PendingCleanupCount(&self): int {
    return self.weak.pending_cleanups.Len()
}

/// Drains pending FinalizationRegistry cage indices into `out` so the runtime can enqueue cleanup jobs (WK6).
export OldCycle.TakePendingCleanups(mut self, out: mut List[u32]) {
    for fr_idx in self.weak.pending_cleanups.Items() {
        out.Push(fr_idx) else {
            break
        }
    }
    self.weak.pending_cleanups.Clear()
}

// ---- Shared backing table view helpers ----

/// Parsed layout descriptor for a `WeakMap` or `WeakSet` backing table (`LayoutAnyStore`).
export struct WeakTableDesc {
    /// Cage index of the backing table cell.
    export idx: u32
    /// Maximum entry capacity.
    export ecap: u32
    /// Entry stride in 8-byte slots (`WStrideSet` or `WStrideMap`).
    export stride: u32
    /// Total byte size of the backing table cell.
    export size: u64
}

/// Byte offset inside a `LayoutAnyStore` cell of logical slot `s`.
export WeakSlotOff(s: u32): u64 {
    return StoreHeaderBytes +% (u64(s) << 3)
}

/// First slot index of entry `i` in a `WeakMap`/`WeakSet` backing table of `ecap` and `stride`.
export WeakEntrySlot(ecap: u32, stride: u32, i: u32): u32 {
    return WSlotBuckets +% (2 *% ecap) +% (stride *% i)
}

/// Validates and decodes the `WeakMap`/`WeakSet` backing table cell `tbl` bounded by `limit`.
export ReadWeakTableDesc(c: &cage.Cage, bt: &trusted.BlockTable, tbl: u32, stride: u32, limit: u32): ?WeakTableDesc {
    if tbl == 0 {
        return none
    }
    hdr := bt.ReadCell(c, tbl, StoreHeaderBytes) else {
        return none
    }
    if hdr.U32(cage.OffShapeId) != AnyStoreLayout {
        return none
    }
    slots := hdr.U32(OffStoreCapacity)
    denom := 2 +% stride
    if slots < WSlotBuckets {
        return none
    }
    ecap := (slots -% WSlotBuckets) / denom
    if ecap == 0 || WSlotBuckets +% (denom *% ecap) != slots {
        return none
    }
    size := StoreHeaderBytes +% (u64(slots) << 3)
    if size -% 1 >= (u64(limit -% tbl) << 3) {
        return none
    }
    return some(WeakTableDesc(idx: tbl, ecap: ecap, stride: stride, size: size))
}

/// Loads value slot `s` from weak backing table `t`.
export LoadWeakSlot(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, s: u32): word.Value {
    return bt.CellLoadValue(c, t.idx, t.size, WeakSlotOff(s))
}

StoreWeakSlot(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, s: u32, v: word.Value): bool {
    return bt.CellStoreValue(c, t.idx, t.size, WeakSlotOff(s), v)
}

LoadWeakInt32(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, s: u32, fallback: i32): i32 {
    w := LoadWeakSlot(c, bt, t, s)
    return if word.IsInt32(w) { word.UnboxInt32(w) } else { fallback }
}

StoreWeakInt32(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, s: u32, n: i32): bool {
    return StoreWeakSlot(c, bt, t, s, word.BoxInt32(n))
}

/// Returns the clamped count of used entry slots in weak table `t`.
export WeakUsedCount(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc): u32 {
    n := LoadWeakInt32(c, bt, t, WSlotUsed, 0)
    if n <= 0 {
        return 0
    }
    u := Cast[u32](n)
    return if u > t.ecap { t.ecap } else { u }
}

WeakLiveCount(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc): u32 {
    n := LoadWeakInt32(c, bt, t, WSlotLive, 0)
    return if n <= 0 { 0 } else { Cast[u32](n) }
}

WeakEntryHash(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, i: u32): u32 {
    meta_off: u32 = if t.stride == WStrideMap { 2 } else { 1 }
    w := LoadWeakSlot(c, bt, t, WeakEntrySlot(t.ecap, t.stride, i) +% meta_off)
    return if word.IsInt32(w) { Trunc[u32](w) } else { 0 }
}

/// Writes `WTombstoneBucket` into the hash bucket pointing to entry `entry_idx` (whose hash is `key_hash`).
TombstoneWeakBucket(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, entry_idx: u32, key_hash: u32) {
    mask := t.ecap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](t.ecap *% 2) {
        slot := LoadWeakInt32(c, bt, t, WSlotBuckets +% b, WEmptyBucket)
        if slot == WEmptyBucket {
            return
        }
        if slot >= 0 && Cast[u32](slot) == entry_idx {
            _ = StoreWeakInt32(c, bt, t, WSlotBuckets +% b, WTombstoneBucket)
            return
        }
        b = (b +% 1) & mask
    }
}

/// Compacts live entries in `t` to `0..dst` and rebuilds the open-addressed bucket table cleanly (WK3, WK4).
CompactWeakTableInHalo(c: &cage.Cage, bt: &trusted.BlockTable, t: &WeakTableDesc, used: u32): u32 {
    meta_off: u32 = if t.stride == WStrideMap { 2 } else { 1 }
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        ss := WeakEntrySlot(t.ecap, t.stride, src)
        ek := LoadWeakSlot(c, bt, t, ss)
        if !word.IsUndefined(ek) {
            if dst != src {
                ds := WeakEntrySlot(t.ecap, t.stride, dst)
                _ = StoreWeakSlot(c, bt, t, ds, ek)
                if t.stride == WStrideMap {
                    _ = StoreWeakSlot(c, bt, t, ds +% 1, LoadWeakSlot(c, bt, t, ss +% 1))
                    _ = StoreWeakSlot(c, bt, t, ss +% 1, word.Undefined)
                }
                _ = StoreWeakSlot(c, bt, t, ds +% meta_off, LoadWeakSlot(c, bt, t, ss +% meta_off))
                _ = StoreWeakSlot(c, bt, t, ss, word.Undefined)
                _ = StoreWeakSlot(c, bt, t, ss +% meta_off, word.Undefined)
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    mask := t.ecap *% 2 -% 1
    var b: u32 = 0
    for b <= mask {
        _ = StoreWeakInt32(c, bt, t, WSlotBuckets +% b, WEmptyBucket)
        b = b +% 1
    }
    var i: u32 = 0
    for i < dst {
        h := WeakEntryHash(c, bt, t, i)
        var at := h & mask
        for _ in 0..Cast[int](t.ecap *% 2) {
            if LoadWeakInt32(c, bt, t, WSlotBuckets +% at, WEmptyBucket) == WEmptyBucket {
                _ = StoreWeakInt32(c, bt, t, WSlotBuckets +% at, Trunc[i32](u64(i)))
                break
            }
            at = (at +% 1) & mask
        }
        i = i +% 1
    }
    _ = StoreWeakInt32(c, bt, t, WSlotLive, Trunc[i32](u64(dst)))
    _ = StoreWeakInt32(c, bt, t, WSlotUsed, Trunc[i32](u64(dst)))
    return dst
}

/// Parsed layout descriptor for a `FinalizationRegistry` backing table (`LayoutAnyStore`).
export struct FrTableDesc {
    /// Cage index of the backing table cell.
    export idx: u32
    /// Maximum entry capacity.
    export ecap: u32
    /// Total byte size of the backing table cell.
    export size: u64
}

/// First slot index of entry `i` in a `FinalizationRegistry` backing table.
export FrEntrySlot(i: u32): u32 {
    return FrSlotEntries +% (FrStride *% i)
}

/// Validates and decodes the `FinalizationRegistry` backing table cell `tbl` bounded by `limit`.
export ReadFrTableDesc(c: &cage.Cage, bt: &trusted.BlockTable, tbl: u32, limit: u32): ?FrTableDesc {
    if tbl == 0 {
        return none
    }
    hdr := bt.ReadCell(c, tbl, StoreHeaderBytes) else {
        return none
    }
    if hdr.U32(cage.OffShapeId) != AnyStoreLayout {
        return none
    }
    slots := hdr.U32(OffStoreCapacity)
    if slots < FrSlotEntries {
        return none
    }
    ecap := (slots -% FrSlotEntries) / FrStride
    if ecap == 0 || FrSlotEntries +% (FrStride *% ecap) != slots {
        return none
    }
    size := StoreHeaderBytes +% (u64(slots) << 3)
    if size -% 1 >= (u64(limit -% tbl) << 3) {
        return none
    }
    return some(FrTableDesc(idx: tbl, ecap: ecap, size: size))
}

/// Loads value slot `s` from `FinalizationRegistry` backing table `t`.
export LoadFrSlot(c: &cage.Cage, bt: &trusted.BlockTable, t: &FrTableDesc, s: u32): word.Value {
    return bt.CellLoadValue(c, t.idx, t.size, WeakSlotOff(s))
}

StoreFrSlot(c: &cage.Cage, bt: &trusted.BlockTable, t: &FrTableDesc, s: u32, v: word.Value): bool {
    return bt.CellStoreValue(c, t.idx, t.size, WeakSlotOff(s), v)
}

/// Returns the clamped count of used entry slots in `FinalizationRegistry` backing table `t`.
export FrUsedCount(c: &cage.Cage, bt: &trusted.BlockTable, t: &FrTableDesc): u32 {
    w := LoadFrSlot(c, bt, t, FrSlotUsed)
    if !word.IsInt32(w) {
        return 0
    }
    n := word.UnboxInt32(w)
    if n <= 0 {
        return 0
    }
    u := Cast[u32](n)
    return if u > t.ecap { t.ecap } else { u }
}

/// Reads the entry state (`FrStateFree`, `FrStateLive`, or `FrStatePending`) of entry `i`.
export FrStateAt(c: &cage.Cage, bt: &trusted.BlockTable, t: &FrTableDesc, i: u32): i32 {
    w := LoadFrSlot(c, bt, t, FrEntrySlot(i) +% 3)
    return if word.IsInt32(w) { word.UnboxInt32(w) } else { FrStateFree }
}

/// Records `newly_pending` dead-target entries on FinalizationRegistry `fr_idx` and queues cleanup if not queued (WK6).
MarkFrPendingAndQueue(c: &cage.Cage, bt: &trusted.BlockTable, weak: mut WeakLists, fr_idx: u32, newly_pending: u32) {
    if newly_pending == 0 {
        return
    }
    meta := bt.CellLoadValue(c, fr_idx, FrMinBytes, OffFrMeta)
    cur_pending := meta & FrPendingMask
    sum := cur_pending +% u64(newly_pending)
    new_pending := if sum > FrPendingMask { FrPendingMask } else { sum }
    already_queued := (meta & FrQueuedBit) != 0
    next_meta := (meta & ~FrPendingMask) | new_pending | FrQueuedBit
    _ = bt.CellStoreValue(c, fr_idx, FrMinBytes, OffFrMeta, next_meta)
    if !already_queued {
        weak.QueuePendingCleanup(fr_idx)
    }
}

// ---- Old-Space Marking & Clearing (WK1-WK3, WK6) ----

/// True when `w` is considered alive after old-space marking: non-references, nursery cells (younger than snapshot),
/// public/image/foreign cells (WK7, H4), or marked cells in this agent's old-private / mixed blocks.
export IsAliveInOldCycle(c: &cage.Cage, bt: &trusted.BlockTable, owner: u32, w: word.Value): bool {
    if !word.IsReference(w) {
        return true
    }
    idx := word.RefIndex(w)
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return false
    }
    sf := bt.LoadStateFlags(b)
    if sf.state == trusted.BlockStateNursery {
        return true
    }
    if !IsAgentOld(bt, b, sf.state, owner) {
        return true
    }
    if sf.state == trusted.BlockStateMixed {
        if hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) {
            if (hdr.U8(cage.OffGc) & cage.GcPublic) != 0 {
                return true
            }
        } else {
            return false
        }
    }
    return bt.HasMarkBit(idx)
}

/// Computes the open nursery block boundary from `agent_cx.{alloc_top, alloc_limit, cage_base}`.
/// Properly distinguishes an empty newly-opened block (`alloc_top == block_start && alloc_top < alloc_limit`,
/// where `limit = open_top == base`) from a completely filled block (`alloc_top == alloc_limit`).
NurseryOpenBoundary(agent_cx: &cx.Cx, usable_size: u64): (has_open: bool, open_block: u32, open_top: u32) {
    if agent_cx.alloc_top == 0 || agent_cx.cage_base == 0 {
        return (has_open: false, open_block: 0, open_top: 0)
    }
    off := u64(agent_cx.alloc_top) -% agent_cx.cage_base
    if off < cage.NullRegionSize || off > usable_size {
        return (has_open: false, open_block: 0, open_top: 0)
    }
    open_top := Trunc[u32](off >> 3)
    if (open_top & (trusted.GranulesPerBlock -% 1)) != 0 || (agent_cx.alloc_limit != 0 && agent_cx.alloc_top < agent_cx.alloc_limit) {
        return (has_open: true, open_block: open_top >> 12, open_top: open_top)
    }
    return (has_open: false, open_block: 0, open_top: open_top)
}

/// Scans any live nursery blocks belonging to `owner` at `FinishMarking` so weak objects allocated in the nursery
/// during concurrent marking (after StartMarking's promoting collection) are included in WK2/WK3/WK6.
DiscoverNurseryWeakObjects(c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, agent_cx: &cx.Cx, owner: u32, m: mut Marker) {
    ob := NurseryOpenBoundary(agent_cx, c.ObjUsableSize())
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStateNursery && bt.GetDesc(b).owner == owner {
            base := b *% trusted.GranulesPerBlock
            limit := if ob.has_open && b == ob.open_block { ob.open_top } else { base +% trusted.GranulesPerBlock }
            var idx := base
            for idx < limit {
                hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
                    break
                }
                plan := layouts.Plan(&hdr, idx, limit) else {
                    break
                }
                if plan.bytes == 0 {
                    break
                }
                if !plan.filler && IsWeakInstanceType(plan.instance_type) {
                    m.weak.RecordWeakObject(plan.instance_type, idx)
                    if plan.instance_type == FinalizationRegistryType {
                        tbl := bt.CellLoadRef32(c, idx, plan.bytes, cage.OffElements)
                        if tbl != 0 {
                            m.MarkTableCellOnly(idx, tbl)
                            m.MarkFrHeldValues(tbl)
                        }
                    }
                }
                idx = idx +% Trunc[u32](plan.bytes >> 3)
            }
        }
        b = b +% 1
    }
}

/// Runs WK2 ephemeron fixed-point marking and WK3 weak clearing / EvacSlots recording in `FinishMarking`
/// BEFORE any sweep or large-object reclamation runs. Returns additional rescanned blocks.
RunWeakMarkingAndClearing(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    layouts: Layouts,
    agent_cx: &cx.Cx,
    owner: u32,
    m: mut Marker,
    rescan_needed: bool,
): u32 {
    if pgc := m.pub_gc {
        _ = pgc
        if m.pub_cycle != 0 {
            m.weak.wk7_cycle = m.pub_cycle
        }
    }
    var rescanned: u32 = 0
    DiscoverNurseryWeakObjects(c, bt, layouts, agent_cx, owner, mut *m)
    _ = m.Drain(Unbounded)
    if rescan_needed || m.refused != 0 {
        rescanned = rescanned +% m.Rescan(owner)
    }

    // WK2: up to 4 linear rounds over weak_maps.
    var round := 0
    var need_index := false
    for round < MaxLinearEphemeronRounds {
        var changed := false
        var wi := 0
        for wi < m.weak.weak_maps.Len() {
            wm := m.weak.weak_maps.Items()[wi]
            wi += 1
            tbl := bt.CellLoadRef32(c, wm, cage.ObjectHeaderBytes, cage.OffElements)
            td := ReadWeakTableDesc(c, bt, tbl, WStrideMap, OldLimit(bt, tbl)) else {
                continue
            }
            used := WeakUsedCount(c, bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := WeakEntrySlot(td.ecap, WStrideMap, ei)
                ek := LoadWeakSlot(c, bt, &td, es)
                if word.IsReference(ek) {
                    ka := IsWeakKeyAliveForMark(c, bt, owner, m.pub_gc, m.pub_cycle, ek)
                    ev := LoadWeakSlot(c, bt, &td, es +% 1)
                    if word.IsReference(ev) && !IsWeakKeyAliveForMark(c, bt, owner, m.pub_gc, m.pub_cycle, ev).alive {
                        if ka.alive {
                            m.MarkRef(word.RefIndex(ev))
                            changed = true
                        } else if ka.defer_public {
                            m.weak.RecordWk7Deferred(wm, word.RefIndex(ek), ev)
                        }
                    }
                }
                ei = ei +% 1
            }
        }
        if !changed && m.work.Len() == 0 {
            break
        }
        _ = m.Drain(Unbounded)
        if rescan_needed || m.refused != 0 {
            rescanned = rescanned +% m.Rescan(owner)
        }
        round += 1
        if round == MaxLinearEphemeronRounds {
            need_index = true
        }
    }

    // WK2: switch to key-indexed O(entries + edges) algorithm if 4 linear rounds did not converge.
    if need_index {
        m.weak.eph.Clear()
        m.weak.eph_active = true
        var indexed := 0
        for {
            for indexed < m.weak.weak_maps.Len() {
                wm := m.weak.weak_maps.Items()[indexed]
                indexed += 1
                tbl := bt.CellLoadRef32(c, wm, cage.ObjectHeaderBytes, cage.OffElements)
                td := ReadWeakTableDesc(c, bt, tbl, WStrideMap, OldLimit(bt, tbl)) else {
                    continue
                }
                used := WeakUsedCount(c, bt, &td)
                var ei: u32 = 0
                for ei < used {
                    es := WeakEntrySlot(td.ecap, WStrideMap, ei)
                    ek := LoadWeakSlot(c, bt, &td, es)
                    ev := LoadWeakSlot(c, bt, &td, es +% 1)
                    if word.IsReference(ek) && word.IsReference(ev) && !IsWeakKeyAliveForMark(c, bt, owner, m.pub_gc, m.pub_cycle, ev).alive {
                        ka := IsWeakKeyAliveForMark(c, bt, owner, m.pub_gc, m.pub_cycle, ek)
                        if ka.alive {
                            m.MarkRef(word.RefIndex(ev))
                        } else if ka.defer_public {
                            m.weak.RecordWk7Deferred(wm, word.RefIndex(ek), ev)
                        } else {
                            m.weak.eph.AddEdge(word.RefIndex(ek), word.RefIndex(ev))
                        }
                    }
                    ei = ei +% 1
                }
            }
            _ = m.Drain(Unbounded)
            if rescan_needed || m.refused != 0 {
                rescanned = rescanned +% m.Rescan(owner)
            }
            if m.weak.eph.ready.Len() > 0 {
                var ri := 0
                for ri < m.weak.eph.ready.Len() {
                    v_idx := m.weak.eph.ready.Items()[ri]
                    ri += 1
                    m.MarkRef(v_idx)
                }
                m.weak.eph.ready.Clear()
                continue
            }
            if indexed >= m.weak.weak_maps.Len() && m.work.Len() == 0 {
                break
            }
        }
        m.weak.eph_active = false
        m.weak.eph.Clear()
    }

    // WK3: clear dead WeakRef targets and record EvacSlots for surviving ones.
    for wr_idx in m.weak.weak_refs.Items() {
        target := bt.CellLoadValue(c, wr_idx, WeakRefMinBytes, OffWeakRefTarget)
        if !word.IsReference(target) {
            continue
        }
        t_idx := word.RefIndex(target)
        if !IsAliveInOldCycle(c, bt, owner, target) {
            _ = bt.CellStoreValue(c, wr_idx, WeakRefMinBytes, OffWeakRefTarget, word.Undefined)
        } else {
            sf := bt.LoadStateFlags(wr_idx >> 12)
            if IsAgentOld(bt, wr_idx >> 12, sf.state, owner) {
                m.slots.NoteIfCandidate(bt, wr_idx, OffWeakRefTarget, t_idx)
            }
        }
    }

    // WK3: clear dead WeakMap entries, compact if half-empty, and record EvacSlots for surviving keys/values.
    for wm_idx in m.weak.weak_maps.Items() {
        tbl := bt.CellLoadRef32(c, wm_idx, cage.ObjectHeaderBytes, cage.OffElements)
        ClearOldWeakTable(c, bt, tbl, WStrideMap, owner, mut *m.slots)
    }

    // WK3: clear dead WeakSet entries, compact if half-empty, and record EvacSlots for surviving keys.
    for ws_idx in m.weak.weak_sets.Items() {
        tbl := bt.CellLoadRef32(c, ws_idx, cage.ObjectHeaderBytes, cage.OffElements)
        ClearOldWeakTable(c, bt, tbl, WStrideSet, owner, mut *m.slots)
    }

    // WK3 & WK6: transition dead FinalizationRegistry entries to FrStatePending, clear dead tokens, record EvacSlots.
    var fi := 0
    for fi < m.weak.frs.Len() {
        fr_idx := m.weak.frs.Items()[fi]
        fi += 1
        ClearOldFrTable(c, bt, mut *m.weak, fr_idx, owner, mut *m.slots)
    }

    // Clear dead refs from any obsolete grown-away weak tables marked by MarkTableCellOnly earlier in the cycle.
    for tbl in m.weak.tracked_list.Items() {
        raw_owner := bt.CellLoadRef32(c, tbl, StoreHeaderBytes, OffTableOwner)
        is_current := raw_owner != 0 && bt.CellLoadRef32(c, raw_owner, cage.ObjectHeaderBytes, cage.OffElements) == tbl
        if !is_current {
            ClearObsoleteOldTable(c, bt, tbl, owner, mut *m.slots)
        }
    }

    return rescanned
}

ClearObsoleteOldTable(c: &cage.Cage, bt: &trusted.BlockTable, tbl: u32, owner: u32, slots: mut EvacSlots) {
    hdr := bt.ReadCell(c, tbl, StoreHeaderBytes) else {
        return
    }
    if hdr.U32(cage.OffShapeId) != AnyStoreLayout {
        return
    }
    slots_n := hdr.U32(OffStoreCapacity)
    size := StoreHeaderBytes +% (u64(slots_n) << 3)
    if size -% 1 >= (u64(OldLimit(bt, tbl) -% tbl) << 3) {
        return
    }
    sf := bt.LoadStateFlags(tbl >> 12)
    tbl_old := IsAgentOld(bt, tbl >> 12, sf.state, owner)
    var s: u32 = 0
    for s < slots_n {
        off := WeakSlotOff(s)
        w := bt.CellLoadValue(c, tbl, size, off)
        if word.IsReference(w) {
            if !IsAliveInOldCycle(c, bt, owner, w) {
                _ = bt.CellStoreValue(c, tbl, size, off, word.Undefined)
            } else if tbl_old {
                slots.NoteIfCandidate(bt, tbl, off, word.RefIndex(w))
            }
        }
        s = s +% 1
    }
}

ClearOldWeakTable(c: &cage.Cage, bt: &trusted.BlockTable, tbl: u32, stride: u32, owner: u32, slots: mut EvacSlots) {
    td := ReadWeakTableDesc(c, bt, tbl, stride, OldLimit(bt, tbl)) else {
        return
    }
    var used := WeakUsedCount(c, bt, &td)
    var live := WeakLiveCount(c, bt, &td)
    var cleared: u32 = 0
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    var ei: u32 = 0
    for ei < used {
        es := WeakEntrySlot(td.ecap, stride, ei)
        ek := LoadWeakSlot(c, bt, &td, es)
        if !word.IsUndefined(ek) && word.IsReference(ek) && !IsAliveInOldCycle(c, bt, owner, ek) {
            kh := WeakEntryHash(c, bt, &td, ei)
            TombstoneWeakBucket(c, bt, &td, ei, kh)
            _ = StoreWeakSlot(c, bt, &td, es, word.Undefined)
            if stride == WStrideMap {
                _ = StoreWeakSlot(c, bt, &td, es +% 1, word.Undefined)
            }
            _ = StoreWeakSlot(c, bt, &td, es +% meta_off, word.Undefined)
            if live > 0 {
                live = live -% 1
            }
            cleared = cleared +% 1
        }
        ei = ei +% 1
    }
    if cleared > 0 {
        _ = StoreWeakInt32(c, bt, &td, WSlotLive, Trunc[i32](u64(live)))
        if live == 0 || live > used || u64(used -% live) *% 2 >= u64(used) {
            used = CompactWeakTableInHalo(c, bt, &td, used)
        }
    }
    sf := bt.LoadStateFlags(tbl >> 12)
    if !IsAgentOld(bt, tbl >> 12, sf.state, owner) {
        return
    }
    var si: u32 = 0
    for si < used {
        es := WeakEntrySlot(td.ecap, stride, si)
        ek := LoadWeakSlot(c, bt, &td, es)
        if word.IsReference(ek) {
            slots.NoteIfCandidate(bt, tbl, WeakSlotOff(es), word.RefIndex(ek))
        }
        if stride == WStrideMap {
            ev := LoadWeakSlot(c, bt, &td, es +% 1)
            if word.IsReference(ev) {
                slots.NoteIfCandidate(bt, tbl, WeakSlotOff(es +% 1), word.RefIndex(ev))
            }
        }
        si = si +% 1
    }
}

ClearOldFrTable(c: &cage.Cage, bt: &trusted.BlockTable, weak: mut WeakLists, fr_idx: u32, owner: u32, slots: mut EvacSlots) {
    tbl := bt.CellLoadRef32(c, fr_idx, cage.ObjectHeaderBytes, cage.OffElements)
    td := ReadFrTableDesc(c, bt, tbl, OldLimit(bt, tbl)) else {
        return
    }
    used := FrUsedCount(c, bt, &td)
    sf := bt.LoadStateFlags(tbl >> 12)
    tbl_old := IsAgentOld(bt, tbl >> 12, sf.state, owner)
    var newly_pending: u32 = 0
    var i: u32 = 0
    for i < used {
        st := FrStateAt(c, bt, &td, i)
        if st != FrStateFree {
            es := FrEntrySlot(i)
            held := LoadFrSlot(c, bt, &td, es +% 1)
            if tbl_old && word.IsReference(held) {
                slots.NoteIfCandidate(bt, tbl, WeakSlotOff(es +% 1), word.RefIndex(held))
            }
            tok := LoadFrSlot(c, bt, &td, es +% 2)
            if word.IsReference(tok) {
                if !IsAliveInOldCycle(c, bt, owner, tok) {
                    _ = StoreFrSlot(c, bt, &td, es +% 2, word.Undefined)
                } else if tbl_old {
                    slots.NoteIfCandidate(bt, tbl, WeakSlotOff(es +% 2), word.RefIndex(tok))
                }
            }
            if st == FrStateLive {
                target := LoadFrSlot(c, bt, &td, es)
                if word.IsReference(target) {
                    if !IsAliveInOldCycle(c, bt, owner, target) {
                        _ = StoreFrSlot(c, bt, &td, es, word.Undefined)
                        _ = StoreFrSlot(c, bt, &td, es +% 3, word.BoxInt32(FrStatePending))
                        newly_pending = newly_pending +% 1
                    } else if tbl_old {
                        slots.NoteIfCandidate(bt, tbl, WeakSlotOff(es), word.RefIndex(target))
                    }
                }
            }
        }
        i = i +% 1
    }
    MarkFrPendingAndQueue(c, bt, mut *weak, fr_idx, newly_pending)
}
