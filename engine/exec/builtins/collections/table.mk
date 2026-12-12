// Why: Implements the GC-traced ordered hash table backing `Map` and `Set` inside `InstanceInternalOverflow` cells.
// What: `StrideSet`, `StrideMap`, `TSlotLive`..`MaxTableEntries`, `TableCursor`, `TableView`, `ProbeResult`, and ordered table operations.
// How: Stores interleaved entries (`[key, (val,) meta, seq]`) and bucket indices in `InstanceInternalOverflow` with 48-bit monotonic `seq` numbers and `compact_gen` counters so cursors resume in O(1) amortized (O(log n) binary search after compaction) across mutations; implemented directly over overflow cells because `TableStore` views borrow `ObjectHeap`/`Arena`.

import oct_base.coll
import oct_heap.barrier
import oct_heap.cage
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import runtime

const StrideSet: u32 = 3
const StrideMap: u32 = 4

const TSlotLive: u32 = 0
const TSlotUsed: u32 = 1
const TSlotNextSeq: u32 = 2
const TSlotBuckets: u32 = 3

const TLiveBit: u64 = 1 << 40
const SeqBits: u8 = 48
const MaxSeq: u64 = (u64(1) << SeqBits) - 1
const MinTableEntries: u32 = 4
const MaxTableEntries: u32 = 0x0800_0000

// Reuse a grown table if two consecutive batches occupy at least a
// quarter of it. This tolerates a capacity doubling between batches.
const ReuseOccupancyDivisor: u32 = 4

/// Iterator cursor over a collection's ordered table (survives mutation, compaction, growth, and clear).
struct TableCursor {
    hint_idx: u32
    compact_gen: u32
    last_seq: u64
}

/// View of a collection's backing table cell, read once per operation.
struct TableView {
    idx: u32
    cap: u32
    stride: u32
    size: u64
}

/// Slot count of a table with `ecap` entries and `stride` slots per entry.
TableSlots(ecap: u32, stride: u32): u32 {
    return TSlotBuckets +% (2 *% ecap) +% (stride *% ecap)
}

/// Byte size of a table cell with `slots` slots (u64 arithmetic on zero-extended words).
TableBytes(slots: u32): u64 {
    return cell.OverflowCellSize(slots)
}

/// Smallest power-of-two capacity >= max(MinTableEntries, n).
TableCapFor(n: u32): vm.Error!u32 {
    var cap := MinTableEntries
    for cap < n {
        if cap >= MaxTableEntries {
            fail vm.RangeError
        }
        cap = cap << 1
    }
    return cap
}

/// Slot index of entry `i`'s first slot inside a table of `ecap` entries and `stride`.
EntrySlot(ecap: u32, stride: u32, i: u32): u32 {
    return TSlotBuckets +% (2 *% ecap) +% (stride *% i)
}

/// Byte offset of slot `s` inside a table cell.
SlotOff(s: u32): u64 {
    return cell.OverflowSlotOffset(s)
}

/// Metadata slot value for a live entry with hash `key_hash`.
MetaOf(key_hash: u32): u64 {
    return u64(key_hash) | TLiveBit
}

/// Reads the backing table cell index from collection object `col_idx` (0 when empty).
TableRefOf(env: &runtime.Env, col_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, col_idx, CollectionCellBytes, OffTableRef)
}

/// Constructs a `TableView` for backing table cell `tbl_idx` with entry `stride`.
ViewTable(env: &runtime.Env, tbl_idx: u32, stride: u32): TableView {
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, cell.OverflowHeaderBytes, cell.OffOverflowCap)
    denom := 2 +% stride
    cap := if slots < TSlotBuckets { u32(0) } else { (slots -% TSlotBuckets) / denom }
    return TableView(idx: tbl_idx, cap: cap, stride: stride, size: TableBytes(slots))
}

TableSlot(env: &runtime.Env, t: &TableView, s: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, t.idx, t.size, SlotOff(s))
}

SetTableRaw64(env: &runtime.Env, t: &TableView, s: u32, w: u64): bool {
    return env.s.bt.CellStoreValue(env.s.c, t.idx, t.size, SlotOff(s), w)
}

TableLive(env: &runtime.Env, t: &TableView): u32 {
    return Trunc[u32](TableSlot(env, t, TSlotLive))
}

TableUsed(env: &runtime.Env, t: &TableView): u32 {
    used := Trunc[u32](TableSlot(env, t, TSlotUsed))
    return if used > t.cap { t.cap } else { used }
}

TableNextSeq(env: &runtime.Env, t: &TableView): u64 {
    return TableSlot(env, t, TSlotNextSeq)
}

TableCompactGen(env: &runtime.Env, t: &TableView): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, t.idx, t.size, cell.OffOverflowHash)
}

SetTableCompactGen(env: &runtime.Env, t: &TableView, cgen: u32): bool {
    return env.s.bt.CellStoreRef32(env.s.c, t.idx, t.size, cell.OffOverflowHash, cgen)
}

SetTableCounts(env: &runtime.Env, t: &TableView, live: u32, used: u32): bool {
    return SetTableRaw64(env, t, TSlotLive, u64(live)) && SetTableRaw64(env, t, TSlotUsed, u64(used))
}

EntryMeta(env: &runtime.Env, t: &TableView, i: u32): u64 {
    s := EntrySlot(t.cap, t.stride, i)
    meta_off: u32 = if t.stride == StrideMap { 2 } else { 1 }
    return TableSlot(env, t, s +% meta_off)
}

EntrySeq(env: &runtime.Env, t: &TableView, i: u32): u64 {
    s := EntrySlot(t.cap, t.stride, i)
    seq_off: u32 = if t.stride == StrideMap { 3 } else { 2 }
    return TableSlot(env, t, s +% seq_off)
}

EntryKey(env: &runtime.Env, t: &TableView, i: u32): word.Value {
    return TableSlot(env, t, EntrySlot(t.cap, t.stride, i))
}

EntryVal(env: &runtime.Env, t: &TableView, i: u32): word.Value {
    return TableSlot(env, t, EntrySlot(t.cap, t.stride, i) +% 1)
}

/// Live entry count of collection `col_idx` (0 if unallocated).
CollectionSize(env: &runtime.Env, col_idx: u32, stride: u32): u32 {
    tbl_idx := TableRefOf(env, col_idx)
    if tbl_idx == 0 {
        return 0
    }
    t := ViewTable(env, tbl_idx, stride)
    return TableLive(env, &t)
}

/// Allocates a new `Map` or `Set` object cell in `t[out_slot]` whose prototype is `t[proto_slot]` (or `default_proto`).
NewCollectionCell(env: mut runtime.Env, t: &runtime.Temps, out_slot: u64, proto_slot: u64, instance_type: u16, default_proto: realm.IntrinsicId): bool {
    proto := t.Load(&*env.vs, proto_slot)
    var key := realm.EncodeIntrinsicProto(default_proto)
    var owner: u32 = 0
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(default_proto) {
        var h := runtime.HeapOf(mut *env.s)
        info := runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot))) else {
            _ = runtime.InternalIn(env)
            return false
        }
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(instance_type, key, 0, 2, env.realm.Subspace(), owner)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.StoreRaw32(o.idx, o.size, OffTableRef, 0) || !h.StoreRaw32(o.idx, o.size, OffAux32, 0) || !h.StoreRaw64(o.idx, o.size, OffColTag, TagCollection) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

/// Allocates a fresh backing table cell of `ecap` entries (`stride`), carrying `next_seq` and `compact_gen`.
AllocTableCell(env: mut runtime.Env, ecap: u32, stride: u32, next_seq: u64, compact_gen: u32): ?TableView {
    slots := TableSlots(ecap, stride)
    size := TableBytes(slots)
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(size, cell.InternalShapeOverflowStore, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tv := TableView(idx: idx, cap: ecap, stride: stride, size: size)
    if !h.StoreRaw32(idx, size, cell.OffOverflowHash, compact_gen) || !h.StoreRaw32(idx, size, cell.OffOverflowCap, slots) {
        _ = runtime.InternalIn(env)
        return none
    }
    if !h.StoreRaw64(idx, size, SlotOff(TSlotLive), 0) || !h.StoreRaw64(idx, size, SlotOff(TSlotUsed), 0) || !h.StoreRaw64(idx, size, SlotOff(TSlotNextSeq), next_seq) {
        _ = runtime.InternalIn(env)
        return none
    }
    // The cell is not published yet and Undefined has no outgoing edge.
    first := EntrySlot(ecap, stride, 0)
    if !env.s.bt.FillRawSlots(env.s.c, idx, size, SlotOff(TSlotBuckets), first -% TSlotBuckets, u64(coll.EmptyBucket)) ||
        !env.s.bt.FillRawSlots(env.s.c, idx, size, SlotOff(first), slots -% first, word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(tv)
}

/// Outcome of probing table `t` for prepared key `key` with `key_hash`.
struct ProbeResult {
    entry: ?u32
    bucket: u32
}

/// Probes table `t` for prepared `key` (hash `key_hash`): no allocation.
ProbeTable(env: &runtime.Env, t: &TableView, key: word.Value, key_hash: u32): ProbeResult {
    r := env.s.bt.ReadCell(env.s.c, t.idx, t.size) else { return ProbeResult(entry: none, bucket: 0) }
    return ProbeSlots(env, t, &r, key, key_hash)
}

ProbeSlots(env: &runtime.Env, t: &TableView, r: &trusted.CellReader, key: word.Value, key_hash: u32): ProbeResult {
    if TableCount(r, TSlotUsed) & DirectIndex != 0 {
        return DirectProbe(r, key, t.cap)
    }
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    var free: ?u32 = none
    for _ in 0..Cast[int](t.cap *% 2) {
        slot := Trunc[u32](r.Value(SlotOff(TSlotBuckets +% b)))
        if slot == coll.EmptyBucket {
            return ProbeResult(entry: none, bucket: free else { b })
        }
        if slot == coll.TombstoneBucket {
            if free.IsNone() {
                free = some(b)
            }
        } else if slot < t.cap {
            es := EntrySlot(t.cap, t.stride, slot)
            meta := r.Value(SlotOff(es +% t.stride -% 2))
            if (meta & TLiveBit) != 0 && Trunc[u32](meta) == key_hash && SameValueZero(env, r.Value(SlotOff(es)), key) {
                return ProbeResult(entry: some(slot), bucket: b)
            }
        }
        b = (b +% 1) & mask
    }
    return ProbeResult(entry: none, bucket: free else { b })
}

/// First empty bucket for `key_hash` in a freshly packed table.
FreeBucket(env: &runtime.Env, t: &TableView, key_hash: u32): ?u32 {
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](t.cap *% 2) {
        if Trunc[u32](TableSlot(env, t, TSlotBuckets +% b)) == coll.EmptyBucket {
            return some(b)
        }
        b = (b +% 1) & mask
    }
    return none
}

// Only the bucket indices are raw. The adjacent entries hold traced keys and values.
ResetBuckets(env: &runtime.Env, t: &TableView): bool {
    return env.s.bt.FillRawSlots(env.s.c, t.idx, t.size, SlotOff(TSlotBuckets), t.cap *% 2, u64(coll.EmptyBucket))
}

/// Rebuilds all buckets for compacted live entries `0..live`.
ReindexBuckets(env: &runtime.Env, t: &TableView, live: u32): bool {
    if !ResetBuckets(env, t) {
        return false
    }
    var i: u32 = 0
    for i < live {
        h := Trunc[u32](EntryMeta(env, t, i))
        at := FreeBucket(env, t, h) else {
            return false
        }
        if !SetTableRaw64(env, t, TSlotBuckets +% at, u64(i)) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Compacts live entries in place, preserving insertion order and bumping `compact_gen`.
CompactTable(env: mut runtime.Env, t: &TableView, used: u32): ?u32 {
    meta_off: u32 = if t.stride == StrideMap { 2 } else { 1 }
    seq_off: u32 = if t.stride == StrideMap { 3 } else { 2 }
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        ss := EntrySlot(t.cap, t.stride, src)
        if (TableSlot(&*env, t, ss +% meta_off) & TLiveBit) != 0 {
            if dst != src {
                ds := EntrySlot(t.cap, t.stride, dst)
                var h := runtime.HeapOf(mut *env.s)
                if !h.StoreValue(t.idx, t.size, SlotOff(ds), h.LoadValue(t.idx, t.size, SlotOff(ss))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if t.stride == StrideMap && !h.StoreValue(t.idx, t.size, SlotOff(ds +% 1), h.LoadValue(t.idx, t.size, SlotOff(ss +% 1))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreRaw64(t.idx, t.size, SlotOff(ds +% meta_off), h.LoadValue(t.idx, t.size, SlotOff(ss +% meta_off))) || !h.StoreRaw64(t.idx, t.size, SlotOff(ds +% seq_off), h.LoadValue(t.idx, t.size, SlotOff(ss +% seq_off))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreValue(t.idx, t.size, SlotOff(ss), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if t.stride == StrideMap && !h.StoreValue(t.idx, t.size, SlotOff(ss +% 1), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreRaw64(t.idx, t.size, SlotOff(ss +% meta_off), 0) {
                    _ = runtime.InternalIn(env)
                    return none
                }
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    cgen := TableCompactGen(&*env, t) +% 1
    if !SetTableCounts(&*env, t, dst, dst) || !ReindexBuckets(&*env, t, dst) || !SetTableCompactGen(&*env, t, cgen) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(dst)
}

/// Initializes slot `dst_slot` of fresh table `nt` from slot `src_slot` of `src_tbl`.
CopyInitSlot(env: mut runtime.Env, nt: &TableView, dst_slot: u32, src_tbl: &TableView, src_slot: u32): bool {
    v := TableSlot(&*env, src_tbl, src_slot)
    var h := runtime.HeapOf(mut *env.s)
    return h.InitValue(nt.idx, nt.size, SlotOff(dst_slot), v)
}

/// Appends one entry from `src_tbl[src_entry]` into freshly allocated table `nt`, preserving `seq`.
AppendCopiedEntry(env: mut runtime.Env, nt: &TableView, src_tbl: &TableView, src_entry: u32, dst_idx: u32): bool {
    meta := EntryMeta(&*env, src_tbl, src_entry)
    seq := EntrySeq(&*env, src_tbl, src_entry)
    b := FreeBucket(&*env, nt, Trunc[u32](meta)) else {
        return false
    }
    ds := EntrySlot(nt.cap, nt.stride, dst_idx)
    ss := EntrySlot(src_tbl.cap, src_tbl.stride, src_entry)
    if !CopyInitSlot(env, nt, ds, src_tbl, ss) {
        return false
    }
    if nt.stride == StrideMap && !CopyInitSlot(env, nt, ds +% 1, src_tbl, ss +% 1) {
        return false
    }
    meta_off: u32 = if nt.stride == StrideMap { 2 } else { 1 }
    seq_off: u32 = if nt.stride == StrideMap { 3 } else { 2 }
    return SetTableRaw64(&*env, nt, ds +% meta_off, meta) && SetTableRaw64(&*env, nt, ds +% seq_off, seq) && SetTableRaw64(&*env, nt, TSlotBuckets +% b, u64(dst_idx))
}

/// Grows collection `temps[col_slot]`'s table to `new_ecap`, packing live entries and preserving `seq` and order.
GrowCollectionTable(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, new_ecap: u32, stride: u32): ?TableView {
    old_idx0 := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    ot0 := ViewTable(&*env, old_idx0, stride)
    next_seq := TableNextSeq(&*env, &ot0)
    cgen := TableCompactGen(&*env, &ot0) +% 1
    nt := AllocTableCell(env, new_ecap, stride, next_seq, cgen) else {
        return none
    }
    old_idx := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    ot := ViewTable(&*env, old_idx, stride)
    used := TableUsed(&*env, &ot)
    var dst: u32 = 0
    var src: u32 = 0
    if used != 0 && used == TableLive(&*env, &ot) &&
        (env.s.agent_cx.stress & barrier.StressBarrierSlow) == 0 {
        if !CopyDenseTable(env, &nt, &ot, used) {
            _ = runtime.InternalIn(env)
            return none
        }
        src = used
        dst = used
    }
    for src < used {
        if (EntryMeta(&*env, &ot, src) & TLiveBit) != 0 {
            if !AppendCopiedEntry(env, &nt, &ot, src, dst) {
                _ = runtime.InternalIn(env)
                return none
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetTableCounts(&*env, &nt, dst, dst) {
        _ = runtime.InternalIn(env)
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, col_slot)), CollectionCellBytes, OffTableRef, nt.idx) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(nt)
}

/// Looks up a key without installing an identity hash. A miss returns
/// `found: false`, while a pending exception returns `ok: false`.
CollectionFind(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, stride: u32): (found: bool, val: word.Value, ok: bool) {
    lookup := LookupKeyHash(env, temps, key_slot)
    key_hash := lookup.key_hash else {
        return (found: false, val: word.Undefined, ok: lookup.ok)
    }
    return FindPrepared(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)), temps.Load(&*env.vs, key_slot), key_hash, stride)
}

// Only for the three untagged header counters. Keep key/value loads typed
// as word.Value, since they may need rooting across a call.
TableCount(reader: &trusted.CellReader, slot: u32): u64 {
    return reader.Value(SlotOff(slot))
}

FindPrepared(env: &runtime.Env, col_idx: u32, key: word.Value, key_hash: u32, stride: u32): (found: bool, val: word.Value, ok: bool) {
    tbl_idx := TableRefOf(env, col_idx)
    if tbl_idx == 0 {
        return (found: false, val: word.Undefined, ok: true)
    }
    tv := ViewTable(env, tbl_idx, stride)
    r := env.s.bt.ReadCell(env.s.c, tbl_idx, tv.size) else {
        return (found: false, val: word.Undefined, ok: false)
    }
    if tv.cap == 0 || TableCount(&r, TSlotLive) == 0 {
        return (found: false, val: word.Undefined, ok: true)
    }
    i := ProbeSlots(env, &tv, &r, key, key_hash).entry else {
        return (found: false, val: word.Undefined, ok: true)
    }
    val := if stride == StrideMap { r.Value(SlotOff(EntrySlot(tv.cap, stride, i) +% 1)) } else { word.Undefined }
    return (found: true, val: val, ok: true)
}

// Only strings can allocate or throw while preparing a lookup key.
// An object without an identity hash has never been inserted.
ReadCollection(env: &runtime.Env, col_idx: u32, arg: word.Value, stride: u32, get: bool): ?word.Value {
    if word.IsString(arg) { return none }
    key := CanonicalizeKeyedCollectionKey(arg)
    key_hash := if word.IsObject(key) {
        h := ExistingIdentityHash(env, word.RefIndex(key)) else {
            return some(if get { word.Undefined } else { word.False })
        }
        h
    } else {
        PrimitiveHash(env, key)
    }
    res := FindPrepared(env, col_idx, key, key_hash, stride)
    if !res.ok { return none }
    return some(if get { res.val } else { word.BoxBool(res.found) })
}

// Reuse the caller's frame as the root set while no allocation can
// occur. Decline before the first write if a grow or compaction could
// invalidate the table view. All stores still use the same barriers.
WriteCollection(env: mut runtime.Env, receiver: word.Value, arg: word.Value, val: word.Value, stride: u32): ?word.Value {
    if word.IsString(arg) { return none }
    key := CanonicalizeKeyedCollectionKey(arg)
    idx := TableRefOf(&*env, word.RefIndex(receiver))
    if idx == 0 { return none }
    tv := ViewTable(&*env, idx, stride)
    r := env.s.bt.ReadCell(env.s.c, idx, tv.size) else { return none }
    count := TableCount(&r, TSlotUsed)
    if count == 0 || count & DirectIndex != 0 {
        if DirectWrite(&*env, &r, &tv, Trunc[u32](count), key, val) { return some(receiver) }
        if count != 0 { return none }
    }
    key_hash := if word.IsObject(key) {
        ExistingIdentityHash(&*env, word.RefIndex(key)) else { return none }
    } else {
        PrimitiveHash(&*env, key)
    }
    pr := ProbeSlots(&*env, &tv, &r, key, key_hash)
    // A failed store can construct an exception. Never keep an unrooted
    // receiver live across that boundary, even though success cannot collect.
    root := elements.PushWordRoot(env.root_scope, receiver)
    defer root.Pop()
    if entry := pr.entry {
        res := UpdateEntry(env, &tv, entry, val, stride, true)
        return some(if res.ok { root.Get() } else { word.Exc })
    }
    used := Trunc[u32](count)
    last := TableCount(&r, TSlotNextSeq)
    if used >= tv.cap || last >= MaxSeq { return none }
    live := Trunc[u32](TableCount(&r, TSlotLive))
    out := AppendEntry(env, &tv, key, val, key_hash, pr.bucket, live, used, stride, last)
    return some(if out.ok { root.Get() } else { word.Exc })
}

/// Allocation-free membership check for a key already canonicalized/prepared (or primitive/object) in `col_idx`.
CollectionHasPrepared(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, stride: u32): ?bool {
    res := CollectionFind(env, temps, col_slot, key_slot, stride)
    if !res.ok {
        return none
    }
    return some(res.found)
}

/// Inserts or updates `temps[key_slot]` (and `temps[val_slot]` for Map) in `temps[col_slot]`.
/// Returns `(inserted: bool, existing: word.Value, ok: bool)` (`existing` holds the old value when `!inserted && !overwrite`).
CollectionPut(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, val_slot: u64, stride: u32, overwrite: bool): (inserted: bool, existing: word.Value, ok: bool) {
    key_hash := PrepareKey(env, temps, key_slot) else {
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    var tbl_idx := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        nt := AllocTableCell(env, MinTableEntries, stride, 0, 0) else {
            return (inserted: false, existing: word.Undefined, ok: false)
        }
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, col_slot)), CollectionCellBytes, OffTableRef, nt.idx) {
            _ = runtime.InternalIn(env)
            return (inserted: false, existing: word.Undefined, ok: false)
        }
        tbl_idx = nt.idx
    }
    var tv := ViewTable(&*env, tbl_idx, stride)
    if !EnsureHashed(&*env, &tv) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    var pr := ProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    if existing_idx := pr.entry {
        return UpdateEntry(env, &tv, existing_idx, temps.Load(&*env.vs, val_slot), stride, overwrite)
    }
    var live := TableLive(&*env, &tv)
    var used := TableUsed(&*env, &tv)
    var grown := false
    if used >= tv.cap {
        if used > live && u64(live) *% 2 <= u64(tv.cap) {
            used = CompactTable(env, &tv, used) else {
                return (inserted: false, existing: word.Undefined, ok: false)
            }
        } else {
            if tv.cap >= MaxTableEntries {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Collection maximum size exceeded")
                return (inserted: false, existing: word.Undefined, ok: false)
            }
            tv = GrowCollectionTable(env, temps, col_slot, tv.cap *% 2, stride) else {
                return (inserted: false, existing: word.Undefined, ok: false)
            }
            used = live
            grown = true
        }
        pr = ProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    }
    key := temps.Load(&*env.vs, key_slot)
    value := temps.Load(&*env.vs, val_slot)
    last := TableNextSeq(&*env, &tv)
    result := AppendEntry(env, &tv, key, value, key_hash, pr.bucket, live, used, stride, last)
    if result.ok && (grown || used == 0) && !IndexAfterGrowth(&*env, &tv, used +% 1) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    return result
}

UpdateEntry(
    env: mut runtime.Env, tv: &TableView, existing_idx: u32, val: word.Value, stride: u32, overwrite: bool,
): (inserted: bool, existing: word.Value, ok: bool) {
    if stride == StrideMap && overwrite {
        s := EntrySlot(tv.cap, stride, existing_idx)
        if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx,
            tv.idx, tv.size, SlotOff(s +% 1), val) {
            _ = runtime.InternalIn(env)
            return (inserted: false, existing: word.Undefined, ok: false)
        }
        return (inserted: false, existing: word.Undefined, ok: true)
    }
    old := if stride == StrideMap { EntryVal(&*env, tv, existing_idx) } else { word.Undefined }
    return (inserted: false, existing: old, ok: true)
}

AppendEntry(
    env: mut runtime.Env, tv: &TableView, key: word.Value, val: word.Value, key_hash: u32, bucket: u32, live: u32,
    used: u32, stride: u32, last: u64,
): (inserted: bool, existing: word.Value, ok: bool) {
    seq := last +% 1
    if seq > MaxSeq {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Collection sequence limit exceeded")
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    es := EntrySlot(tv.cap, stride, used)
    // Slots beyond used are empty after allocation, compaction and clear.
    // Batch numeric keys and values with the metadata. All reference stores
    // still pass through the normal marking and remembered-set barriers.
    raw := !word.IsReference(key) && (stride == StrideSet || !word.IsReference(val)) &&
        env.s.agent_cx.barrier_state == barrier.BarrierStateIdle && (env.s.agent_cx.stress & barrier.StressBarrierSlow) == 0
    if !raw {
        if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx,
            tv.idx, tv.size, SlotOff(es), key) ||
            (stride == StrideMap && !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx,
                mut *env.s.agent_cx, tv.idx, tv.size, SlotOff(es +% 1), val)) {
            _ = runtime.InternalIn(env)
            return (inserted: false, existing: word.Undefined, ok: false)
        }
    }
    // Place the optional map value first so Set omits just that word.
    offsets := [SlotOff(es +% 1), SlotOff(es), SlotOff(es +% stride -% 2), SlotOff(es +% stride -% 1),
        SlotOff(TSlotNextSeq), SlotOff(TSlotBuckets +% bucket), SlotOff(TSlotLive), SlotOff(TSlotUsed)]
    values := [val, key, MetaOf(key_hash), seq, seq, u64(used), u64(live +% 1), u64(used +% 1)]
    skip := if !raw { 2 } else if stride == StrideSet { 1 } else { 0 }
    if !env.s.bt.StoreRawFields(env.s.c, tv.idx, tv.size, offsets[skip..], values[skip..]) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    return (inserted: true, existing: word.Undefined, ok: true)
}

/// Deletes `temps[key_slot]` from `temps[col_slot]`, returning `some(deleted)` or `none` on fault.
CollectionDelete(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, stride: u32): ?bool {
    lookup := LookupKeyHash(env, temps, key_slot)
    key_hash := lookup.key_hash else {
        return if lookup.ok { some(false) } else { none }
    }
    tbl_idx := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        return some(false)
    }
    tv := ViewTable(&*env, tbl_idx, stride)
    if tv.cap == 0 || TableLive(&*env, &tv) == 0 {
        return some(false)
    }
    if !EnsureHashed(&*env, &tv) {
        _ = runtime.InternalIn(env)
        return none
    }
    pr := ProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    i := pr.entry else {
        return some(false)
    }
    bucket := pr.bucket
    es := EntrySlot(tv.cap, stride, i)
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(tv.idx, tv.size, SlotOff(es), word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    if stride == StrideMap && !h.StoreValue(tv.idx, tv.size, SlotOff(es +% 1), word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    meta_off: u32 = if stride == StrideMap { 2 } else { 1 }
    if !SetTableRaw64(&*env, &tv, es +% meta_off, 0) {
        _ = runtime.InternalIn(env)
        return none
    }
    new_live := TableLive(&*env, &tv) -% 1
    used := TableUsed(&*env, &tv)
    if !SetTableRaw64(&*env, &tv, TSlotBuckets +% bucket, u64(coll.TombstoneBucket)) || !SetTableCounts(&*env, &tv, new_live, used) {
        _ = runtime.InternalIn(env)
        return none
    }
    if used > 0 && (u64(used) -% u64(new_live)) *% 2 > u64(used) {
        _ = CompactTable(env, &tv, used) else {
            return none
        }
    }
    return some(true)
}

/// Clears the receiver, preserving `next_seq` and bumping `compact_gen` so
/// live cursors see entries added after clear (ECMA-262 24.1.3.1, 24.2.4.2).
CollectionClear(env: mut runtime.Env, fp: u64, stride: u32): bool {
    col_idx := word.RefIndex(runtime.ThisArg(&*env, fp))
    tbl_idx := TableRefOf(&*env, col_idx)
    if tbl_idx == 0 {
        return true
    }
    tv := ViewTable(&*env, tbl_idx, stride)
    // Reclaim one-off spikes and sparse tables. Two consecutive dense
    // batches justify keeping capacity to avoid repeating every growth.
    live := TableLive(&*env, &tv)
    previous := env.s.bt.CellLoadRef32(env.s.c, col_idx, CollectionCellBytes, OffAux32)
    if !env.s.bt.CellStoreRef32(env.s.c, col_idx, CollectionCellBytes, OffAux32, live) {
        _ = runtime.InternalIn(env)
        return false
    }
    threshold := tv.cap / ReuseOccupancyDivisor
    cgen := TableCompactGen(&*env, &tv) +% 1
    if tv.cap > MinTableEntries && (live < threshold || previous < threshold) {
        next_seq := TableNextSeq(&*env, &tv)
        empty := AllocTableCell(env, MinTableEntries, stride, next_seq, cgen) else {
            return false
        }
        var h := runtime.HeapOf(mut *env.s)
        // Read the rooted receiver from this frame only after the new table is allocated.
        receiver := word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis))
        if !h.StoreRef32(receiver, CollectionCellBytes, OffTableRef, empty.idx) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    used := TableUsed(&*env, &tv)
    if used == 0 {
        return true
    }
    // A retained direct table remains ready for its next integer insertion.
    // The high word names its capacity. Keep that word only when the old
    // index was direct and all records are about to be discarded.
    direct := TableSlot(&*env, &tv, TSlotUsed) & DirectIndex
    // During marking the old keys and values must still be logged. When
    // idle, reset all used entries to their initial state in one pass.
    if env.s.agent_cx.barrier_state == barrier.BarrierStateIdle && (env.s.agent_cx.stress & barrier.StressBarrierSlow) == 0 {
        first := EntrySlot(tv.cap, stride, 0)
        if used > tv.cap || !env.s.bt.FillRawSlots(env.s.c, tv.idx, tv.size, SlotOff(first), used *% stride, word.Undefined) {
            _ = runtime.InternalIn(env)
            return false
        }
    } else {
        var h := runtime.HeapOf(mut *env.s)
        meta_off: u32 = if stride == StrideMap { 2 } else { 1 }
        var i: u32 = 0
        for i < used {
            es := EntrySlot(tv.cap, stride, i)
            if (h.LoadValue(tv.idx, tv.size, SlotOff(es +% meta_off)) & TLiveBit) != 0 {
                if !h.StoreValue(tv.idx, tv.size, SlotOff(es), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return false
                }
                if stride == StrideMap && !h.StoreValue(tv.idx, tv.size, SlotOff(es +% 1), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return false
                }
                if !h.StoreRaw64(tv.idx, tv.size, SlotOff(es +% meta_off), 0) {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
            i = i +% 1
        }
    }
    if !ResetBuckets(&*env, &tv) {
        _ = runtime.InternalIn(env)
        return false
    }
    if !SetTableRaw64(&*env, &tv, TSlotLive, 0) || !SetTableRaw64(&*env, &tv, TSlotUsed, direct) ||
        !SetTableCompactGen(&*env, &tv, cgen) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Snapshots `temps[src_slot]`'s live entries into a fresh table installed on `temps[dst_slot]` in insertion order.
CollectionCopy(env: mut runtime.Env, temps: &runtime.Temps, src_slot: u64, dst_slot: u64, stride: u32): bool {
    src_idx0 := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, src_slot)))
    if src_idx0 == 0 {
        return true
    }
    st0 := ViewTable(&*env, src_idx0, stride)
    if !EnsureHashed(&*env, &st0) {
        _ = runtime.InternalIn(env)
        return false
    }
    live := TableLive(&*env, &st0)
    if live == 0 {
        return true
    }
    ecap := TableCapFor(live) else {
        _ = runtime.InternalIn(env)
        return false
    }
    nt := AllocTableCell(env, ecap, stride, u64(live), 0) else {
        return false
    }
    src_idx := TableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, src_slot)))
    st := ViewTable(&*env, src_idx, stride)
    used := TableUsed(&*env, &st)
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        meta := EntryMeta(&*env, &st, src)
        if (meta & TLiveBit) != 0 {
            b := FreeBucket(&*env, &nt, Trunc[u32](meta)) else {
                _ = runtime.InternalIn(env)
                return false
            }
            ds := EntrySlot(nt.cap, stride, dst)
            ss := EntrySlot(st.cap, stride, src)
            if !CopyInitSlot(env, &nt, ds, &st, ss) {
                _ = runtime.InternalIn(env)
                return false
            }
            if stride == StrideMap && !CopyInitSlot(env, &nt, ds +% 1, &st, ss +% 1) {
                _ = runtime.InternalIn(env)
                return false
            }
            meta_off: u32 = if stride == StrideMap { 2 } else { 1 }
            seq_off: u32 = if stride == StrideMap { 3 } else { 2 }
            seq := u64(dst) +% 1
            if !SetTableRaw64(&*env, &nt, ds +% meta_off, meta) || !SetTableRaw64(&*env, &nt, ds +% seq_off, seq) || !SetTableRaw64(&*env, &nt, TSlotBuckets +% b, u64(dst)) {
                _ = runtime.InternalIn(env)
                return false
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetTableCounts(&*env, &nt, dst, dst) || !SetTableRaw64(&*env, &nt, TSlotNextSeq, u64(dst)) {
        _ = runtime.InternalIn(env)
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, dst_slot)), CollectionCellBytes, OffTableRef, nt.idx) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Advances `cur` to the next live entry in `col_idx` whose `seq > cur.last_seq`; returns its entry index or `none`.
TableNextLive(env: &runtime.Env, col_idx: u32, stride: u32, cur: mut TableCursor): ?u32 {
    tbl_idx := TableRefOf(env, col_idx)
    if tbl_idx == 0 {
        return none
    }
    tv := ViewTable(env, tbl_idx, stride)
    return NextInTable(env, &tv, cur)
}

NextInTable(env: &runtime.Env, tv: &TableView, cur: mut TableCursor): ?u32 {
    r := env.s.bt.ReadCell(env.s.c, tv.idx, tv.size) else { return none }
    count := Trunc[u32](r.Value(SlotOff(TSlotUsed)))
    used := if count > tv.cap { tv.cap } else { count }
    cgen := r.U32(cell.OffOverflowHash)
    if cgen != cur.compact_gen {
        var lo: u32 = 0
        var hi := used
        for lo < hi {
            mid := lo +% ((hi -% lo) >> 1)
            if r.Value(SlotOff(EntrySlot(tv.cap, tv.stride, mid) +% tv.stride -% 1)) <= cur.last_seq {
                lo = mid +% 1
            } else {
                hi = mid
            }
        }
        cur.hint_idx = lo
        cur.compact_gen = cgen
    }
    var i := cur.hint_idx
    for i < used {
        end := EntrySlot(tv.cap, tv.stride, i) +% tv.stride
        if (r.Value(SlotOff(end -% 2)) & TLiveBit) != 0 {
            cur.last_seq = r.Value(SlotOff(end -% 1))
            cur.hint_idx = i +% 1
            return some(i)
        }
        i = i +% 1
    }
    cur.hint_idx = used
    return none
}

// Validates a restored/untrusted backing table cell BEFORE any read/write (`B-2`, G1 panic-free).
ValidateCollectionTable(env: &runtime.Env, tbl_idx: u32, stride: u32): ?TableView {
    if tbl_idx == 0 {
        return none
    }
    if env.s.bt.CheckCellAccess(tbl_idx, 0, 8, cell.OverflowHeaderBytes) != cage.Hv4Status.Ok {
        return none
    }
    st := env.s.bt.LoadState(tbl_idx >> 12)
    if st == trusted.BlockStateFree || st == trusted.BlockStatePublic || st == trusted.BlockStateImage {
        return none
    }
    if env.s.bt.CellLoadShapeId(env.s.c, tbl_idx, cell.OverflowHeaderBytes) != cell.InternalShapeOverflowStore {
        return none
    }
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, cell.OverflowHeaderBytes, cell.OffOverflowCap)
    if slots < TSlotBuckets {
        return none
    }
    denom := 2 +% stride
    cap := (slots -% TSlotBuckets) / denom
    if cap == 0 || cap > MaxTableEntries || (cap & (cap -% 1)) != 0 {
        return none
    }
    if TableSlots(cap, stride) > slots {
        return none
    }
    tbytes := TableBytes(slots)
    if env.s.bt.CheckCellAccess(tbl_idx, 0, 8, tbytes) != cage.Hv4Status.Ok {
        return none
    }
    return some(TableView(idx: tbl_idx, cap: cap, stride: stride, size: tbytes))
}

/// Rehashes a snapshot-restored `Map` (`is_map == true`) or `Set` (`is_map == false`) backing table
/// in place under `env`'s fresh hash secret (`IMG3`,, `B-2`).
/// Validates backing cell ownership, layout, power-of-two capacity, and slot bounds before mutating.
export RehashCollectionTable(env: mut runtime.Env, col_idx: u32, is_map: bool): vm.Error!void {
    if env.s.bt.CheckCellAccess(col_idx, OffTableRef, 4, CollectionCellBytes) != cage.Hv4Status.Ok {
        fail vm.RangeError
    }
    stride := if is_map { StrideMap } else { StrideSet }
    tbl_idx0 := TableRefOf(&*env, col_idx)
    if tbl_idx0 == 0 {
        return
    }
    tv0 := ValidateCollectionTable(&*env, tbl_idx0, stride) else {
        fail vm.RangeError
    }
    used := TableUsed(&*env, &tv0)
    // A restored image always rebuilds a keyed index from its entries.
    if !SetTableRaw64(&*env, &tv0, TSlotUsed, u64(used)) { fail vm.RangeError }
    t := runtime.ReserveTop(env, 2) else {
        fail OutOfMemory
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(col_idx))
    t.Store(mut *env.vs, 1, word.Undefined)

    // Clear all bucket slots to EmptyBucket before re-inserting live entries under fresh hashes.
    bucket_count := tv0.cap *% 2
    if !ResetBuckets(&*env, &tv0) {
        fail vm.RangeError
    }

    mask := bucket_count -% 1
    meta_off: u32 = if is_map { 2 } else { 1 }
    var i: u32 = 0
    for i < used {
        cur_col := word.RefIndex(t.Load(&*env.vs, 0))
        cur_tbl := TableRefOf(&*env, cur_col)
        if cur_tbl == 0 {
            return
        }
        tv := ValidateCollectionTable(&*env, cur_tbl, stride) else {
            fail vm.RangeError
        }
        meta := EntryMeta(&*env, &tv, i)
        if (meta & TLiveBit) != 0 {
            t.Store(mut *env.vs, 1, EntryKey(&*env, &tv, i))
            kh := PrepareKey(env, &t, 1) else {
                fail OutOfMemory
            }
            cur_col2 := word.RefIndex(t.Load(&*env.vs, 0))
            cur_tbl2 := TableRefOf(&*env, cur_col2)
            tv2 := ValidateCollectionTable(&*env, cur_tbl2, stride) else {
                fail vm.RangeError
            }
            eslot := EntrySlot(tv2.cap, stride, i)
            if !SetTableRaw64(&*env, &tv2, eslot +% meta_off, MetaOf(kh)) {
                fail vm.RangeError
            }
            var b := kh & mask
            for _ in 0..Cast[int](bucket_count) {
                cur_b := Trunc[u32](TableSlot(&*env, &tv2, TSlotBuckets +% b))
                if cur_b == coll.EmptyBucket {
                    if !SetTableRaw64(&*env, &tv2, TSlotBuckets +% b, u64(i)) {
                        fail vm.RangeError
                    }
                    break
                }
                b = (b +% 1) & mask
            }
        }
        i = i +% 1
    }
}
