// Why: Provides `CanBeHeldWeakly` validation and the GC-traced `LayoutAnyStore` hash table and ephemeron sweep seam for `WeakMap` and `WeakSet`.
// What: `WStrideSet`, `WStrideMap`, `WSlotLive`..`WTombstoneBucket`, `WeakTableView`, `WeakProbeResult`, `CanBeHeldWeakly`, `WeakTableEntryCount`, `SweepWeakTable`, and weak table CRUD helpers.
// How: Stores boxed metadata, open-addressing buckets, and weak entries in `OffElements` (`KindPackedAny`) so every slot holds a valid `word.Value` for heap walking and moving GC, freeing `OffOverflow` for identity hashes and properties, and sweeps dead weak entries via `SweepWeakTable`.

import oct_base.bits
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import runtime

const WStrideSet: u32 = 2
const WStrideMap: u32 = 3

const WSlotLive: u32 = 0
const WSlotUsed: u32 = 1
const WSlotBuckets: u32 = 2

const MinWeakEntries: u32 = 4
const MaxWeakEntries: u32 = 0x0200_0000

const WEmptyBucket: i32 = -1
const WTombstoneBucket: i32 = -2

/// View of a `WeakMap` or `WeakSet` `LayoutAnyStore` backing table cell.
struct WeakTableView {
    idx: u32
    ecap: u32
    stride: u32
    size: u64
}

/// Outcome of probing a weak table for `(key, key_hash)`.
struct WeakProbeResult {
    entry: ?u32
    bucket: u32
}

// ECMA-262 9.13 CanBeHeldWeakly (sec-canbeheldweakly)
/// Returns true iff `v` is an Object or an unregistered Symbol.
export CanBeHeldWeakly(env: &runtime.Env, v: word.Value): bool {
    // 1. If v is an Object, return true.
    // 2. If v is a Symbol and KeyForSymbol(v) is undefined, return true.
    // 3. Return false.
    return symbol.CanBeHeldWeakly(env.s.Cells(), v)
}

/// Hash an existing weak key without allocating. A missing identity hash on
/// an object is a definitive miss. The caller checks CanBeHeldWeakly first.
WeakLookupHash(env: &runtime.Env, k: word.Value): ?u32 {
    if word.IsObject(k) {
        return ExistingIdentityHash(env, word.RefIndex(k))
    }
    return some(symbol.KeyHash(env.s.Cells(), word.RefIndex(k)))
}

/// Returns the stable 32-bit identity/key hash of the weakly holdable value in `t[key_slot]`, or `none` on OOM.
WeakKeyHash(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): ?u32 {
    k := t.Load(&*env.vs, key_slot)
    if word.IsObject(k) {
        return ObjectIdentityHash(env, t, key_slot)
    }
    if word.IsSymbol(k) {
        return some(symbol.KeyHash(env.s.Cells(), word.RefIndex(k)))
    }
    return none
}

/// Allocates a weak collection/reference/registry object in `t[out_slot]` with prototype `t[proto_slot]` (or `default_proto`).
NewWeakCell(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    instance_type: u16,
    internal_words: u8,
    elements_kind: u8,
    default_proto: realm.IntrinsicId,
): bool {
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
    sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(instance_type, key, 0, internal_words, env.realm.Subspace(), owner)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements_kind, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

/// Checks that `this` in frame `fp` is an object of `instance_type`, returning its cage index or `none` (TypeError pending).
RequireWeakReceiver(env: mut runtime.Env, fp: u64, instance_type: u16, expected_name: str): ?u32 {
    this := runtime.ThisArg(&*env, fp)
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, expected_name)
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != instance_type {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, expected_name)
        return none
    }
    return some(idx)
}

/// Slot count of a weak table with `ecap` entries and `stride` slots per entry.
WeakTableSlots(ecap: u32, stride: u32): u32 {
    return WSlotBuckets +% (2 *% ecap) +% (stride *% ecap)
}

/// Slot index of entry `i`'s first slot inside a weak table of `ecap` entries and `stride`.
WeakEntrySlot(ecap: u32, stride: u32, i: u32): u32 {
    return WSlotBuckets +% (2 *% ecap) +% (stride *% i)
}

/// Byte offset of slot `s` inside a `LayoutAnyStore` cell.
WeakSlotOff(s: u32): u64 {
    return elements.StoreHeaderBytes +% (u64(s) << 3)
}

/// Reads the backing `LayoutAnyStore` cell index from `OffElements` of weak collection `col_idx` (0 when empty).
WeakTableRef(env: &runtime.Env, col_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, col_idx, cage.ObjectHeaderBytes, cage.OffElements)
}

/// Constructs a `WeakTableView` for `LayoutAnyStore` cell `tbl_idx` with `stride`.
WeakViewTable(env: &runtime.Env, tbl_idx: u32, stride: u32): WeakTableView {
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    denom := 2 +% stride
    ecap := if slots < WSlotBuckets { u32(0) } else { (slots -% WSlotBuckets) / denom }
    size := elements.LatticeStoreBytes(elements.KindPackedAny, slots)
    return WeakTableView(idx: tbl_idx, ecap: ecap, stride: stride, size: size)
}

WeakSlot(env: &runtime.Env, t: &WeakTableView, s: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, t.idx, t.size, WeakSlotOff(s))
}

SetWeakInt32(env: &runtime.Env, t: &WeakTableView, s: u32, n: i32): bool {
    return env.s.bt.CellStoreValue(env.s.c, t.idx, t.size, WeakSlotOff(s), word.BoxInt32(n))
}

WeakTableLive(env: &runtime.Env, t: &WeakTableView): u32 {
    w := WeakSlot(env, t, WSlotLive)
    return if word.IsInt32(w) { Cast[u32](word.UnboxInt32(w)) } else { 0 }
}

WeakTableUsed(env: &runtime.Env, t: &WeakTableView): u32 {
    w := WeakSlot(env, t, WSlotUsed)
    if !word.IsInt32(w) {
        return 0
    }
    used := Cast[u32](word.UnboxInt32(w))
    return if used > t.ecap { t.ecap } else { used }
}

SetWeakCounts(env: &runtime.Env, t: &WeakTableView, live: u32, used: u32): bool {
    return SetWeakInt32(env, t, WSlotLive, Trunc[i32](u64(live))) && SetWeakInt32(env, t, WSlotUsed, Trunc[i32](u64(used)))
}

WeakEntryKey(env: &runtime.Env, t: &WeakTableView, i: u32): word.Value {
    return WeakSlot(env, t, WeakEntrySlot(t.ecap, t.stride, i))
}

WeakEntryVal(env: &runtime.Env, t: &WeakTableView, i: u32): word.Value {
    return WeakSlot(env, t, WeakEntrySlot(t.ecap, t.stride, i) +% 1)
}

WeakEntryHash(env: &runtime.Env, t: &WeakTableView, i: u32): u32 {
    meta_off: u32 = if t.stride == WStrideMap { 2 } else { 1 }
    w := WeakSlot(env, t, WeakEntrySlot(t.ecap, t.stride, i) +% meta_off)
    return if word.IsInt32(w) { bits.Low32(w) } else { 0 }
}

/// Allocates a fresh `LayoutAnyStore` weak hash table of `ecap` entries (`stride`), all slots initialized.
AllocWeakTable(env: mut runtime.Env, ecap: u32, stride: u32): ?WeakTableView {
    slots := WeakTableSlots(ecap, stride)
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, slots, slots, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tv := WeakTableView(idx: sv.idx, ecap: ecap, stride: stride, size: sv.size)
    if !h.InitValue(sv.idx, sv.size, WeakSlotOff(WSlotLive), word.BoxInt32(0)) || !h.InitValue(sv.idx, sv.size, WeakSlotOff(WSlotUsed), word.BoxInt32(0)) {
        _ = runtime.InternalIn(env)
        return none
    }
    var s := WSlotBuckets
    first_entry := WeakEntrySlot(ecap, stride, 0)
    for s < first_entry {
        if !h.InitValue(sv.idx, sv.size, WeakSlotOff(s), word.BoxInt32(WEmptyBucket)) {
            _ = runtime.InternalIn(env)
            return none
        }
        s = s +% 1
    }
    for s < slots {
        if !h.InitValue(sv.idx, sv.size, WeakSlotOff(s), word.Undefined) {
            _ = runtime.InternalIn(env)
            return none
        }
        s = s +% 1
    }
    return some(tv)
}

/// Probes `t` for weakly holdable `key` (hash `key_hash`): no allocation.
/// Equality is exact `word.Value` identity (`==`) since `key` is always an Object or Symbol.
WeakProbeTable(env: &runtime.Env, t: &WeakTableView, key: word.Value, key_hash: u32): WeakProbeResult {
    mask := t.ecap *% 2 -% 1
    var b := key_hash & mask
    var free: ?u32 = none
    for _ in 0..Cast[int](t.ecap *% 2) {
        w := WeakSlot(env, t, WSlotBuckets +% b)
        slot := if word.IsInt32(w) { word.UnboxInt32(w) } else { WEmptyBucket }
        if slot == WEmptyBucket {
            return WeakProbeResult(entry: none, bucket: free else { b })
        }
        if slot == WTombstoneBucket {
            if free.IsNone() {
                free = some(b)
            }
        } else if slot >= 0 && Cast[u32](slot) < t.ecap {
            idx := Cast[u32](slot)
            ek := WeakEntryKey(env, t, idx)
            if !word.IsUndefined(ek) && WeakEntryHash(env, t, idx) == key_hash && ek == key {
                return WeakProbeResult(entry: some(idx), bucket: b)
            }
        }
        b = (b +% 1) & mask
    }
    return WeakProbeResult(entry: none, bucket: free else { b })
}

/// Finds the first empty bucket for `key_hash` in a compacted weak table.
WeakFreeBucket(env: &runtime.Env, t: &WeakTableView, key_hash: u32): ?u32 {
    mask := t.ecap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](t.ecap *% 2) {
        w := WeakSlot(env, t, WSlotBuckets +% b)
        slot := if word.IsInt32(w) { word.UnboxInt32(w) } else { WEmptyBucket }
        if slot == WEmptyBucket {
            return some(b)
        }
        b = (b +% 1) & mask
    }
    return none
}

/// Rebuilds all buckets for compacted live entries `0..live`.
WeakReindexBuckets(env: &runtime.Env, t: &WeakTableView, live: u32): bool {
    mask := t.ecap *% 2 -% 1
    var b: u32 = 0
    for b <= mask {
        if !SetWeakInt32(env, t, WSlotBuckets +% b, WEmptyBucket) {
            return false
        }
        b = b +% 1
    }
    var i: u32 = 0
    for i < live {
        h := WeakEntryHash(env, t, i)
        at := WeakFreeBucket(env, t, h) else {
            return false
        }
        if !SetWeakInt32(env, t, WSlotBuckets +% at, Trunc[i32](u64(i))) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Compacts live entries in place, clearing vacated slots and rebuilding buckets.
WeakCompactTable(env: mut runtime.Env, t: &WeakTableView, used: u32): ?u32 {
    meta_off: u32 = if t.stride == WStrideMap { 2 } else { 1 }
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        ss := WeakEntrySlot(t.ecap, t.stride, src)
        if !word.IsUndefined(WeakSlot(&*env, t, ss)) {
            if dst != src {
                ds := WeakEntrySlot(t.ecap, t.stride, dst)
                var h := runtime.HeapOf(mut *env.s)
                if !h.StoreValue(t.idx, t.size, WeakSlotOff(ds), h.LoadValue(t.idx, t.size, WeakSlotOff(ss))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if t.stride == WStrideMap && !h.StoreValue(t.idx, t.size, WeakSlotOff(ds +% 1), h.LoadValue(t.idx, t.size, WeakSlotOff(ss +% 1))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreValue(t.idx, t.size, WeakSlotOff(ds +% meta_off), h.LoadValue(t.idx, t.size, WeakSlotOff(ss +% meta_off))) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreValue(t.idx, t.size, WeakSlotOff(ss), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if t.stride == WStrideMap && !h.StoreValue(t.idx, t.size, WeakSlotOff(ss +% 1), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return none
                }
                if !h.StoreValue(t.idx, t.size, WeakSlotOff(ss +% meta_off), word.Undefined) {
                    _ = runtime.InternalIn(env)
                    return none
                }
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetWeakCounts(&*env, t, dst, dst) || !WeakReindexBuckets(&*env, t, dst) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(dst)
}

/// Copies slot `src_slot` of `src_tbl` into freshly allocated `nt[dst_slot]`.
WeakCopyInitSlot(env: mut runtime.Env, nt: &WeakTableView, dst_slot: u32, src_tbl: &WeakTableView, src_slot: u32): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.InitValue(nt.idx, nt.size, WeakSlotOff(dst_slot), h.LoadValue(src_tbl.idx, src_tbl.size, WeakSlotOff(src_slot)))
}

/// Grows `temps[col_slot]`'s weak table to `new_ecap`, packing live entries.
WeakGrowTable(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, new_ecap: u32, stride: u32): ?WeakTableView {
    nt := AllocWeakTable(env, new_ecap, stride) else {
        return none
    }
    old_idx := WeakTableRef(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    ot := WeakViewTable(&*env, old_idx, stride)
    used := WeakTableUsed(&*env, &ot)
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        ek := WeakEntryKey(&*env, &ot, src)
        if !word.IsUndefined(ek) {
            kh := WeakEntryHash(&*env, &ot, src)
            b := WeakFreeBucket(&*env, &nt, kh) else {
                _ = runtime.InternalIn(env)
                return none
            }
            ds := WeakEntrySlot(nt.ecap, stride, dst)
            ss := WeakEntrySlot(ot.ecap, stride, src)
            if !WeakCopyInitSlot(env, &nt, ds, &ot, ss) {
                _ = runtime.InternalIn(env)
                return none
            }
            if stride == WStrideMap && !WeakCopyInitSlot(env, &nt, ds +% 1, &ot, ss +% 1) {
                _ = runtime.InternalIn(env)
                return none
            }
            if !WeakCopyInitSlot(env, &nt, ds +% meta_off, &ot, ss +% meta_off) || !SetWeakInt32(&*env, &nt, WSlotBuckets +% b, Trunc[i32](u64(dst))) {
                _ = runtime.InternalIn(env)
                return none
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetWeakCounts(&*env, &nt, dst, dst) {
        _ = runtime.InternalIn(env)
        return none
    }
    kind_tag: u8 = if stride == WStrideMap { halo.WeakTableKindMap } else { halo.WeakTableKindSet }
    _ = env.s.bt.CellStoreAux8(env.s.c, nt.idx, halo.StoreHeaderBytes, kind_tag)
    _ = env.s.bt.CellStoreRef32(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.OffTableOwner, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, col_slot)), cage.ObjectHeaderBytes, cage.OffElements, nt.idx) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(nt)
}

/// Looks up `temps[key_slot]` in `temps[col_slot]`, returning `(found, val, ok)`.
/// Lookup never allocates or installs identity hashes.
WeakFind(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, stride: u32): (found: bool, val: word.Value, ok: bool) {
    key := temps.Load(&*env.vs, key_slot)
    if !CanBeHeldWeakly(&*env, key) {
        return (found: false, val: word.Undefined, ok: true)
    }
    tbl0 := WeakTableRef(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl0 == 0 {
        return (found: false, val: word.Undefined, ok: true)
    }
    tv := WeakViewTable(&*env, tbl0, stride)
    if tv.ecap == 0 || WeakTableLive(&*env, &tv) == 0 {
        return (found: false, val: word.Undefined, ok: true)
    }
    key_hash := WeakLookupHash(&*env, key) else {
        return (found: false, val: word.Undefined, ok: true)
    }
    i := WeakProbeTable(&*env, &tv, key, key_hash).entry else {
        return (found: false, val: word.Undefined, ok: true)
    }
    val := if stride == WStrideMap { WeakEntryVal(&*env, &tv, i) } else { word.Undefined }
    return (found: true, val: val, ok: true)
}

/// Inserts or updates weakly holdable `temps[key_slot]` (and `temps[val_slot]` for WeakMap) in `temps[col_slot]`.
WeakPut(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, val_slot: u64, stride: u32, overwrite: bool): (inserted: bool, existing: word.Value, ok: bool) {
    key_hash := WeakKeyHash(env, temps, key_slot) else {
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    var tbl_idx := WeakTableRef(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        nt := AllocWeakTable(env, MinWeakEntries, stride) else {
            return (inserted: false, existing: word.Undefined, ok: false)
        }
        kind_tag: u8 = if stride == WStrideMap { halo.WeakTableKindMap } else { halo.WeakTableKindSet }
        _ = env.s.bt.CellStoreAux8(env.s.c, nt.idx, halo.StoreHeaderBytes, kind_tag)
        _ = env.s.bt.CellStoreRef32(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.OffTableOwner, word.RefIndex(temps.Load(&*env.vs, col_slot)))
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, col_slot)), cage.ObjectHeaderBytes, cage.OffElements, nt.idx) {
            _ = runtime.InternalIn(env)
            return (inserted: false, existing: word.Undefined, ok: false)
        }
        tbl_idx = nt.idx
    }
    var tv := WeakViewTable(&*env, tbl_idx, stride)
    var pr := WeakProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    if existing_idx := pr.entry {
        if stride == WStrideMap && overwrite {
            var h := runtime.HeapOf(mut *env.s)
            s := WeakEntrySlot(tv.ecap, stride, existing_idx)
            if !h.StoreValue(tv.idx, tv.size, WeakSlotOff(s +% 1), temps.Load(&*env.vs, val_slot)) {
                _ = runtime.InternalIn(env)
                return (inserted: false, existing: word.Undefined, ok: false)
            }
            return (inserted: false, existing: word.Undefined, ok: true)
        }
        val := if stride == WStrideMap { WeakEntryVal(&*env, &tv, existing_idx) } else { word.Undefined }
        return (inserted: false, existing: val, ok: true)
    }
    var live := WeakTableLive(&*env, &tv)
    var used := WeakTableUsed(&*env, &tv)
    if used >= tv.ecap {
        if used > live && u64(live) *% 2 <= u64(tv.ecap) {
            used = WeakCompactTable(env, &tv, used) else {
                return (inserted: false, existing: word.Undefined, ok: false)
            }
        } else {
            if tv.ecap >= MaxWeakEntries {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Weak collection maximum size exceeded")
                return (inserted: false, existing: word.Undefined, ok: false)
            }
            tv = WeakGrowTable(env, temps, col_slot, tv.ecap *% 2, stride) else {
                return (inserted: false, existing: word.Undefined, ok: false)
            }
            used = live
        }
        pr = WeakProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    }
    es := WeakEntrySlot(tv.ecap, stride, used)
    bucket := pr.bucket
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(tv.idx, tv.size, WeakSlotOff(es), temps.Load(&*env.vs, key_slot)) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    if stride == WStrideMap && !h.StoreValue(tv.idx, tv.size, WeakSlotOff(es +% 1), temps.Load(&*env.vs, val_slot)) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    if !SetWeakInt32(&*env, &tv, es +% meta_off, bits.U32AsI32(key_hash)) || !SetWeakInt32(&*env, &tv, WSlotBuckets +% bucket, Trunc[i32](u64(used))) || !SetWeakCounts(&*env, &tv, live +% 1, used +% 1) {
        _ = runtime.InternalIn(env)
        return (inserted: false, existing: word.Undefined, ok: false)
    }
    return (inserted: true, existing: word.Undefined, ok: true)
}

/// Deletes `temps[key_slot]` from `temps[col_slot]`, returning `some(deleted)` or `none` on fault.
WeakDelete(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, stride: u32): ?bool {
    key := temps.Load(&*env.vs, key_slot)
    if !CanBeHeldWeakly(&*env, key) {
        return some(false)
    }
    tbl0 := WeakTableRef(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl0 == 0 {
        return some(false)
    }
    tv := WeakViewTable(&*env, tbl0, stride)
    if tv.ecap == 0 || WeakTableLive(&*env, &tv) == 0 {
        return some(false)
    }
    key_hash := WeakLookupHash(&*env, key) else {
        return some(false)
    }
    pr := WeakProbeTable(&*env, &tv, key, key_hash)
    i := pr.entry else {
        return some(false)
    }
    bucket := pr.bucket
    es := WeakEntrySlot(tv.ecap, stride, i)
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(tv.idx, tv.size, WeakSlotOff(es), word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    if stride == WStrideMap && !h.StoreValue(tv.idx, tv.size, WeakSlotOff(es +% 1), word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    if !h.StoreValue(tv.idx, tv.size, WeakSlotOff(es +% meta_off), word.Undefined) {
        _ = runtime.InternalIn(env)
        return none
    }
    new_live := WeakTableLive(&*env, &tv) -% 1
    used := WeakTableUsed(&*env, &tv)
    if !SetWeakInt32(&*env, &tv, WSlotBuckets +% bucket, WTombstoneBucket) || !SetWeakCounts(&*env, &tv, new_live, used) {
        _ = runtime.InternalIn(env)
        return none
    }
    if used > 0 && (u64(used) -% u64(new_live)) *% 2 > u64(used) {
        _ = WeakCompactTable(env, &tv, used) else {
            return none
        }
    }
    return some(true)
}

/// Returns the live entry count of `WeakMap` (`WStrideMap`) or `WeakSet` (`WStrideSet`) `col_idx` (for Halo/tests).
export WeakTableEntryCount(env: &runtime.Env, col_idx: u32, stride: u32): u32 {
    tbl_idx := WeakTableRef(env, col_idx)
    if tbl_idx == 0 {
        return 0
    }
    tv := WeakViewTable(env, tbl_idx, stride)
    return WeakTableLive(env, &tv)
}

/// Halo ephemeron sweep seam for `WeakMap` (`WStrideMap` = 3) and `WeakSet` (`WStrideSet` = 2):
/// clears every live entry whose key fails `is_alive`, compacts if half-empty, and returns cleared count.
export SweepWeakTable(env: mut runtime.Env, col_val: word.Value, stride: u32, is_alive: fn(&runtime.Env, word.Value): bool): u32 {
    if !word.IsObject(col_val) {
        return 0
    }
    t := runtime.ReserveTopWith(env, &[col_val]) else {
        return 0
    }
    defer runtime.Release(env, t)
    return SweepWeakTableIn(env, &t, 0, stride, is_alive)
}

SweepWeakTableIn(env: mut runtime.Env, t: &runtime.Temps, col_slot: u64, stride: u32, is_alive: fn(&runtime.Env, word.Value): bool): u32 {
    tbl_idx := WeakTableRef(&*env, word.RefIndex(t.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        return 0
    }
    tv := WeakViewTable(&*env, tbl_idx, stride)
    used := WeakTableUsed(&*env, &tv)
    var live := WeakTableLive(&*env, &tv)
    var cleared: u32 = 0
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    var i: u32 = 0
    for i < used {
        if Poll(env, u64(i)) == word.Term {
            return cleared
        }
        cur_tbl := WeakTableRef(&*env, word.RefIndex(t.Load(&*env.vs, col_slot)))
        cur_tv := WeakViewTable(&*env, cur_tbl, stride)
        es := WeakEntrySlot(cur_tv.ecap, stride, i)
        ek := WeakSlot(&*env, &cur_tv, es)
        if !word.IsUndefined(ek) && !is_alive(&*env, ek) {
            var h := runtime.HeapOf(mut *env.s)
            _ = h.StoreValue(cur_tv.idx, cur_tv.size, WeakSlotOff(es), word.Undefined)
            if stride == WStrideMap {
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, WeakSlotOff(es +% 1), word.Undefined)
            }
            _ = h.StoreValue(cur_tv.idx, cur_tv.size, WeakSlotOff(es +% meta_off), word.Undefined)
            if live > 0 {
                live = live -% 1
            }
            cleared = cleared +% 1
        }
        i = i +% 1
    }
    if cleared > 0 {
        cur_tbl := WeakTableRef(&*env, word.RefIndex(t.Load(&*env.vs, col_slot)))
        cur_tv := WeakViewTable(&*env, cur_tbl, stride)
        _ = WeakCompactTable(env, &cur_tv, used)
    }
    return cleared
}
