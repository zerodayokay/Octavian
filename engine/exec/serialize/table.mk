// Why: serializer cycle tracking and deserialized Map/Set construction need GC-safe hash tables compatible with runtime Map/Set builtins.
// What: SerTableView, AllocCollectionCell, CollectionLiveCount, CollectionPut, IdentityMapGet, IdentityMapSet, and SnapshotCollectionEntries.
// How: mirrors builtins/collections open-addressed table layouts over InstanceMap, InstanceSet, and InstanceInternalOverflow cells so every key is traced across GC.

import builtins.collections
import oct_base.coll
import oct_base.hash
import oct_heap.cage
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_object.value
import runtime

const StrideSet: u32 = 3
const StrideMap: u32 = 4

const TSlotLive: u32 = 0
const TSlotUsed: u32 = 1
const TSlotNextSeq: u32 = 2
const TSlotBuckets: u32 = 3

const OffTableRef: u64 = 16
const OffAux32: u64 = 20
const OffColTag: u64 = 24
const CollectionCellBytes: u64 = 32

const TagCollection: u64 = 0

const TLiveBit: u64 = 1 << 40
const MaxSeq: u64 = 0xFFFF_FFFF_FFFF
const MinTableEntries: u32 = 4
const MaxTableEntries: u32 = 0x0800_0000

struct SerTableView {
    idx: u32
    cap: u32
    stride: u32
    size: u64
}

SerTableSlots(ecap: u32, stride: u32): u32 {
    return TSlotBuckets +% (2 *% ecap) +% (stride *% ecap)
}

SerTableBytes(slots: u32): u64 {
    return cell.OverflowCellSize(slots)
}

SerEntrySlot(ecap: u32, stride: u32, i: u32): u32 {
    return TSlotBuckets +% (2 *% ecap) +% (stride *% i)
}

SerSlotOff(s: u32): u64 {
    return cell.OverflowSlotOffset(s)
}

SerTableRefOf(env: &runtime.Env, col_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, col_idx, CollectionCellBytes, OffTableRef)
}

SerViewTable(env: &runtime.Env, tbl_idx: u32, stride: u32): SerTableView {
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, cell.OverflowHeaderBytes, cell.OffOverflowCap)
    denom := 2 +% stride
    cap := if slots < TSlotBuckets { u32(0) } else { (slots -% TSlotBuckets) / denom }
    return SerTableView(idx: tbl_idx, cap: cap, stride: stride, size: SerTableBytes(slots))
}

SerTableSlot(env: &runtime.Env, t: &SerTableView, s: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, t.idx, t.size, SerSlotOff(s))
}

SerSetTableRaw64(env: &runtime.Env, t: &SerTableView, s: u32, w: u64): bool {
    return env.s.bt.CellStoreValue(env.s.c, t.idx, t.size, SerSlotOff(s), w)
}

SerTableLive(env: &runtime.Env, t: &SerTableView): u32 {
    return Trunc[u32](SerTableSlot(env, t, TSlotLive))
}

SerTableUsed(env: &runtime.Env, t: &SerTableView): u32 {
    used := Trunc[u32](SerTableSlot(env, t, TSlotUsed))
    return if used > t.cap { t.cap } else { used }
}

SerTableNextSeq(env: &runtime.Env, t: &SerTableView): u64 {
    return SerTableSlot(env, t, TSlotNextSeq)
}

SerTableCompactGen(env: &runtime.Env, t: &SerTableView): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, t.idx, t.size, cell.OffOverflowHash)
}

SerSetTableCompactGen(env: &runtime.Env, t: &SerTableView, cgen: u32): bool {
    return env.s.bt.CellStoreRef32(env.s.c, t.idx, t.size, cell.OffOverflowHash, cgen)
}

SerSetTableCounts(env: &runtime.Env, t: &SerTableView, live: u32, used: u32): bool {
    return SerSetTableRaw64(env, t, TSlotLive, u64(live)) && SerSetTableRaw64(env, t, TSlotUsed, u64(used))
}

SerEntryMeta(env: &runtime.Env, t: &SerTableView, i: u32): u64 {
    s := SerEntrySlot(t.cap, t.stride, i)
    meta_off: u32 = if t.stride == StrideMap { 2 } else { 1 }
    return SerTableSlot(env, t, s +% meta_off)
}

SerEntrySeq(env: &runtime.Env, t: &SerTableView, i: u32): u64 {
    s := SerEntrySlot(t.cap, t.stride, i)
    seq_off: u32 = if t.stride == StrideMap { 3 } else { 2 }
    return SerTableSlot(env, t, s +% seq_off)
}

SerEntryKey(env: &runtime.Env, t: &SerTableView, i: u32): word.Value {
    return SerTableSlot(env, t, SerEntrySlot(t.cap, t.stride, i))
}

SerEntryVal(env: &runtime.Env, t: &SerTableView, i: u32): word.Value {
    return SerTableSlot(env, t, SerEntrySlot(t.cap, t.stride, i) +% 1)
}

/// True when `v` is a `Map` or `Set` instance (not a collection iterator).
IsRealCollection(env: &runtime.Env, v: word.Value, instance_type: u16): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != instance_type {
        return false
    }
    return env.s.bt.CellLoadRef32(env.s.c, idx, CollectionCellBytes, OffColTag) == Trunc[u32](TagCollection)
}

/// Live entry count of collection `col_idx`.
CollectionLiveCount(env: &runtime.Env, col_idx: u32, stride: u32): u32 {
    tbl_idx := SerTableRefOf(env, col_idx)
    if tbl_idx == 0 {
        return 0
    }
    tv := SerViewTable(env, tbl_idx, stride)
    return SerTableLive(env, &tv)
}

/// Allocates an empty `Map` or `Set` cell into `temps[out_slot]`.
AllocCollectionCell(env: mut runtime.Env, temps: &runtime.Temps, out_slot: u64, instance_type: u16, proto: realm.IntrinsicId): bool {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(instance_type, realm.EncodeIntrinsicProto(proto), 0, 2, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.StoreRaw32(o.idx, o.size, OffTableRef, 0) || !h.StoreRaw32(o.idx, o.size, OffAux32, 0) || !h.StoreRaw64(o.idx, o.size, OffColTag, TagCollection) {
        _ = runtime.InternalIn(env)
        return false
    }
    temps.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

SerAllocTableCell(env: mut runtime.Env, ecap: u32, stride: u32, next_seq: u64, compact_gen: u32): ?SerTableView {
    slots := SerTableSlots(ecap, stride)
    size := SerTableBytes(slots)
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(size, cell.InternalShapeOverflowStore, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tv := SerTableView(idx: idx, cap: ecap, stride: stride, size: size)
    if !h.StoreRaw32(idx, size, cell.OffOverflowHash, compact_gen) || !h.StoreRaw32(idx, size, cell.OffOverflowCap, slots) {
        _ = runtime.InternalIn(env)
        return none
    }
    if !h.StoreRaw64(idx, size, SerSlotOff(TSlotLive), 0) || !h.StoreRaw64(idx, size, SerSlotOff(TSlotUsed), 0) || !h.StoreRaw64(idx, size, SerSlotOff(TSlotNextSeq), next_seq) {
        _ = runtime.InternalIn(env)
        return none
    }
    var s := TSlotBuckets
    first_entry := SerEntrySlot(ecap, stride, 0)
    for s < first_entry {
        if !h.StoreRaw64(idx, size, SerSlotOff(s), u64(coll.EmptyBucket)) {
            _ = runtime.InternalIn(env)
            return none
        }
        s = s +% 1
    }
    for s < slots {
        if !h.InitValue(idx, size, SerSlotOff(s), word.Undefined) {
            _ = runtime.InternalIn(env)
            return none
        }
        s = s +% 1
    }
    return some(tv)
}

SerNextIdentityHash(env: mut runtime.Env): u32 {
    if env.s.state.HashSeed() == 0 {
        init := hash.IdentityHashState.New(u64(env.realm.AgentId()), env.s.secret)
        env.s.state.SetHashSeed(init.seed)
        env.s.state.SetHashCounter(init.counter)
    }
    var st := hash.IdentityHashState(seed: env.s.state.HashSeed(), counter: env.s.state.HashCounter())
    h := hash.NextIdentityHash(mut st, env.s.secret)
    env.s.state.SetHashCounter(st.counter)
    return h
}

SerObjectIdentityHash(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64): ?u32 {
    obj_idx := word.RefIndex(t.Load(&*env.vs, obj_slot))
    gc := env.s.bt.CellLoadGc(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    ov := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
    if ov != 0 {
        existing := env.s.bt.CellLoadRef32(env.s.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowHash)
        if existing != 0 {
            return some(existing)
        }
        cand := SerNextIdentityHash(env)
        cur_idx := word.RefIndex(t.Load(&*env.vs, obj_slot))
        cur_ov := env.s.bt.CellLoadRef32(env.s.c, cur_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        var h32 := cand
        if (gc & cage.GcPublic) != 0 {
            cas := env.s.bt.CellCasU32(env.s.c, cur_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, 0, cand)
            h32 = if cas.ok { cand } else { cas.value }
        } else {
            _ = env.s.bt.CellStoreRef32(env.s.c, cur_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, cand)
        }
        _ = env.s.bt.CellCasAux16(env.s.c, cur_idx, cage.ObjectHeaderBytes, 0, Trunc[u16](h32))
        return some(h32)
    }
    if (gc & cage.GcPublic) != 0 {
        h16 := env.s.bt.CellLoadAux16(env.s.c, obj_idx, cage.ObjectHeaderBytes)
        return some(if h16 != 0 { hash.MixU32(u32(h16), env.s.secret) } else { hash.MixU32(obj_idx, env.s.secret) })
    }
    h32 := SerNextIdentityHash(env)
    var h := runtime.HeapOf(mut *env.s)
    new_ov := h.Alloc(cell.OverflowHeaderBytes, cell.InternalShapeOverflowStore, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    _ = h.StoreRaw32(new_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, h32)
    _ = h.StoreRaw32(new_ov, cell.OverflowHeaderBytes, cell.OffOverflowCap, 0)
    if !h.StoreRef32(word.RefIndex(t.Load(&*env.vs, obj_slot)), cage.ObjectHeaderBytes, cage.OffOverflow, new_ov) {
        _ = runtime.InternalIn(env)
        return none
    }
    _ = env.s.bt.CellCasAux16(env.s.c, word.RefIndex(t.Load(&*env.vs, obj_slot)), cage.ObjectHeaderBytes, 0, Trunc[u16](h32))
    return some(h32)
}

SerHashBigInt(env: &runtime.Env, idx: u32): u32 {
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(idx)
    sign: u64 = if cl.IsNegative(idx) { 1 } else { 0 }
    var acc := hash.MixU64(sign | (n << 1), env.s.secret)
    var i: u64 = 0
    for i < n {
        acc = hash.MixU64(u64(acc) ^ cl.Limb(idx, n, i), env.s.secret)
        i = i +% 1
    }
    return acc
}

SerPrepareKey(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): ?u32 {
    k := collections.CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, key_slot))
    t.Store(mut *env.vs, key_slot, k)
    if word.IsNumber(k) {
        return some(hash.MixF64(value.NumberValue(k), env.s.secret))
    }
    if word.IsString(k) {
        res := env.s.Flattened(word.RefIndex(k)) else {
            _ = runtime.InternalIn(env)
            return none
        }
        t.Store(mut *env.vs, key_slot, word.EncodeStringUnchecked(res.idx))
        info := env.s.HashOf(res.idx) else {
            _ = runtime.InternalIn(env)
            return none
        }
        return some(info.Key(env.s.secret))
    }
    if word.IsObject(k) {
        return SerObjectIdentityHash(env, t, key_slot)
    }
    if word.IsSymbol(k) {
        return some(symbol.KeyHash(env.s.Cells(), word.RefIndex(k)))
    }
    if word.IsBigInt(k) {
        return some(SerHashBigInt(&*env, word.RefIndex(k)))
    }
    return some(hash.MixU64(k, env.s.secret))
}

SerProbeTable(env: &runtime.Env, t: &SerTableView, key: word.Value, key_hash: u32): (entry: ?u32, bucket: u32) {
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    var free: ?u32 = none
    for _ in 0..Cast[int](t.cap *% 2) {
        slot := Trunc[u32](SerTableSlot(env, t, TSlotBuckets +% b))
        if slot == coll.EmptyBucket {
            return (entry: none, bucket: free else { b })
        }
        if slot == coll.TombstoneBucket {
            if free.IsNone() {
                free = some(b)
            }
        } else if slot < t.cap {
            meta := SerEntryMeta(env, t, slot)
            if (meta & TLiveBit) != 0 && Trunc[u32](meta) == key_hash && collections.SameValueZero(env, SerEntryKey(env, t, slot), key) {
                return (entry: some(slot), bucket: b)
            }
        }
        b = (b +% 1) & mask
    }
    return (entry: none, bucket: free else { b })
}

SerFreeBucket(env: &runtime.Env, t: &SerTableView, key_hash: u32): ?u32 {
    mask := t.cap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](t.cap *% 2) {
        if Trunc[u32](SerTableSlot(env, t, TSlotBuckets +% b)) == coll.EmptyBucket {
            return some(b)
        }
        b = (b +% 1) & mask
    }
    return none
}

SerCopyInitSlot(env: mut runtime.Env, nt: &SerTableView, dst_slot: u32, src_tbl: &SerTableView, src_slot: u32): bool {
    v := SerTableSlot(&*env, src_tbl, src_slot)
    var h := runtime.HeapOf(mut *env.s)
    return h.InitValue(nt.idx, nt.size, SerSlotOff(dst_slot), v)
}

SerAppendCopiedEntry(env: mut runtime.Env, nt: &SerTableView, src_tbl: &SerTableView, src_entry: u32, dst_idx: u32): bool {
    meta := SerEntryMeta(&*env, src_tbl, src_entry)
    seq := SerEntrySeq(&*env, src_tbl, src_entry)
    b := SerFreeBucket(&*env, nt, Trunc[u32](meta)) else {
        return false
    }
    ds := SerEntrySlot(nt.cap, nt.stride, dst_idx)
    ss := SerEntrySlot(src_tbl.cap, src_tbl.stride, src_entry)
    if !SerCopyInitSlot(env, nt, ds, src_tbl, ss) {
        return false
    }
    if nt.stride == StrideMap && !SerCopyInitSlot(env, nt, ds +% 1, src_tbl, ss +% 1) {
        return false
    }
    meta_off: u32 = if nt.stride == StrideMap { 2 } else { 1 }
    seq_off: u32 = if nt.stride == StrideMap { 3 } else { 2 }
    return SerSetTableRaw64(&*env, nt, ds +% meta_off, meta) && SerSetTableRaw64(&*env, nt, ds +% seq_off, seq) && SerSetTableRaw64(&*env, nt, TSlotBuckets +% b, u64(dst_idx))
}

SerGrowCollectionTable(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, new_ecap: u32, stride: u32): ?SerTableView {
    old_idx0 := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    ot0 := SerViewTable(&*env, old_idx0, stride)
    next_seq := SerTableNextSeq(&*env, &ot0)
    cgen := SerTableCompactGen(&*env, &ot0) +% 1
    nt := SerAllocTableCell(env, new_ecap, stride, next_seq, cgen) else {
        return none
    }
    old_idx := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    ot := SerViewTable(&*env, old_idx, stride)
    used := SerTableUsed(&*env, &ot)
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        if (SerEntryMeta(&*env, &ot, src) & TLiveBit) != 0 {
            if !SerAppendCopiedEntry(env, &nt, &ot, src, dst) {
                _ = runtime.InternalIn(env)
                return none
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SerSetTableCounts(&*env, &nt, dst, dst) {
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

/// Inserts or updates `(temps[key_slot], temps[val_slot])` (for `StrideMap`) or `temps[key_slot]` (for `StrideSet`)
/// in collection `temps[col_slot]`.
CollectionPut(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, val_slot: u64, stride: u32): bool {
    key_hash := SerPrepareKey(env, temps, key_slot) else {
        return false
    }
    var tbl_idx := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        nt := SerAllocTableCell(env, MinTableEntries, stride, 0, 0) else {
            return false
        }
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, col_slot)), CollectionCellBytes, OffTableRef, nt.idx) {
            _ = runtime.InternalIn(env)
            return false
        }
        tbl_idx = nt.idx
    }
    var tv := SerViewTable(&*env, tbl_idx, stride)
    var pr := SerProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    if existing_idx := pr.entry {
        if stride == StrideMap {
            var h := runtime.HeapOf(mut *env.s)
            s := SerEntrySlot(tv.cap, stride, existing_idx)
            if !h.StoreValue(tv.idx, tv.size, SerSlotOff(s +% 1), temps.Load(&*env.vs, val_slot)) {
                _ = runtime.InternalIn(env)
                return false
            }
        }
        return true
    }
    live := SerTableLive(&*env, &tv)
    used := SerTableUsed(&*env, &tv)
    if used >= tv.cap {
        if tv.cap >= MaxTableEntries {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Collection maximum size exceeded")
            return false
        }
        tv = SerGrowCollectionTable(env, temps, col_slot, tv.cap *% 2, stride) else {
            return false
        }
        pr = SerProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash)
    }
    seq := SerTableNextSeq(&*env, &tv) +% 1
    if seq > MaxSeq {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Collection sequence limit exceeded")
        return false
    }
    es := SerEntrySlot(tv.cap, stride, used)
    bucket := pr.bucket
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(tv.idx, tv.size, SerSlotOff(es), temps.Load(&*env.vs, key_slot)) {
        _ = runtime.InternalIn(env)
        return false
    }
    if stride == StrideMap && !h.StoreValue(tv.idx, tv.size, SerSlotOff(es +% 1), temps.Load(&*env.vs, val_slot)) {
        _ = runtime.InternalIn(env)
        return false
    }
    meta_off: u32 = if stride == StrideMap { 2 } else { 1 }
    seq_off: u32 = if stride == StrideMap { 3 } else { 2 }
    if !SerSetTableRaw64(&*env, &tv, es +% meta_off, u64(key_hash) | TLiveBit) || !SerSetTableRaw64(&*env, &tv, es +% seq_off, seq) || !SerSetTableRaw64(&*env, &tv, TSlotNextSeq, seq) || !SerSetTableRaw64(&*env, &tv, TSlotBuckets +% bucket, u64(used)) || !SerSetTableCounts(&*env, &tv, live +% 1, used +% 1) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Looks up `temps[key_slot]` in `Map` `temps[col_slot]`, returning its `u32` ID if found (none on miss, `err` on fault).
IdentityMapGet(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64): (found: bool, id: u32, ok: bool) {
    key_hash := SerPrepareKey(env, temps, key_slot) else {
        return (found: false, id: 0, ok: false)
    }
    tbl_idx := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        return (found: false, id: 0, ok: true)
    }
    tv := SerViewTable(&*env, tbl_idx, StrideMap)
    if tv.cap == 0 || SerTableLive(&*env, &tv) == 0 {
        return (found: false, id: 0, ok: true)
    }
    i := SerProbeTable(&*env, &tv, temps.Load(&*env.vs, key_slot), key_hash).entry else {
        return (found: false, id: 0, ok: true)
    }
    w := SerEntryVal(&*env, &tv, i)
    id := if word.IsInt32(w) { Cast[u32](word.UnboxInt32(w)) } else { Trunc[u32](Cast[u64](value.NumberValue(w))) }
    return (found: true, id: id, ok: true)
}

/// Inserts `temps[key_slot] -> id` into `IdentityMap` `temps[col_slot]`, using `temps[tmp_val_slot]` as scratch.
IdentityMapSet(env: mut runtime.Env, temps: &runtime.Temps, col_slot: u64, key_slot: u64, tmp_val_slot: u64, id: u32): bool {
    v := if id <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](id)) } else { word.Box(f64(id)) }
    temps.Store(mut *env.vs, tmp_val_slot, v)
    return CollectionPut(env, temps, col_slot, key_slot, tmp_val_slot, StrideMap)
}

/// Appends all live entries of collection `temps[col_slot]` in insertion order onto `temps[out_arr_slot]`
/// starting at `start_idx`, returning the count of items pushed (2*live for Map, live for Set), or none on error.
SnapshotCollectionEntries(
    env: mut runtime.Env,
    temps: &runtime.Temps,
    col_slot: u64,
    out_arr_slot: u64,
    start_idx: u32,
    stride: u32,
): ?u32 {
    tbl_idx := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
    if tbl_idx == 0 {
        return some(0)
    }
    tv0 := SerViewTable(&*env, tbl_idx, stride)
    used := SerTableUsed(&*env, &tv0)
    var out_n: u32 = 0
    var i: u32 = 0
    for i < used {
        if Poll(env, u64(i)) == word.Term {
            return none
        }
        cur_tbl := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
        tv := SerViewTable(&*env, cur_tbl, stride)
        if i >= SerTableUsed(&*env, &tv) {
            break
        }
        if (SerEntryMeta(&*env, &tv, i) & TLiveBit) != 0 {
            k := SerEntryKey(&*env, &tv, i)
            if !runtime.SetItemIn(env, temps, out_arr_slot, start_idx +% out_n, k) {
                return none
            }
            out_n = out_n +% 1
            if stride == StrideMap {
                cur_tbl2 := SerTableRefOf(&*env, word.RefIndex(temps.Load(&*env.vs, col_slot)))
                tv2 := SerViewTable(&*env, cur_tbl2, stride)
                v := SerEntryVal(&*env, &tv2, i)
                if !runtime.SetItemIn(env, temps, out_arr_slot, start_idx +% out_n, v) {
                    return none
                }
                out_n = out_n +% 1
            }
        }
        i = i +% 1
    }
    return some(out_n)
}
