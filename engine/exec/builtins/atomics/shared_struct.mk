// Why: Provides safe concurrent field/element access, publication of nursery values into public space, and `Atomics` operations for `SharedStruct` and `SharedArray`.
// What: `SharedSlotTarget`, `IsSharedStructOrArray`, `PublishSharedFieldValue`, `ResolveSharedSlotKey`, `ResolvePropertyKey`, `SharedReadByTarget`, `SharedWriteByKey`, `SharedAtomicLoadIn`, `SharedAtomicStoreIn`, `SharedAtomicExchangeIn`, `SharedAtomicCompareExchangeIn`, `NewSharedArrayIn`, `SharedArrayConstructor`.
// How: Validates allowed shared-field values (primitives, `SharedStruct`, `SharedArray`, `Mutex`, `Condition`), promotes non-public strings, BigInts, and symbols into public space under release/acquire fences before publishing references, and performs aligned 64-bit atomic operations.

import oct_heap.cage
import oct_heap.halo
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.value
import runtime
import std.atomic

/// Temps slot holding the target shared struct/array object across property-key conversion and value publication.
const SlotSharedObj: u64 = 0

/// Temps slot holding the value/expected argument across publication and `SameValue` checks.
const SlotSharedVal: u64 = 1

/// Temps slot holding the replacement value for `Atomics.compareExchange`.
const SlotSharedRep: u64 = 2

/// Temps slot holding `prev` loaded during `Atomics.compareExchange` across `SameValue`.
const SlotSharedPrev: u64 = 3

/// Shared target layout resolved from a `SharedStruct` or `SharedArray`.
export struct SharedSlotTarget {
    /// True when the receiver is `InstanceSharedArray`, false for `InstanceSharedStruct`.
    export is_array: bool
    /// True when the named property or element index exists (`SharedStruct` declared field or `0 <= idx < length`).
    export found: bool
    /// True when the property is `SharedArray.length` (read-only).
    export is_length: bool
    /// Shared struct field slot index or shared array element index.
    export slot_or_index: u32
    /// Cached array length for `SharedArray`.
    export array_len: u32
}

const NotSharedTarget: SharedSlotTarget = SharedSlotTarget(
    is_array: false,
    found: false,
    is_length: false,
    slot_or_index: 0,
    array_len: 0,
)

/// Returns true when `v` is a `SharedStruct` or `SharedArray` object.
export IsSharedStructOrArray(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return false
    }
    if (idx >> 12) >= env.s.bt.CommittedLen() {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    it := env.ss.GetShape(sid).instance_type
    return it == exotic.InstanceSharedStruct || it == exotic.InstanceSharedArray
}

/// Returns true when `idx` already lives in an image block or has `GcPublic` set.
IsPublicCell(env: &runtime.Env, idx: u32): bool {
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return false
    }
    blk := idx >> 12
    if blk >= env.s.bt.CommittedLen() {
        return false
    }
    st := env.s.bt.LoadState(blk)
    if st == trusted.BlockStatePublic || st == trusted.BlockStateImage {
        return true
    }
    return (env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0
}

// Appends publish entries for a flat/slice string and its breadcrumbs, duplicating the minimal
// single-primitive path from `agents/publish.mk` without importing `agents`.
PushStringPublishEntries(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    cl: string.Cells,
    idx: u32,
    added: mut Map[u32, bool],
    entries: mut List[halo.PublishEntry],
    ref_slots: mut List[halo.PublishRefSlot],
): int {
    if (cl.Gc(idx) & cage.GcPublic) != 0 {
        return -1
    }
    form := cl.Form(idx)
    sz := cl.CellSize(idx)
    if form == string.FormSlice {
        par := cl.SliceParent(idx) else { 0 }
        if par != 0 && (cl.Gc(par) & cage.GcPublic) == 0 {
            psz := cl.CellSize(par)
            if !added.Has(&par) {
                added.Set(par, true) else { return -2 }
                entries.Push(halo.PublishEntry(idx: par, size_bytes: psz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
            }
            if crumbs := cl.FlatCrumbs(par) {
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
                    added.Set(crumbs, true) else { return -2 }
                    csz := u64(bt.CellLoadRef32(c, crumbs, cage.ObjectHeaderBytes, 8)) *% 8 +% 16
                    entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
                }
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
                    ref_slots.Push(halo.PublishRefSlot(holder: par, holder_bytes: psz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
                }
            }
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: par)) else { return -2 }
        }
        var pos := -1
        if !added.Has(&idx) {
            pos = entries.Items().Len()
            added.Set(idx, true) else { return -2 }
            entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: true, slice_parent: par)) else { return -2 }
        }
        return pos
    }
    var pos := -1
    if !added.Has(&idx) {
        pos = entries.Items().Len()
        added.Set(idx, true) else { return -2 }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
    }
    if crumbs := cl.FlatCrumbs(idx) {
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
            added.Set(crumbs, true) else { return -2 }
            csz := u64(bt.CellLoadRef32(c, crumbs, cage.ObjectHeaderBytes, 8)) *% 8 +% 16
            entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
        }
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
        }
    }
    return pos
}

// Publishes a non-public String, BigInt, or Symbol cell into public space.
PublishPrimitiveRef(env: mut runtime.Env, val: word.Value): ?word.Value {
    t := runtime.ReserveTopWith(env, [val][..]) else {
        return none
    }
    defer runtime.Release(env, t)

    if word.IsString(t.Load(&*env.vs, 0)) {
        cur_s := t.Load(&*env.vs, 0)
        prep := env.s.PrepareForPublish(word.RefIndex(cur_s)) else err {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory preparing shared string")
            _ = err
            return none
        }
        t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(prep))
        if IsPublicCell(&*env, prep) {
            // release; pairs with the acquire in SharedReadByTarget
            atomic.Fence(atomic.Release)
            return some(t.Load(&*env.vs, 0))
        }
    } else {
        cur_sym := t.Load(&*env.vs, 0)
        if word.IsSymbol(cur_sym) {
            sidx := word.RefIndex(cur_sym)
            if !IsPublicCell(&*env, sidx) {
                symbol.PrepareSymbolForPublish(mut *env.s, sidx) else err {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory preparing shared symbol")
                    _ = err
                    return none
                }
            }
        }
    }

    if IsPublicCell(&*env, word.RefIndex(t.Load(&*env.vs, 0))) {
        // release; pairs with the acquire in SharedReadByTarget
        atomic.Fence(atomic.Release)
        return some(t.Load(&*env.vs, 0))
    }

    var sc := env.scratch.Sub() else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared primitive")
        return none
    }
    defer sc.Free()

    var added := Map[u32, bool].New(&sc)
    var entries := List[halo.PublishEntry].New(&sc)
    var ref_slots := List[halo.PublishRefSlot].New(&sc)
    defer {
        _ = entries.Done()
        _ = ref_slots.Done()
    }

    // Reload from Temps inside each branch so no raw word crosses any potential collect/throw.
    var root_pos: int = 0
    if word.IsString(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        pos := PushStringPublishEntries(env.s.c, &*env.s.bt, env.s.Cells(), idx, mut added, mut entries, mut ref_slots)
        if pos == -2 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared string")
            return none
        }
        if pos >= 0 {
            root_pos = pos
        }
    } else if word.IsBigInt(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        limbs := env.s.bt.CellLoadRef32(env.s.c, idx, 16, 8)
        bsz := u64(16) +% (u64(limbs) << 3)
        added.Set(idx, true) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared BigInt")
            return none
        }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: bsz, is_string: false, is_slice: false, slice_parent: 0)) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared BigInt")
            return none
        }
    } else if word.IsSymbol(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        added.Set(idx, true) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared symbol")
            return none
        }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: symbol.SymbolCellBytes, is_string: false, is_slice: false, slice_parent: 0)) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared symbol")
            return none
        }
        idx_sym := word.RefIndex(t.Load(&*env.vs, 0))
        cl := env.s.Cells()
        desc := symbol.Description(cl, idx_sym)
        if word.IsString(desc) {
            d_idx := word.RefIndex(desc)
            if (cl.Gc(d_idx) & cage.GcPublic) == 0 {
                if PushStringPublishEntries(env.s.c, &*env.s.bt, cl, d_idx, mut added, mut entries, mut ref_slots) == -2 {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared symbol description")
                    return none
                }
                ref_slots.Push(halo.PublishRefSlot(holder: word.RefIndex(t.Load(&*env.vs, 0)), holder_bytes: symbol.SymbolCellBytes, offset: 16, is_ref32: false, is_bigint: false, target: d_idx)) else {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory publishing shared symbol description")
                    return none
                }
            }
        }
    } else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "shared struct fields may hold only primitives, shared structs, or shared arrays")
        return none
    }

    // Reserve public_starts tracking & verify Heap capability pair BEFORE PublishStep3 mutates/promotes cells
    // so an OOM or invalid capability cannot leave half-committed forwarding pointers.
    if !env.pk.Pairs(&*env.s.agent_cx) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory committing public bits")
        return none
    }
    for e in entries.Items() {
        blk := e.idx >> 12
        st := env.s.bt.LoadState(blk)
        if st == trusted.BlockStateOldPrivate || st == trusted.BlockStateMixed {
            if !env.cycle.pub_starts.EnsureBlock(blk) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory tracking public start")
                return none
            }
        }
    }

    _ = runtime.RunPublishStep3(&sc, env, mut entries, ref_slots.Items()) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory moving primitive to public space")
        return none
    }
    backstop := env.s.bctx.BackstopEnabled()
    pub_cycle := env.cycle.ActivePublicCycle()
    hp := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "out of memory committing public bits")
        return none
    }
    _ = halo.CommitPublishBitsInCycle(&hp, env.s.c, mut *env.s.bt, mut env.cycle.pub_starts, entries.Items(), backstop, env.cycle.pub_gc, pub_cycle)
    // PublishStep3's string shortcut forwards the nursery original to a thin string and writes the public copy
    // address into entries[root_pos].idx, so rebuild the reference word from entries[root_pos].idx.
    pub_idx := entries.Items()[root_pos].idx
    cur_after := t.Load(&*env.vs, 0)
    pub_word := if word.IsString(cur_after) {
        word.EncodeStringUnchecked(pub_idx)
    } else if word.IsBigInt(cur_after) {
        word.EncodeBigIntUnchecked(pub_idx)
    } else {
        word.EncodeSymbolUnchecked(pub_idx)
    }
    // release; pairs with the acquire in SharedAtomicLoadIn
    atomic.Fence(atomic.Release)
    return some(pub_word)
}

/// Validates `val` as shareable and publishes non-public Strings, BigInts, or Symbols into public space.
/// Throws `TypeError` (returns `none`) BEFORE any field store on disallowed values. May collect; callers must reload
/// any heap handles from `runtime.Temps` after this returns.
export PublishSharedFieldValue(env: mut runtime.Env, val: word.Value): ?word.Value {
    if word.IsSentinel(val) || word.IsInternalSpecial(val) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "invalid value for shared struct field")
        return none
    }
    if !word.IsReference(val) {
        return some(val)
    }
    if word.IsObject(val) {
        if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), val) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "shared struct field may hold only primitives, shared structs, shared arrays, mutexes, or conditions")
            return none
        }
        return some(val)
    }
    if word.IsString(val) || word.IsBigInt(val) || word.IsSymbol(val) {
        return PublishPrimitiveRef(env, val)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "invalid reference value for shared struct field")
    return none
}

// Formats u32 `n` into `buf` and looks up an already-interned atom in `env` without allocating (`SharedStruct` read miss safety).
FindIndexAtom(env: &runtime.Env, n: u32): ?u32 {
    var buf: [16]u8 = [0; 16]
    var pos: int = 16
    var v := n
    if v == 0 {
        pos -= 1
        buf[pos] = 48
    } else {
        for v > 0 {
            pos -= 1
            buf[pos] = 48 +% Trunc[u8](v % 10)
            v = v / 10
        }
    }
    slice := buf[pos..16]
    info := string.InfoOfBytes(slice, env.s.secret)
    p := string.BytesProbe(slice)
    return env.atoms.Find(env.s.Cells(), &p, info.Key(env.s.secret))
}

/// Resolves property key `k` on a `SharedStruct` or `SharedArray` (`obj` is already validated to be one).
/// Never allocates or interns atoms on property misses.
export ResolveSharedSlotKey(env: &runtime.Env, obj: u32, k: prop.PropertyKey): SharedSlotTarget {
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return NotSharedTarget
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type == exotic.InstanceSharedArray {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj)
        match k {
            prop.PropertyKey.Index(i) {
                return SharedSlotTarget(
                    is_array: true,
                    found: i < len,
                    is_length: false,
                    slot_or_index: i,
                    array_len: len,
                )
            }
            prop.PropertyKey.Named(k: pk) {
                key_idx := word.RefIndex(pk.word)
                return SharedSlotTarget(
                    is_array: true,
                    found: key_idx == env.names.length,
                    is_length: key_idx == env.names.length,
                    slot_or_index: 0,
                    array_len: len,
                )
            }
        }
    }
    if rec.instance_type != exotic.InstanceSharedStruct || u32(rec.prop_count) == 0 {
        return NotSharedTarget
    }
    var key_idx: u32 = 0
    var key_hash: u32 = 0
    match k {
        prop.PropertyKey.Named(k: pk) {
            key_idx = word.RefIndex(pk.word)
            key_hash = pk.hash
        }
        prop.PropertyKey.Index(i) {
            key_idx = FindIndexAtom(env, i) else {
                return NotSharedTarget
            }
            key_hash = env.s.Cells().HashField(key_idx)
        }
    }
    if desc := env.ss.LookupOwn(sid, &rec, key_idx, key_hash).found {
        return SharedSlotTarget(
            is_array: false,
            found: true,
            is_length: false,
            slot_or_index: desc.slot,
            array_len: 0,
        )
    }
    // Linear fallback when index-atom HashField stores numeric index rather than keyed hash and shape has an own-key table.
    if u32(rec.prop_count) > 0 {
        var di: u32 = 0
        for di < u32(rec.prop_count) {
            d := rec.descriptors.At(di)
            if shape.DescriptorKey(d) == key_idx {
                return SharedSlotTarget(
                    is_array: false,
                    found: true,
                    is_length: false,
                    slot_or_index: shape.DescriptorSlot(d),
                    array_len: 0,
                )
            }
            di = di +% 1
        }
    }
    return SharedSlotTarget(is_array: false, found: false, is_length: false, slot_or_index: 0, array_len: 0)
}

/// Converts arbitrary JS key `raw_key` into a `prop.PropertyKey` without losing roots (caller holds `obj` in Temps).
export ResolvePropertyKey(env: mut runtime.Env, raw_key: word.Value): ?prop.PropertyKey {
    if k := prop.KeyNoAlloc(env.s.Cells(), raw_key) {
        return some(k)
    }
    pk := runtime.ToPropertyKey(env, raw_key)
    if word.IsSentinel(pk) {
        return none
    }
    res := prop.ToPropertyKey(mut *env.s, env.atoms, pk) else err {
        _ = err
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "property key conversion failed")
        return none
    }
    if res.IsNone() {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "invalid property key")
        return none
    }
    return res
}

/// Reads a `SharedStruct` field or `SharedArray` property/element using a relaxed aligned 8-byte load plus an acquire fence.
export SharedReadByTarget(env: &runtime.Env, obj: u32, target: SharedSlotTarget): word.Value {
    if !target.found {
        return word.Undefined
    }
    if target.is_array {
        if target.is_length {
            return value.FromNumber(f64(target.array_len))
        }
        sz := exotic.SharedArrayCellSize(target.array_len)
        off := exotic.SharedArrayElementOffset(target.slot_or_index)
        r := env.s.c.LoadAlignedWordRelaxed(obj, sz, off)
        if !r.ok {
            return word.Undefined
        }
        if word.IsReference(r.val) {
            // acquire; pairs with release fence on publication and stores
            atomic.Fence(atomic.Acquire)
        }
        return r.val
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    sz := exotic.SharedStructCellSize(u32(rec.inline_cap))
    off := exotic.SharedStructFieldOffset(target.slot_or_index)
    r := env.s.c.LoadAlignedWordRelaxed(obj, sz, off)
    if !r.ok {
        return word.Undefined
    }
    if word.IsReference(r.val) {
        // acquire; pairs with release fence on publication and stores
        atomic.Fence(atomic.Acquire)
    }
    return r.val
}

/// Stores `val` into a `SharedStruct` field or `SharedArray` element after shareability validation and publication,
/// using a relaxed aligned 8-byte store plus a release fence. Returns `val` (or `word.Exc`).
export SharedWriteByKey(
    env: mut runtime.Env,
    t: &runtime.Temps,
    obj_slot: u64,
    val_slot: u64,
    key: prop.PropertyKey,
    strict: bool,
): word.Value {
    obj := word.RefIndex(t.Load(&*env.vs, obj_slot))
    target := ResolveSharedSlotKey(&*env, obj, key)
    if !target.found || target.is_length {
        if strict {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot assign to non-existent or read-only property on shared object")
        }
        return t.Load(&*env.vs, val_slot)
    }
    pub_val := PublishSharedFieldValue(env, t.Load(&*env.vs, val_slot)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, val_slot, pub_val)
    if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, val_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "disallowed value for shared struct field")
    }
    // Reload obj index and value after PublishSharedFieldValue and validation.
    obj_after := word.RefIndex(t.Load(&*env.vs, obj_slot))
    var sz: u64 = 0
    var off: u64 = 0
    if target.is_array {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj_after)
        if target.slot_or_index >= len {
            if strict {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArray index out of bounds")
            }
            return t.Load(&*env.vs, val_slot)
        }
        sz = exotic.SharedArrayCellSize(len)
        off = exotic.SharedArrayElementOffset(target.slot_or_index)
    } else {
        sid := env.s.bt.CellLoadShapeId(env.s.c, obj_after, cage.ObjectHeaderBytes)
        rec := env.ss.GetShape(sid)
        sz = exotic.SharedStructCellSize(u32(rec.inline_cap))
        off = exotic.SharedStructFieldOffset(target.slot_or_index)
    }
    val_to_store := t.Load(&*env.vs, val_slot)
    if word.IsReference(val_to_store) {
        // release; pairs with the acquire in SharedReadByTarget
        atomic.Fence(atomic.Release)
    }
    if !env.s.c.StoreAlignedWordRelaxed(obj_after, sz, off, val_to_store) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, val_slot)
}

// Resolves writable shared slot index (boxed as JS Number) for `Atomics.{load, store, exchange, compareExchange}`.
SharedAtomicTargetSlot(
    env: mut runtime.Env,
    t: &runtime.Temps,
    obj_slot: u64,
    raw_key: word.Value,
): ?word.Value {
    pk := ResolvePropertyKey(env, raw_key) else {
        return none
    }
    obj := word.RefIndex(t.Load(&*env.vs, obj_slot))
    target := ResolveSharedSlotKey(&*env, obj, pk)
    if target.is_array {
        if target.is_length || !target.found {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics target on SharedArray must be an in-bounds element index")
            return none
        }
        return some(value.FromNumber(f64(target.slot_or_index)))
    }
    if !target.found {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics target property does not exist on SharedStruct")
        return none
    }
    return some(value.FromNumber(f64(target.slot_or_index)))
}

// Computes `(cell_size, field_offset)` for a live `SharedStruct` or `SharedArray` cell and validated slot number.
ResolveAtomicCellOffset(env: &runtime.Env, obj: u32, slot_val: word.Value): (cell_size: u64, field_offset: u64) {
    slot_idx := Trunc[u32](Cast[u64](value.NumberValue(slot_val)))
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type == exotic.InstanceSharedArray {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj)
        return (
            cell_size: exotic.SharedArrayCellSize(len),
            field_offset: exotic.SharedArrayElementOffset(slot_idx),
        )
    }
    return (
        cell_size: exotic.SharedStructCellSize(u32(rec.inline_cap)),
        field_offset: exotic.SharedStructFieldOffset(slot_idx),
    )
}

/// `Atomics.load(sharedObj, field)`: seq-cst aligned 8-byte read.
export SharedAtomicLoadIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, SlotSharedObj, runtime.Arg(&*env, fp, 0))
    slot_val := SharedAtomicTargetSlot(env, t, SlotSharedObj, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    obj := word.RefIndex(t.Load(&*env.vs, SlotSharedObj))
    loc := ResolveAtomicCellOffset(&*env, obj, slot_val)
    r := env.s.c.LoadAlignedWordSeqCst(obj, loc.cell_size, loc.field_offset)
    if !r.ok {
        return runtime.InternalIn(env)
    }
    if word.IsReference(r.val) {
        // acquire; pairs with the release in PublishPrimitiveRef
        atomic.Fence(atomic.Acquire)
    }
    return r.val
}

/// `Atomics.store(sharedObj, field, value)`: validates shareability and publishes, then performs seq-cst store.
export SharedAtomicStoreIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, SlotSharedObj, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SlotSharedVal, runtime.Arg(&*env, fp, 2))
    slot_val := SharedAtomicTargetSlot(env, t, SlotSharedObj, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    t_slot := runtime.ReserveTopWith(env, [slot_val][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t_slot)
    pub_val := PublishSharedFieldValue(env, t.Load(&*env.vs, SlotSharedVal)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, SlotSharedVal, pub_val)
    if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, SlotSharedVal)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "disallowed value for shared struct field")
    }
    val_to_store := t.Load(&*env.vs, SlotSharedVal)
    if word.IsReference(val_to_store) {
        // release; pairs with the acquire in SharedAtomicLoadIn
        atomic.Fence(atomic.Release)
    }
    obj := word.RefIndex(t.Load(&*env.vs, SlotSharedObj))
    loc := ResolveAtomicCellOffset(&*env, obj, t_slot.Load(&*env.vs, 0))
    if !env.s.c.StoreAlignedWordSeqCst(obj, loc.cell_size, loc.field_offset, val_to_store) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, SlotSharedVal)
}

/// `Atomics.exchange(sharedObj, field, value)`: validates shareability and publishes, then performs seq-cst swap.
export SharedAtomicExchangeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, SlotSharedObj, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SlotSharedVal, runtime.Arg(&*env, fp, 2))
    slot_val := SharedAtomicTargetSlot(env, t, SlotSharedObj, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    t_slot := runtime.ReserveTopWith(env, [slot_val][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t_slot)
    pub_val := PublishSharedFieldValue(env, t.Load(&*env.vs, SlotSharedVal)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, SlotSharedVal, pub_val)
    if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, SlotSharedVal)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "disallowed value for shared struct field")
    }
    val_to_store := t.Load(&*env.vs, SlotSharedVal)
    if word.IsReference(val_to_store) {
        // release; pairs with the acquire in SharedAtomicLoadIn
        atomic.Fence(atomic.Release)
    }
    obj := word.RefIndex(t.Load(&*env.vs, SlotSharedObj))
    loc := ResolveAtomicCellOffset(&*env, obj, t_slot.Load(&*env.vs, 0))
    r := env.s.c.ExchangeAlignedWordSeqCst(obj, loc.cell_size, loc.field_offset, val_to_store)
    if !r.ok {
        return runtime.InternalIn(env)
    }
    if word.IsReference(r.prev) {
        // acquire; pairs with the release in PublishPrimitiveRef
        atomic.Fence(atomic.Acquire)
    }
    return r.prev
}

/// `Atomics.compareExchange(sharedObj, field, expected, replacement)`: validates and publishes replacement,
/// then performs seq-cst CAS matching JS `SameValue` (one hardware `lock cmpxchg` when `expected` word matches directly).
export SharedAtomicCompareExchangeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, SlotSharedObj, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SlotSharedVal, runtime.Arg(&*env, fp, 2))
    t.Store(mut *env.vs, SlotSharedRep, runtime.Arg(&*env, fp, 3))
    slot_val := SharedAtomicTargetSlot(env, t, SlotSharedObj, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    t_slot := runtime.ReserveTopWith(env, [slot_val][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t_slot)
    pub_rep := PublishSharedFieldValue(env, t.Load(&*env.vs, SlotSharedRep)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, SlotSharedRep, pub_rep)
    if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, SlotSharedRep)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "disallowed value for shared struct field")
    }
    rep_init := t.Load(&*env.vs, SlotSharedRep)
    if word.IsReference(rep_init) {
        // release; pairs with the acquire in SharedAtomicLoadIn
        atomic.Fence(atomic.Release)
    }
    obj := word.RefIndex(t.Load(&*env.vs, SlotSharedObj))
    loc0 := ResolveAtomicCellOffset(&*env, obj, t_slot.Load(&*env.vs, 0))
    exp_init := t.Load(&*env.vs, SlotSharedVal)
    res0 := env.s.c.CompareExchangeAlignedWordSeqCst(obj, loc0.cell_size, loc0.field_offset, exp_init, t.Load(&*env.vs, SlotSharedRep))
    if !res0.ok {
        return runtime.InternalIn(env)
    }
    if res0.swapped {
        if word.IsReference(res0.prev) {
            // acquire; pairs with the release in PublishPrimitiveRef
            atomic.Fence(atomic.Acquire)
        }
        return res0.prev
    }
    t.Store(mut *env.vs, SlotSharedPrev, res0.prev)
    // Slow retry when `prev` and `expected` are distinct cells (or non-canonical numbers) that are SameValue-equal.
    for {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        prev_cur := t.Load(&*env.vs, SlotSharedPrev)
        exp_orig := t.Load(&*env.vs, SlotSharedVal)
        may_eq := (word.IsString(prev_cur) && word.IsString(exp_orig)) || (word.IsBigInt(prev_cur) && word.IsBigInt(exp_orig)) || (word.IsNumber(prev_cur) && word.IsNumber(exp_orig))
        if !may_eq {
            if word.IsReference(prev_cur) {
                // acquire; pairs with the release in PublishPrimitiveRef
                atomic.Fence(atomic.Acquire)
            }
            return prev_cur
        }
        if word.IsString(exp_orig) {
            flat := env.s.Flatten(word.RefIndex(exp_orig)) else err {
                return runtime.Fault(env, err)
            }
            cur_exp := t.Load(&*env.vs, SlotSharedVal)
            if flat != word.RefIndex(cur_exp) {
                t.Store(mut *env.vs, SlotSharedVal, word.EncodeStringUnchecked(flat))
            }
        }
        eq := runtime.SameValue(mut *env.s, t.Load(&*env.vs, SlotSharedPrev), t.Load(&*env.vs, SlotSharedVal)) else err {
            return runtime.Fault(env, err)
        }
        if !eq {
            prev_out := t.Load(&*env.vs, SlotSharedPrev)
            if word.IsReference(prev_out) {
                // acquire; pairs with the release in PublishPrimitiveRef
                atomic.Fence(atomic.Acquire)
            }
            return prev_out
        }
        cas_exp := t.Load(&*env.vs, SlotSharedPrev)
        rep_now := t.Load(&*env.vs, SlotSharedRep)
        obj_now := word.RefIndex(t.Load(&*env.vs, SlotSharedObj))
        loc_now := ResolveAtomicCellOffset(&*env, obj_now, t_slot.Load(&*env.vs, 0))
        res := env.s.c.CompareExchangeAlignedWordSeqCst(obj_now, loc_now.cell_size, loc_now.field_offset, cas_exp, rep_now)
        if !res.ok {
            return runtime.InternalIn(env)
        }
        if res.swapped {
            if word.IsReference(res.prev) {
                // acquire; pairs with the release in PublishPrimitiveRef
                atomic.Fence(atomic.Acquire)
            }
            return res.prev
        }
        t.Store(mut *env.vs, SlotSharedPrev, res.prev)
    }
}

/// Allocates a `SharedArray` of `length` elements directly in public space.
export NewSharedArrayIn(env: mut runtime.Env, length: u32): word.Value {
    if !env.jobs.ExperimentalStructs() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArray requires experimental_structs")
    }
    if length > exotic.MaxSharedArrayLength {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArray length exceeds maximum")
    }
    sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else err {
        return runtime.Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    idx := exotic.SharedArrayCreate(
        mut *env.s.public,
        env.s.c,
        env.s.tbl,
        env.s.pool,
        mut *env.s.bt,
        mut *env.s.chunks,
        &*env.s.agent_cx,
        sid,
        &rec,
        length,
    ) else err {
        return runtime.Fault(env, err)
    }
    return word.EncodeObjectUnchecked(idx)
}

/// The native constructor of `new SharedArray(length)`.
export SharedArrayConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if !env.jobs.ExperimentalStructs() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArray requires experimental_structs")
    }
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor SharedArray requires 'new'")
    }
    idx_w := runtime.ToIndex(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(idx_w) {
        return idx_w
    }
    n := value.NumberValue(idx_w)
    if n > f64(exotic.MaxSharedArrayLength) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArray length exceeds maximum")
    }
    return NewSharedArrayIn(env, Cast[u32](n))
}
