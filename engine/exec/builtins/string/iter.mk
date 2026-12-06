// Why: String.prototype[@@iterator] and %StringIteratorPrototype%.next yield single UTF-16 code units or full surrogate pairs as strings.
//
// What: StringProtoSymbolIterator and StringIteratorNext.
//
// How: Stores the iterated string and next UTF-16 index in a tagged InstanceGenerator cell and reloads the index from the rooted cell across string allocations.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

/// Fixed cell size of `cell.InstanceGenerator` (`16 + 3 * 8 = 40`).
const StrIterCellBytes: u64 = cage.ObjectHeaderBytes +% 24

/// Byte offset of raw tag word (`MagicStringIter`, word 2).
const OffStrIterTag: u64 = cage.ObjectHeaderBytes

/// Byte offset of `[[IteratedString]]` (`FieldKindValue`, word 3; `undefined` when exhausted).
const OffStrIterString: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of unused `FieldKindRef32Lo` (word 4 low).
const OffStrIterRefLo: u64 = cage.ObjectHeaderBytes +% 16

/// Byte offset of `[[StringIteratorNextIndex]]` (`u32`, word 4 high).
const OffStrIterNextIdx: u64 = cage.ObjectHeaderBytes +% 20

/// Magic prefix (`"LXSI"` in high 32 bits) distinguishing StringIterator from Array/RegExp/IteratorHelper generators.
const MagicStringIter: u64 = 0x4C58_5349_0000_0000
const StrIterMagicMask: u64 = 0xFFFF_FFFF_0000_0000

const SITIter: u64 = 0
const SITStr: u64 = 1
const SITVal: u64 = 2
const SITObj: u64 = 3
const SITCells: u64 = 4

/// Creates `{ value: t[val_slot], done }` using `t[obj_slot]` as a GC root (ECMA-262 7.4.17).
CreateStringIterResult(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, obj_slot: u64, done: bool): word.Value {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, obj_slot, obj)
    av := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    rv := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), av, t.Load(&*env.vs, val_slot))
    if word.IsSentinel(rv) {
        return rv
    }
    ad := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    rd := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), ad, word.BoxBool(done))
    if word.IsSentinel(rd) {
        return rd
    }
    return t.Load(&*env.vs, obj_slot)
}

// ECMA-262 22.1.3.36 String.prototype [ %Symbol.iterator% ] (sec-string.prototype-%symbol.iterator%)
/// `String.prototype[Symbol.iterator]()`: returns a String Iterator yielding code points of `ToString(this)`.
export StringProtoSymbolIterator(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let O be ? RequireObjectCoercible(this value).
    // 2. Let string be ? ToString(O).
    s := ThisStr(env, fp)
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, 0, s)
    // 3. Create String Iterator inheriting from %StringIteratorPrototype%.
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceGenerator, realm.EncodeIntrinsicProto(realm.IntrinsicId.StringIteratorProto), 0, 3, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindNone, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw64(o.idx, o.size, OffStrIterTag, MagicStringIter) || !h.StoreRaw32(o.idx, o.size, OffStrIterRefLo, 0) || !h.StoreRaw32(o.idx, o.size, OffStrIterNextIdx, 0) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(o.idx, o.size, OffStrIterString, t.Load(&*env.vs, 0)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Validates that `v` is a String Iterator cell (`InstanceGenerator` with `MagicStringIter`).
IsStringIterator(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != cell.InstanceGenerator {
        return false
    }
    tag := env.s.bt.CellLoadValue(env.s.c, idx, StrIterCellBytes, OffStrIterTag)
    return (tag & StrIterMagicMask) == MagicStringIter
}

// ECMA-262 22.1.5.1.1 %StringIteratorPrototype%.next (sec-%stringiteratorprototype%.next)
/// `%StringIteratorPrototype%.next()`: yields the next UTF-16 code point (1 or 2 code units) or `{ value: undefined, done: true }`.
export StringIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    if !IsStringIterator(&*env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method String Iterator.prototype.next called on incompatible receiver")
    }
    t := runtime.Reserve(env, fp, 0, SITCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SITIter, runtime.ThisArg(&*env, fp))
    iter_idx := word.RefIndex(t.Load(&*env.vs, SITIter))
    s := env.s.bt.CellLoadValue(env.s.c, iter_idx, StrIterCellBytes, OffStrIterString)
    if !word.IsString(s) {
        t.Store(mut *env.vs, SITVal, word.Undefined)
        return CreateStringIterResult(env, &t, SITVal, SITObj, true)
    }
    t.Store(mut *env.vs, SITStr, s)
    var pos: u64 = 0
    pos = u64(env.s.bt.CellLoadRef32(env.s.c, iter_idx, StrIterCellBytes, OffStrIterNextIdx))
    var len: u64 = 0
    len = Units(&*env, t.Load(&*env.vs, SITStr))
    if pos >= len {
        // Mark exhausted so subsequent calls stay done.
        var h := runtime.HeapOf(mut *env.s)
        _ = h.StoreValue(word.RefIndex(t.Load(&*env.vs, SITIter)), StrIterCellBytes, OffStrIterString, word.Undefined)
        t.Store(mut *env.vs, SITVal, word.Undefined)
        return CreateStringIterResult(env, &t, SITVal, SITObj, true)
    }
    // ECMA-262 11.1.4 CodePointAt(s, pos): pair if lead surrogate (0xD800..0xDBFF) followed by trail (0xDC00..0xDFFF).
    var step: u64 = 1
    first := UnitOf(env, t.Load(&*env.vs, SITStr), pos) else {
        return runtime.InternalIn(env)
    }
    if first >= 0xD800 && first <= 0xDBFF && pos + 1 < len {
        second := UnitOf(env, t.Load(&*env.vs, SITStr), pos + 1) else {
            return runtime.InternalIn(env)
        }
        if second >= 0xDC00 && second <= 0xDFFF {
            step = 2
        }
    }
    next_pos := pos + step
    piece := Sub(env, t.Load(&*env.vs, SITStr), pos, next_pos)
    if word.IsSentinel(piece) {
        return piece
    }
    t.Store(mut *env.vs, SITVal, piece)
    // Reload iterator index from rooted `t[SITIter]` after `UnitOf`/`Sub` so moving GC cannot stale the index.
    var h2 := runtime.HeapOf(mut *env.s)
    if next_pos >= len {
        _ = h2.StoreValue(word.RefIndex(t.Load(&*env.vs, SITIter)), StrIterCellBytes, OffStrIterString, word.Undefined)
    } else {
        _ = h2.StoreRaw32(word.RefIndex(t.Load(&*env.vs, SITIter)), StrIterCellBytes, OffStrIterNextIdx, Trunc[u32](next_pos))
    }
    return CreateStringIterResult(env, &t, SITVal, SITObj, false)
}
