// Why: Array and TypedArray iterators yield keys, values, or [key, value] entries, and TypedArray.from drains sync iterables.
//
// What: ArrayIteratorNext, creation of keys, values and entries iterators, and IteratorToListArray.
//
// How: Tracks iterator target and next index in a tagged InstanceGenerator cell and closes open sync iterators on abrupt completion.

import builtins.array
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// Iteration kind (`keys`) for `CreateArrayIterator`.
export const IterKindKeys: u8 = 0
/// Iteration kind (`values`) for `CreateArrayIterator`.
export const IterKindValues: u8 = 1
/// Iteration kind (`entries`) for `CreateArrayIterator`.
export const IterKindEntries: u8 = 2

/// Fixed cell size of `cell.InstanceGenerator` (`16 + 3 * 8 = 40`).
const IterCellBytes: u64 = cage.ObjectHeaderBytes +% 24

/// Byte offset of raw tag word (`MagicArrayIter | kind`, word 2).
const OffIterTag: u64 = cage.ObjectHeaderBytes

/// Byte offset of `[[IteratedObject]]` (`FieldKindValue`, word 3).
const OffIterObject: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of unused `FieldKindRef32Lo` (word 4 low).
const OffIterRefLo: u64 = cage.ObjectHeaderBytes +% 16

/// Byte offset of `[[ArrayIteratorNextIndex]]` (`u32`, word 4 high).
const OffIterNextIdx: u64 = cage.ObjectHeaderBytes +% 20

/// Magic prefix (`"LXAI"` in high 32 bits) distinguishing ArrayIterator from IteratorHelper/Wrap.
const MagicArrayIter: u64 = 0x4C58_4149_0000_0000
const MagicMask: u64 = 0xFFFF_FFFF_0000_0000

ArrayValuesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.38 Array.prototype.values (sec-array.prototype.values)
    // 1. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    // 2. Return CreateArrayIterator(O, value).
    return CreateArrayIterator(env, t, 0, IterKindValues)
}

/// %Array.prototype.values% and %Array.prototype%[@@iterator] (ECMA-262 23.1.3.38).
export ArrayValuesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayValuesBody)
}

ArrayKeysBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.18 Array.prototype.keys (sec-array.prototype.keys)
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    return CreateArrayIterator(env, t, 0, IterKindKeys)
}

/// %Array.prototype.keys% (ECMA-262 23.1.3.18).
export ArrayKeysNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayKeysBody)
}

ArrayEntriesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.6 Array.prototype.entries (sec-array.prototype.entries)
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    return CreateArrayIterator(env, t, 0, IterKindEntries)
}

/// %Array.prototype.entries% (ECMA-262 23.1.3.6).
export ArrayEntriesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayEntriesBody)
}

// ECMA-262 23.1.5.1 CreateArrayIterator (sec-createarrayiterator)
/// Allocates an `%ArrayIteratorPrototype%` iterator over `t[target_slot]` with `kind` (`keys`/`values`/`entries`).
export CreateArrayIterator(env: mut runtime.Env, t: &runtime.Temps, target_slot: u64, kind: u8): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceGenerator, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayIteratorProto), 0, 3, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindNone, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw64(o.idx, o.size, OffIterTag, MagicArrayIter | u64(kind)) || !h.StoreRaw32(o.idx, o.size, OffIterRefLo, 0) || !h.StoreRaw32(o.idx, o.size, OffIterNextIdx, 0) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(o.idx, o.size, OffIterObject, t.Load(&*env.vs, target_slot)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

ArrayIteratorKind(env: &runtime.Env, v: word.Value): ?u8 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != cell.InstanceGenerator {
        return none
    }
    tag := env.s.bt.CellLoadValue(env.s.c, idx, IterCellBytes, OffIterTag)
    if (tag & MagicMask) != MagicArrayIter {
        return none
    }
    return some(Trunc[u8](tag & 0xFF))
}

ArrayCursor(env: &runtime.Env, idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, idx, IterCellBytes, OffIterNextIdx)
}

/// Steps the original array iterator without creating a result object.
/// A hole may consult a getter, which must see an already advanced
/// cursor. Defer the entire step to the native method in that case.
export StepArray(env: mut runtime.Env, iter: word.Value): ?runtime.IteratorItem {
    kind := ArrayIteratorKind(&*env, iter) else { return none }
    if kind != IterKindKeys && kind != IterKindValues {
        return none
    }
    idx := word.RefIndex(iter)
    target := env.s.bt.CellLoadValue(env.s.c, idx, IterCellBytes, OffIterObject)
    if word.IsUndefined(target) {
        return some(runtime.IteratorItem(done: true, value: word.Undefined))
    }
    if !word.IsObject(target) {
        return none
    }
    at := ArrayCursor(&*env, idx)
    obj := word.RefIndex(target)
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    inst := env.ss.GetShape(sid).instance_type
    var present := false
    var item := word.Undefined
    if inst == cell.InstanceArray {
        var h := runtime.HeapOf(mut *env.s)
        present = at < elements.ArrayLength(&h, obj)
        if present && kind == IterKindValues {
            if !elements.IsLatticeKind(h.Kind(obj)) {
                return none
            }
            item = elements.GetElement(&h, obj, at) else { return none }
        }
    } else {
        ta := KindFromInstanceType(inst) else { return none }
        spec := SpecOf(ta)
        w := MakeTypedArrayWithBufferWitnessRecord(&*env, obj, ta)
        if IsTypedArrayOutOfBounds(&w) || spec.is_bigint {
            return none
        }
        present = u64(at) < TypedArrayLength(&w)
        if present && kind == IterKindValues {
            sr := OpenStoreRef(&*env, w.buf_idx) else { return none }
            if sr.backing_kind != StoreKindHeap {
                return none
            }
            pos := w.byte_offset +% (u64(at) << spec.elem_shift)
            item = value.FromNumber(ReadNumberElementFromStore(&*env, &sr, pos, ta))
        }
    }
    if !present {
        var h := runtime.HeapOf(mut *env.s)
        _ = h.StoreValue(idx, IterCellBytes, OffIterObject, word.Undefined)
        return some(runtime.IteratorItem(done: true, value: word.Undefined))
    }
    _ = env.s.bt.CellStoreRef32(env.s.c, idx, IterCellBytes, OffIterNextIdx, at +% 1)
    return some(runtime.IteratorItem(done: false, value: if kind == IterKindKeys { LenWord(u64(at)) } else { item }))
}

const AINIter: u64 = 0
const AINTarget: u64 = 1
const AINVal: u64 = 2
const AINObj: u64 = 3
const AINPair: u64 = 4
const AINCells: u64 = 5

ReadIterIndex(env: &runtime.Env, t: &runtime.Temps, iter_slot: u64): u64 {
    idx := word.RefIndex(t.Load(&*env.vs, iter_slot))
    return u64(ArrayCursor(env, idx))
}

IsSlotTypedArray(env: &runtime.Env, t: &runtime.Temps, slot: u64): bool {
    return IsTypedArrayObj(env, t.Load(&*env.vs, slot))
}

ArrayIteratorNextIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: u8): word.Value {
    t.Store(mut *env.vs, AINIter, runtime.ThisArg(&*env, fp))
    iter_idx0 := word.RefIndex(t.Load(&*env.vs, AINIter))
    // 1.a. Let array be O.[[IteratedObject]]. If array is undefined, return CreateIterResultObject(undefined, true).
    target := env.s.bt.CellLoadValue(env.s.c, iter_idx0, IterCellBytes, OffIterObject)
    if word.IsUndefined(target) {
        t.Store(mut *env.vs, AINVal, word.Undefined)
        return runtime.CreateIterResultIn(env, t, AINVal, AINObj, true)
    }
    t.Store(mut *env.vs, AINTarget, target)
    index := ReadIterIndex(&*env, t, AINIter)
    // 1.b. Determine current length (TypedArray re-validates witness; Array/ArrayLike uses LengthOfArrayLike).
    var len: u64 = 0
    is_ta := IsSlotTypedArray(&*env, t, AINTarget)
    if is_ta {
        w := RevalidateTypedArray(env, t, AINTarget, "TypedArray iterator on invalid TypedArray") else {
            return word.Exc
        }
        len = TypedArrayLength(&w)
    } else {
        len = array.LengthOf(env, t.Load(&*env.vs, AINTarget)) else {
            return word.Exc
        }
    }
    // 1.c. If index >= len, exhaust iterator and return { value: undefined, done: true }.
    if index >= len {
        var h := runtime.HeapOf(mut *env.s)
        _ = h.StoreValue(word.RefIndex(t.Load(&*env.vs, AINIter)), IterCellBytes, OffIterObject, word.Undefined)
        t.Store(mut *env.vs, AINVal, word.Undefined)
        return runtime.CreateIterResultIn(env, t, AINVal, AINObj, true)
    }
    // 1.d. Increment [[ArrayIteratorNextIndex]].
    _ = env.s.bt.CellStoreRef32(env.s.c, word.RefIndex(t.Load(&*env.vs, AINIter)), IterCellBytes, OffIterNextIdx, Trunc[u32](index +% 1))
    // 1.e-h. Produce key, value, or [key, value].
    if kind == IterKindKeys {
        t.Store(mut *env.vs, AINVal, LenWord(index))
        return runtime.CreateIterResultIn(env, t, AINVal, AINObj, false)
    }
    var elem := word.Undefined
    if is_ta {
        elem = ReadRootedElement(env, t, AINTarget, index)
    } else {
        elem = array.GetIndex(env, t.Load(&*env.vs, AINTarget), index)
    }
    if word.IsSentinel(elem) {
        return elem
    }
    if kind == IterKindValues {
        t.Store(mut *env.vs, AINVal, elem)
        return runtime.CreateIterResultIn(env, t, AINVal, AINObj, false)
    }
    // IterKindEntries: [index, elem].
    t.Store(mut *env.vs, AINVal, elem)
    if !runtime.NewListIn(env, t, AINPair) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, t, AINPair, 0, LenWord(index)) || !runtime.SetItemIn(env, t, AINPair, 1, t.Load(&*env.vs, AINVal)) {
        return word.Exc
    }
    return runtime.CreateIterResultIn(env, t, AINPair, AINObj, false)
}

// ECMA-262 23.1.5.2.1 %ArrayIteratorPrototype%.next (sec-%arrayiteratorprototype%.next)
/// The native of `%ArrayIteratorPrototype%.next()`.
export ArrayIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, AINCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    kind := ArrayIteratorKind(&*env, runtime.ThisArg(&*env, fp)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Array Iterator.prototype.next called on incompatible receiver")
    }
    return ArrayIteratorNextIn(env, fp, &t, kind)
}

IterMethodBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: u8): word.Value {
    // 1-2. Let O be the this value. Perform ? ValidateTypedArray(O, seq-cst).
    _ = ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "TypedArray iterator method called on incompatible receiver") else {
        return word.Exc
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Return CreateArrayIterator(O, kind).
    return CreateArrayIterator(env, t, 0, kind)
}

KeysBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return IterMethodBody(env, fp, t, IterKindKeys) }
ValuesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return IterMethodBody(env, fp, t, IterKindValues) }
EntriesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return IterMethodBody(env, fp, t, IterKindEntries) }

// ECMA-262 23.2.3.19 %TypedArray%.prototype.keys (sec-%typedarray%.prototype.keys)
/// The native of `%TypedArray%.prototype.keys()`.
export TypedArrayProtoKeys(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, KeysBody)
}

// ECMA-262 23.2.3.35 %TypedArray%.prototype.values (sec-%typedarray%.prototype.values)
// ECMA-262 23.2.3.37 %TypedArray%.prototype [ %Symbol.iterator% ] (sec-%typedarray%.prototype-%symbol.iterator%)
/// The native of `%TypedArray%.prototype.values()` and `%TypedArray%.prototype[Symbol.iterator]`.
export TypedArrayProtoValues(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ValuesBody)
}

// ECMA-262 23.2.3.7 %TypedArray%.prototype.entries (sec-%typedarray%.prototype.entries)
/// The native of `%TypedArray%.prototype.entries()`.
export TypedArrayProtoEntries(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, EntriesBody)
}

// ---- Sync iterator protocol for %TypedArray%.from / new TypedArray(iterable) ----

/// Drains sync iterator `(t[iter_slot], t[next_slot])` into a new JS Array stored in `t[list_slot]` with termination polling.
/// Returns `word.True` on success or sentinel on throw/term.
export IteratorToListArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iter_slot: u64,
    next_slot: u64,
    list_slot: u64,
    val_slot: u64,
    scratch_slot: u64,
): word.Value {
    if !runtime.NewListIn(env, t, list_slot) {
        return word.Exc
    }
    var count: u64 = 0
    for {
        p := Poll(env, count)
        if word.IsSentinel(p) {
            return p
        }
        step := runtime.IteratorStepValue(env, t, iter_slot, next_slot, val_slot, scratch_slot)
        match step {
            runtime.IterStep.Done {
                return word.True
            }
            runtime.IterStep.Term {
                return word.Term
            }
            runtime.IterStep.Throw {
                return word.Exc
            }
            runtime.IterStep.Value {
                if count >= 0xFFFF_FFFF {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "iterable too long for TypedArray")
                    return runtime.IfAbruptCloseIterator(env, t, iter_slot, val_slot, scratch_slot, word.Exc)
                }
                if !runtime.SetItemIn(env, t, list_slot, Trunc[u32](count), t.Load(&*env.vs, val_slot)) {
                    return runtime.IfAbruptCloseIterator(env, t, iter_slot, val_slot, scratch_slot, word.Exc)
                }
                count = count +% 1
            }
        }
    }
}

// The array iterator family shares its instance type with generators.
// The discriminator and iteration kind must both match before the native
// cursor path reads any other field in the iterator cell.

/// Field offsets and the array iterator discriminator for native loops.
export CursorLayout(): (tag: i32, magic: i32, target: i32, index: i32) {
    return (
        tag: Trunc[i32](OffIterTag),
        magic: Trunc[i32](MagicArrayIter >> 32),
        target: Trunc[i32](OffIterObject),
        index: Trunc[i32](OffIterNextIdx),
    )
}
