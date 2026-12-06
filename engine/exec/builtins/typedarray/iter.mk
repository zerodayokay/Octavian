// Why: Array and TypedArray iterators yield keys, values, or [key, value] entries, and TypedArray.from drains sync iterables.
//
// What: IterKindKeys, IterKindValues, IterKindEntries, CreateIteratorResultObject, CreateArrayIterator, ArrayIteratorNext, TypedArrayProtoKeys, TypedArrayProtoValues, TypedArrayProtoEntries, SyncIterStep, GetIteratorFromMethod, IteratorStepValue, CloseIteratorOnAbrupt, and IteratorToListArray.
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

// ECMA-262 7.4.17 CreateIteratorResultObject (sec-createiterresultobject)
/// Creates `{ value: t[val_slot], done }` using `t[obj_slot]` as a GC root.
export CreateIteratorResultObject(
    env: mut runtime.Env,
    t: &runtime.Temps,
    val_slot: u64,
    obj_slot: u64,
    done: bool,
): word.Value {
    // 1-2. OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, obj_slot, obj)
    // 3. Perform ! CreateDataPropertyOrThrow(obj, "value", value).
    av := Atom(env, "value") else {
        return word.Exc
    }
    rv := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), av, t.Load(&*env.vs, val_slot))
    if word.IsSentinel(rv) {
        return rv
    }
    // 4. Perform ! CreateDataPropertyOrThrow(obj, "done", done).
    ad := Atom(env, "done") else {
        return word.Exc
    }
    rd := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), ad, word.BoxBool(done))
    if word.IsSentinel(rd) {
        return rd
    }
    // 5. Return obj.
    return t.Load(&*env.vs, obj_slot)
}

// ECMA-262 23.1.5.1 CreateArrayIterator (sec-createarrayiterator)
/// Allocates an `%ArrayIteratorPrototype%` iterator over `t[target_slot]` with `kind` (`keys`/`values`/`entries`).
export CreateArrayIterator(env: mut runtime.Env, t: &runtime.Temps, target_slot: u64, kind: u8): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceGenerator, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayIteratorProto), 0, 3, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindNone, closure.NoSlots[..]) else {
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

/// Validates `v` is an ArrayIterator object, returning its `kind` (`IterKind*`) or `none` with TypeError pending.
RequireArrayIterator(env: mut runtime.Env, v: word.Value): ?u8 {
    if !word.IsObject(v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Array Iterator.prototype.next called on incompatible receiver")
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != cell.InstanceGenerator {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Array Iterator.prototype.next called on incompatible receiver")
        return none
    }
    tag := env.s.bt.CellLoadValue(env.s.c, idx, IterCellBytes, OffIterTag)
    if (tag & MagicMask) != MagicArrayIter {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Array Iterator.prototype.next called on incompatible receiver")
        return none
    }
    return some(Trunc[u8](tag & 0xFF))
}

const AINIter: u64 = 0
const AINTarget: u64 = 1
const AINVal: u64 = 2
const AINObj: u64 = 3
const AINPair: u64 = 4
const AINCells: u64 = 5

ReadIterIndex(env: &runtime.Env, t: &runtime.Temps, iter_slot: u64): u64 {
    idx := word.RefIndex(t.Load(&*env.vs, iter_slot))
    return u64(env.s.bt.CellLoadRef32(env.s.c, idx, IterCellBytes, OffIterNextIdx))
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
        return CreateIteratorResultObject(env, t, AINVal, AINObj, true)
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
        return CreateIteratorResultObject(env, t, AINVal, AINObj, true)
    }
    // 1.d. Increment [[ArrayIteratorNextIndex]].
    _ = env.s.bt.CellStoreRef32(env.s.c, word.RefIndex(t.Load(&*env.vs, AINIter)), IterCellBytes, OffIterNextIdx, Trunc[u32](index +% 1))
    // 1.e-h. Produce key, value, or [key, value].
    if kind == IterKindKeys {
        t.Store(mut *env.vs, AINVal, LenWord(index))
        return CreateIteratorResultObject(env, t, AINVal, AINObj, false)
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
        return CreateIteratorResultObject(env, t, AINVal, AINObj, false)
    }
    // IterKindEntries: [index, elem].
    t.Store(mut *env.vs, AINVal, elem)
    if !runtime.NewListIn(env, t, AINPair) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, t, AINPair, 0, LenWord(index)) || !runtime.SetItemIn(env, t, AINPair, 1, t.Load(&*env.vs, AINVal)) {
        return word.Exc
    }
    return CreateIteratorResultObject(env, t, AINPair, AINObj, false)
}

// ECMA-262 23.1.5.2.1 %ArrayIteratorPrototype%.next (sec-%arrayiteratorprototype%.next)
/// The native of `%ArrayIteratorPrototype%.next()`.
export ArrayIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, AINCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    kind := RequireArrayIterator(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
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

/// Step status for sync iteration.
export enum SyncIterStep {
    Value
    Done
    Throw
    Term
}

// ECMA-262 7.4.3 GetIteratorFromMethod (sec-getiteratorfrommethod)
/// Calls `t[method_slot]` on `t[obj_slot]`, validates object result, and stores `(iter, next)` into `t[iter_slot]`, `t[next_slot]`.
export GetIteratorFromMethod(
    env: mut runtime.Env,
    t: &runtime.Temps,
    obj_slot: u64,
    method_slot: u64,
    iter_slot: u64,
    next_slot: u64,
): bool {
    iter := runtime.Call0(env, t.Load(&*env.vs, method_slot), t.Load(&*env.vs, obj_slot))
    if word.IsSentinel(iter) {
        return false
    }
    if !word.IsObject(iter) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return false
    }
    t.Store(mut *env.vs, iter_slot, iter)
    atom := Atom(env, "next") else {
        return false
    }
    next_fn := runtime.GenericGetNamed(env, t.Load(&*env.vs, iter_slot), atom)
    if word.IsSentinel(next_fn) {
        return false
    }
    t.Store(mut *env.vs, next_slot, next_fn)
    return true
}

// ECMA-262 7.4.10 IteratorStepValue (sec-iteratorstepvalue)
/// Steps `t[iter_slot]` via `t[next_slot]`, storing yielded value in `t[val_slot]` (`t[scratch_slot]` roots result).
export IteratorStepValue(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iter_slot: u64,
    next_slot: u64,
    val_slot: u64,
    scratch_slot: u64,
): SyncIterStep {
    res := runtime.Call0(env, t.Load(&*env.vs, next_slot), t.Load(&*env.vs, iter_slot))
    if res == word.Term {
        return SyncIterStep.Term
    }
    if word.IsSentinel(res) {
        return SyncIterStep.Throw
    }
    if !word.IsObject(res) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return SyncIterStep.Throw
    }
    t.Store(mut *env.vs, scratch_slot, res)
    ad := Atom(env, "done") else {
        return SyncIterStep.Throw
    }
    done := runtime.GenericGetNamed(env, t.Load(&*env.vs, scratch_slot), ad)
    if done == word.Term {
        return SyncIterStep.Term
    }
    if word.IsSentinel(done) {
        return SyncIterStep.Throw
    }
    if runtime.ToBoolean(env, done) == word.True {
        return SyncIterStep.Done
    }
    av := Atom(env, "value") else {
        return SyncIterStep.Throw
    }
    val := runtime.GenericGetNamed(env, t.Load(&*env.vs, scratch_slot), av)
    if val == word.Term {
        return SyncIterStep.Term
    }
    if word.IsSentinel(val) {
        return SyncIterStep.Throw
    }
    t.Store(mut *env.vs, val_slot, val)
    return SyncIterStep.Value
}

// ECMA-262 7.4.11 IteratorClose (sec-iteratorclose)
/// Closes `t[iter_slot]` on abrupt `sentinel` (`word.Exc` or `word.Term`), preserving `word.Term` or original exception.
export CloseIteratorOnAbrupt(
    env: mut runtime.Env,
    t: &runtime.Temps,
    iter_slot: u64,
    err_slot: u64,
    ret_slot: u64,
    sentinel: word.Value,
): word.Value {
    if sentinel == word.Term {
        return word.Term
    }
    t.Store(mut *env.vs, err_slot, runtime.TakePending(env))
    ar := Atom(env, "return") else {
        env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
        return word.Exc
    }
    ret_fn := runtime.GenericGetNamed(env, t.Load(&*env.vs, iter_slot), ar)
    if ret_fn == word.Term {
        return word.Term
    }
    if !word.IsSentinel(ret_fn) && !word.IsUndefinedOrNull(ret_fn) {
        t.Store(mut *env.vs, ret_slot, ret_fn)
        if IsCallable(&*env, t.Load(&*env.vs, ret_slot)) {
            inner := runtime.Call0(env, t.Load(&*env.vs, ret_slot), t.Load(&*env.vs, iter_slot))
            if inner == word.Term {
                return word.Term
            }
        }
    }
    env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
    return word.Exc
}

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
        step := IteratorStepValue(env, t, iter_slot, next_slot, val_slot, scratch_slot)
        match step {
            SyncIterStep.Done {
                return word.True
            }
            SyncIterStep.Term {
                return word.Term
            }
            SyncIterStep.Throw {
                return word.Exc
            }
            SyncIterStep.Value {
                if count >= 0xFFFF_FFFF {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "iterable too long for TypedArray")
                    return CloseIteratorOnAbrupt(env, t, iter_slot, val_slot, scratch_slot, word.Exc)
                }
                if !runtime.SetItemIn(env, t, list_slot, Trunc[u32](count), t.Load(&*env.vs, val_slot)) {
                    return CloseIteratorOnAbrupt(env, t, iter_slot, val_slot, scratch_slot, word.Exc)
                }
                count = count +% 1
            }
        }
    }
}
