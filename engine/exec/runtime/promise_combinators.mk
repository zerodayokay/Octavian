// Why: Promise.all, Promise.allSettled, and Promise.any (plus keyed variants) coordinate
// concurrent settlement across element callbacks without per-call heap wrappers.
// What: KindCombinator, Combinator enum, and KeyedBit.
// How: shares one PromiseInternalNative record holding the result list, remaining count,
// and outer capability across four-capture element callback closures.

import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape

/// The kind of the combinator record (never called).
export const KindCombinator: i32 = 15

/// The combinators' forms: the result shape (array or keyed object) and, for allSettled, the settlement objects.
export enum Combinator {
    All
    AllSettled
    Any
}

const CombValues: u32 = 1
const CombRemaining: u32 = 2
const CombCapPromise: u32 = 3
const CombCaptures: u32 = 6

const ElemCalled: u32 = 1
const ElemIndex: u32 = 2
const ElemShared: u32 = 3
const ElemCaptures: u32 = 4

/// A keyed combinator's index is that of its value in the pairs list, its key one below: KeyedBit marks it in the
/// element's [[Index]] capture so the finish builds the keyed result.
export const KeyedBit: i32 = 0x4000_0000

// The combinator record's size: six captures, no properties.
CombBytes(): u64 {
    return closure.FunctionCellSize(CombCaptures, 0)
}

/// A combinator record over the capability in temporaries `cap` to `cap + 2` of `t`, its list a new empty Array (held
/// in temporary CombNext until the record takes it) and its count 1 (27.5.4.1.2 steps 1-2: "remainingElementsCount
/// be the Record { [[Value]]: 1 }"). The record, or EXC.
NewCombinator(env: mut Env, t: &Temps, cap: u64): word.Value {
    list := NewArrayIn(env)
    if word.IsSentinel(list) {
        return list
    }
    t.Store(mut *env.vs, CombNext, list)
    r := NewPromiseRecord(env, KindCombinator, CombCaptures) else err {
        return Fault(env, err)
    }
    ri := word.RefIndex(r)
    var h := HeapOf(mut *env.s)
    if !closure.InitCapture(mut h, ri, CombBytes(), CombValues, t.Load(&*env.vs, CombNext)) || !closure.InitCapture(mut h, ri, CombBytes(), CombRemaining, word.BoxInt32(1)) {
        return InternalIn(env)
    }
    for j in 0..3 {
        if !closure.InitCapture(mut h, ri, CombBytes(), CombCapPromise +% Trunc[u32](j), t.Load(&*env.vs, cap +% Cast[u64](j))) {
            return InternalIn(env)
        }
    }
    return word.EncodeObjectUnchecked(ri)
}

// Capture `j` of combinator record `r`.
CombSlot(env: mut Env, r: word.Value, j: u32): word.Value {
    ri := word.RefIndex(r)
    var h := HeapOf(mut *env.s)
    return closure.LoadCapture(&h, ri, CombCaptures, j)
}

/// Adds `delta` to the count of combinator record `r` and returns the new count (27.5.4.1.2 step 4.m, 4.b.i).
CombCount(env: mut Env, r: word.Value, delta: i32): i32 {
    ri := word.RefIndex(r)
    var h := HeapOf(mut *env.s)
    _ = h.StoreValue(ri, CombBytes(), closure.CaptureOffset(CombRemaining), word.BoxInt32(word.UnboxInt32(closure.LoadCapture(&h, ri, CombCaptures, CombRemaining)) +% delta))
    return word.UnboxInt32(closure.LoadCapture(&h, ri, CombCaptures, CombRemaining))
}

/// Writes `v` at index `i` of combinator record `r`'s list.
CombSet(env: mut Env, r: word.Value, i: u32, v: word.Value): bool {
    ri := word.RefIndex(r)
    return SetListItem(mut HeapOf(mut *env.s), ri, i, v)
}

// CombSet over the heap view `h`, for record `ri`.
SetListItem(h: mut elements.ObjectHeap, ri: u32, i: u32, v: word.Value): bool {
    list := word.RefIndex(closure.LoadCapture(&*h, ri, CombCaptures, CombValues))
    return exotic.ArraySetIndex(h, list, i, v, true) else {
        return false
    }
}
/// The element function(s) of the next element of the combinator in temporary `shared` of `t`, at [[Index]] `index`
/// (KeyedBit set for a keyed form), written to temporaries `out` (onFulfilled) and `out + 1` (onRejected), with
/// `out + 1` to `out + 3` the captures they are made from. `all` passes the capability's [[Reject]] as onRejected and
/// `any` its [[Resolve]] as onFulfilled (27.5.4.1.2 step 4.n, 27.5.4.3.1 step 4.n). Undefined, or EXC.
NewElementFunctions(env: mut Env, form: Combinator, t: &Temps, shared: u64, index: i32, out: u64): word.Value {
    // [[AlreadyCalled]] false, [[Index]] index, then the record.
    t.Store(mut *env.vs, out +% 1, word.Undefined)
    if form == Combinator.AllSettled {
        // 27.5.4.2.1 step 4.h-k: one alreadyCalled record both functions share, a cell `undefined` while false.
        c := closure.NewCell(mut HeapOf(mut *env.s), word.Undefined) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, out +% 1, closure.CellCapture(c))
    }
    t.Store(mut *env.vs, out +% 2, word.BoxInt32(index))
    t.Store(mut *env.vs, out +% 3, t.Load(&*env.vs, shared))
    first := match form {
        Combinator.All { KindAllResolve }
        Combinator.AllSettled { KindAllSettledFulfill }
        Combinator.Any { KindAnyReject }
    }
    f := NewPromiseFunction(env, first, 1, ElemCaptures, t, out +% 1)
    if word.IsSentinel(f) {
        return f
    }
    t.Store(mut *env.vs, out, f)
    // The second function: allSettled's reject element, else the capability's own (record captures 3-5: promise,
    // resolve, reject).
    if form == Combinator.AllSettled {
        g := NewPromiseFunction(env, KindAllSettledReject, 1, ElemCaptures, t, out +% 1)
        if word.IsSentinel(g) {
            return g
        }
        t.Store(mut *env.vs, out +% 1, g)
    } else if form == Combinator.All {
        t.Store(mut *env.vs, out +% 1, CombSlot(env, t.Load(&*env.vs, shared), CombCapPromise +% 2))
    } else {
        t.Store(mut *env.vs, out +% 1, t.Load(&*env.vs, out))
        t.Store(mut *env.vs, out, CombSlot(env, t.Load(&*env.vs, shared), CombCapPromise +% 1))
    }
    return word.Undefined
}

// Marks the element function at `fp` called: false when it already was (27.5.4.1.3 steps 2-3, 27.5.4.2.2 steps 2-3).
ClaimElement(env: mut Env, fp: u64, shared_flag: bool): bool {
    if shared_flag {
        var h := HeapOf(mut *env.s)
        c := closure.CaptureCell(SlotIn(&h, &*env.vs, fp, ElemCalled))
        if closure.LoadCell(&h, c) != word.Undefined {
            return false
        }
        return closure.StoreCell(mut h, c, word.True)
    }
    if PromiseSlot(env, fp, ElemCalled) != word.Undefined {
        return false
    }
    return SetCapture(env, CalleeArg(&*env, fp), ElemCaptures, 2, ElemCalled, word.True)
}

// ECMA-262 27.5.4.1.3 Promise.all Resolve Element Functions (sec-promise.all-resolve-element-functions)
AllResolveElement(env: mut Env, fp: u64): word.Value {
    // 1-3. If F.[[AlreadyCalled]] is true, return undefined; set it to true.
    if !ClaimElement(env, fp, false) {
        return word.Undefined
    }
    // 4-8. Set values[index] to x.
    return ElementDone(env, fp)
}

// ECMA-262 27.5.4.2.2 and 27.5.4.2.3 Promise.allSettled Resolve and Reject Element Functions
// (sec-promise.allsettled-resolve-element-functions, sec-promise.allsettled-reject-element-functions)
AllSettledElement(env: mut Env, fp: u64, rejected: bool): word.Value {
    // 1-3. alreadyCalled.[[Value]]: shared by the pair.
    if !ClaimElement(env, fp, true) {
        return word.Undefined
    }
    // 4-9. obj = OrdinaryObjectCreate(%Object.prototype%), "status" "fulfilled" or "rejected", then "value" or "reason".
    t := Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer Release(env, t)
    obj := SettlementObject(env, &t, rejected, Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    // 10-14. Set values[index] to obj, then the count: obj takes the argument's cell, the value ElementDone stores.
    env.vs.WriteFrameCell(fp, stack.CellArgsBase, obj)
    return ElementDone(env, fp)
}

// The settlement record object of allSettled (27.5.4.2.2 steps 9 to 12) for `v`, built in temporaries 0 (`v`) and 1
// (the object) of `t`: the object, or EXC.
SettlementObject(env: mut Env, t: &Temps, rejected: bool, v: word.Value): word.Value {
    t.Store(mut *env.vs, 0, v)
    status := PromiseAtom(env, "status") else {
        return InternalIn(env)
    }
    text := PromiseAtom(env, if rejected { "rejected" } else { "fulfilled" }) else {
        return InternalIn(env)
    }
    key := PromiseAtom(env, if rejected { "reason" } else { "value" }) else {
        return InternalIn(env)
    }
    // 9. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, obj)
    // 10. Perform ! CreateDataPropertyOrThrow(obj, "status", "fulfilled" or "rejected").
    if word.IsSentinel(GenericDefineNamed(env, t.Load(&*env.vs, 1), status, AtomWord(text))) {
        return word.Exc
    }
    // 11. Perform ! CreateDataPropertyOrThrow(obj, "value" or "reason", x).
    if word.IsSentinel(GenericDefineNamed(env, t.Load(&*env.vs, 1), key, t.Load(&*env.vs, 0))) {
        return word.Exc
    }
    return t.Load(&*env.vs, 1)
}

// ECMA-262 27.5.4.3.2 Promise.any Reject Element Functions (sec-promise.any-reject-element-functions)
AnyRejectElement(env: mut Env, fp: u64): word.Value {
    // 1-3. [[AlreadyCalled]].
    if !ClaimElement(env, fp, false) {
        return word.Undefined
    }
    // 4-8. Set errors[index] to x.
    return ElementDone(env, fp)
}

// Steps common to the element functions after their own: store argument 0 at [[Index]] in the list, take one from
// the count, and finish the combinator when it reaches 0.
ElementDone(env: mut Env, fp: u64): word.Value {
    if !StoreElementValue(mut HeapOf(mut *env.s), &*env.vs, fp) {
        return InternalIn(env)
    }
    // remainingElementsCount.[[Value]] - 1; if it is 0, the result.
    if CombCount(env, PromiseSlot(env, fp, ElemShared), -1) != 0 {
        return word.Undefined
    }
    // The finish: any's AggregateError when this is any's reject element; the keyed result when its index says so.
    return FinishCombinator(env, PromiseSlot(env, fp, ElemShared), word.UnboxInt32(PromiseSlot(env, fp, 0)) == KindAnyReject, (word.UnboxInt32(PromiseSlot(env, fp, ElemIndex)) & KeyedBit) != 0)
}

// Stores argument 0 of the element function at `fp` in its combinator's list at its [[Index]], over the heap view `h`
// and the VM stack `vs`.
StoreElementValue(h: mut elements.ObjectHeap, vs: &stack.VmStack, fp: u64): bool {
    index := word.UnboxInt32(SlotIn(&*h, vs, fp, ElemIndex))
    ri := word.RefIndex(SlotIn(&*h, vs, fp, ElemShared))
    // The argument, `undefined` when the call passed none (its frame's argument count, CT1 cell 3).
    arg := if vs.ReadFrameCell(fp, stack.CellArgc) > 0 { vs.ReadFrameCell(fp, stack.CellArgsBase) } else { word.Undefined }
    return SetListItem(h, ri, Cast[u32](index & ~KeyedBit), arg)
}
/// The combinator's end (27.5.4.1.2 step 4.b.ii, 27.5.4.1.3 step 10, 27.5.4.3.1 step 4.b.ii, 27.5.4.3.2 step 9; the
/// keyed forms' CreateKeyedPromiseCombinatorResultObject): resolves the capability with the list (`all`,
/// `allSettled`), or rejects it with an AggregateError holding it (`any`). Undefined, or EXC or TERM.
FinishCombinator(env: mut Env, r: word.Value, any: bool, keyed: bool): word.Value {
    // Temporaries: 0 the record, 1 the result, 2 a key of the keyed result.
    t := ReserveTopWith(env, [r, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    if keyed {
        made := KeyedResult(env, &t)
        if word.IsSentinel(made) {
            return made
        }
    } else {
        // CreateArrayFromList(values): the list itself, which nothing else reaches.
        t.Store(mut *env.vs, 1, CombSlot(env, t.Load(&*env.vs, 0), CombValues))
    }
    if any {
        // 27.5.4.3.2 step 9.a-b: the AggregateError with its `errors`.
        err := NewAggregateError(env, &t, 1)
        if word.IsSentinel(err) {
            return err
        }
        t.Store(mut *env.vs, 1, err)
    }
    // ? Call(promiseCapability.[[Resolve]] (or [[Reject]]), undefined, « result »).
    which := if any { CombCapPromise +% 2 } else { CombCapPromise +% 1 }
    return SettleCapability(env, CombSlot(env, t.Load(&*env.vs, 0), CombCapPromise), CombSlot(env, t.Load(&*env.vs, 0), which), any, t.Load(&*env.vs, 1))
}

// The keyed result (CreateKeyedPromiseCombinatorResultObject): a null-prototype object with each key of the pairs
// list of the record in temporary 0 of `t` bound to its value, in order, written to temporary 1.
KeyedResult(env: mut Env, t: &Temps): word.Value {
    // 1. Let obj be OrdinaryObjectCreate(null).
    obj := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, obj)
    if word.IsSentinel(SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 1)), word.Null)) {
        return word.Exc
    }
    // 2. For each Record { [[Key]], [[Value]] } entry of entries: a. ! CreateDataPropertyOrThrow(obj, key, value). The
    // list's length is read again each round, after the round's calls.
    var i: u32 = 0
    for i +% 1 < ListLength(env, CombSlot(env, t.Load(&*env.vs, 0), CombValues)) {
        key := GenericGetKeyed(env, CombSlot(env, t.Load(&*env.vs, 0), CombValues), word.BoxInt32(Cast[i32](i)))
        if word.IsSentinel(key) {
            return key
        }
        t.Store(mut *env.vs, 2, key)
        v := GenericGetKeyed(env, CombSlot(env, t.Load(&*env.vs, 0), CombValues), word.BoxInt32(Cast[i32](i +% 1)))
        if word.IsSentinel(v) {
            return v
        }
        if word.IsSentinel(GenericDefineKeyed(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), v)) {
            return word.Exc
        }
        i = i +% 2
    }
    // 3. Return obj.
    return word.Undefined
}

// The length of Array `list`.
ListLength(env: mut Env, list: word.Value): u32 {
    li := word.RefIndex(list)
    var h := HeapOf(mut *env.s)
    return elements.ArrayLength(&h, li)
}

/// A new AggregateError of the current realm (27.5.4.3.2 step 9.a: [[ErrorData]], %AggregateError.prototype%) whose
/// own `errors` is the list in temporary `at` of `t` (9.b: writable, configurable, not enumerable; CreateArrayFromList's
/// array is the list itself, which nothing else reaches): one allocation, its shape interned per realm subspace. The
/// object, or EXC.
NewAggregateError(env: mut Env, t: &Temps, at: u64): word.Value {
    atom := PromiseAtom(env, "errors") else {
        return InternalIn(env)
    }
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(realm.IntrinsicId.AggregateErrorProto), 1, 2, env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    sid := env.ss.AddDataProperty(root, atom, shape.AttrWritable | shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    slots := [t.Load(&*env.vs, at)]
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, slots[..]) else err {
        return Fault(env, err)
    }
    // The Error row's words (errors.mk): [[ErrorData]] raw 0, then its value word.
    if !h.StoreRaw64(o.idx, o.size, 16, 0) || !h.InitValue(o.idx, o.size, 24, word.Undefined) {
        return InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}
