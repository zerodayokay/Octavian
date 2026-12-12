import oct_heap.cage
// Why: Centralizes shared array helpers for creation, length coercion, species creation, element fast paths, generic property ops, and interrupt polling.
// What: `MaxSafeLength`, `MaxIndex`, `PollMask`, `Poll`, `Atom`, `Num`, `Look`, `LookAt`, `Writable`, `ArrayLen`, `FastArray`, `ProtosElementFree`, `IsArrayStatus`, `IsArray`, `NewArray`, `StoreElement`, `LengthOf`, `ToLength`, `GetIndex`, `HasIndex`, `GetIfPresent`, `SetIndex`, `Refused`, `CreateIndex`, `DeleteIndex`, `SetLength`, `SpeciesCreate`.
// How: Uses direct lattice-store reads and `exotic.ArraySetIndex` writes when shape flags and element-free prototypes guarantee no interceptors, falling back to full internal methods and rooting operands in `runtime.Temps` across script calls.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// 2^53 - 1, the largest length (ECMA-262 7.1.22 ToLength).
export const MaxSafeLength: u64 = 0x1F_FFFF_FFFF_FFFF

/// The largest array index: a larger key is a named property.
export const MaxIndex: u64 = 0xFFFF_FFFE

/// Iterations between interrupt-word polls (at most 4,096), as a mask on the loop counter.
export const PollMask: u64 = 4095

/// Polls the interrupt word every 4,096th iteration: returns `word.Term` when `TERM` is raised, else `word.Undefined`.
// OCT: handles `TERM` termination here while leaving other interrupt bits pending for the VM poll handler.
export Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// The atom of `name`, or none with an internal error pending (out of memory).
export Atom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(atom)
}

/// The largest `n` that `Num` boxes as an Int32 word directly (2^31 - 1), the word `FromNumber` gives it.
const NumInt32Max: u64 = 0x7FFF_FFFF

/// A Number word for an integer `n` below 2^53.
export Num(n: u64): word.Value {
    if n <= NumInt32Max {
        return word.BoxInt32(Cast[i32](n))
    }
    return value.FromNumber(Cast[f64](n))
}

/// What one shape read tells the fast paths about object `obj`.
export struct Look {
    /// The instance type.
    export instance_type: u16
    /// The shape flags.
    export flags: u16
    /// The elements kind.
    export kind: u8
}

/// Object `obj`'s instance type, shape flags and elements kind.
export LookAt(env: mut runtime.Env, obj: u32): Look {
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(obj))
    return Look(instance_type: rec.instance_type, flags: rec.flags, kind: h.Kind(obj))
}

/// True when the fast write path applies to an object of look `l`: an array of a lattice kind, extensible, its
/// `length` writable (so neither sealed nor frozen).
export Writable(l: &Look): bool {
    return l.instance_type == cell.InstanceArray && elements.IsLatticeKind(l.kind) && (l.flags & shape.ShapeFlagExtensible) != 0 && shape.LengthWritable(l.flags)
}

/// Array `arr`'s `length`.
export ArrayLen(env: mut runtime.Env, arr: u32): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, arr)
}

/// The array of `v` when it is an array whose fast write path applies (Writable), else none.
export FastArray(env: mut runtime.Env, v: word.Value): ?u32 {
    if !word.IsObject(v) {
        return none
    }
    obj := word.RefIndex(v)
    l := LookAt(env, obj)
    return if Writable(&l) { some(obj) } else { none }
}

/// True when no object on `obj`'s prototype chain holds an element or is exotic for its elements, so a hole or an
/// index past the end reads `undefined` and a write there finds no setter: a walk of the (short) chain, one shape and
/// one store header per prototype, in place of the no-elements protector.
// OCT: VC6's no-elements protector is not broken by the define paths yet, so the chain is checked here; when L1-64's
// defines invalidate it, this becomes one protector read.
// each step reads the object's header once (shape id, kind byte and elements index, one HV4 check) and its
// shape once (flags and prototype word), where GetPrototypeOf, LookAt and ReadStore each read them again; a prototype
// with no store (elements index 0) holds no element without its store header being read. Reads only, no safepoint.
export ProtosElementFree(env: mut runtime.Env, obj: u32): bool {
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
    var rec := env.ss.GetShape(hdr.U32(cage.OffShapeId))
    for {
        if rec.instance_type == cell.InstanceProxy {
            // A Proxy receiver's [[GetPrototypeOf]] is a trap: the generic path runs it.
            return false
        }
        p := runtime.ResolveProtoParts(&*env.realm, &*env.jobs, &rec) else {
            // A prototype no realm resolves takes the generic path, which reports it.
            return false
        }
        if !word.IsObject(p) {
            return !word.IsSentinel(p)
        }
        cur := word.RefIndex(p)
        ph := env.s.bt.ReadCell(env.s.c, cur, cage.ObjectHeaderBytes) else {
            return false
        }
        rec = env.ss.GetShape(ph.U32(cage.OffShapeId))
        kind := ph.U8(cage.OffAux8) & cage.KindMask
        if rec.instance_type == cell.InstanceProxy || !elements.IsLatticeKind(kind) ||
            (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 {
            return false
        }
        if ph.U32(cage.OffElements) != 0 {
            var h := runtime.HeapOf(mut *env.s)
            if elements.ReadStore(&h, cur).len != 0 {
                return false
            }
        }
    }
}

// ECMA-262 7.2.2 IsArray (sec-isarray)
/// IsArray(v) with full recursive Proxy unwrapping (ECMA-262 7.2.2 steps 1-4): returns `word.True`, `word.False`,
/// or `word.Exc` (TypeError pending when `v` is or wraps a revoked Proxy).
export IsArrayStatus(env: mut runtime.Env, v: word.Value): word.Value {
    var cur := v
    for {
        // 1. If argument is not an Object, return false.
        if !word.IsObject(cur) {
            return word.False
        }
        idx := word.RefIndex(cur)
        var h := runtime.HeapOf(mut *env.s)
        rec := env.ss.GetShape(h.ShapeId(idx))
        // 2. If argument is an Array exotic object, return true.
        if rec.instance_type == cell.InstanceArray {
            return word.True
        }
        // 3. If argument is a Proxy exotic object, unwrap [[ProxyTarget]] or throw TypeError if revoked.
        if rec.instance_type == cell.InstanceProxy {
            sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            target := h.LoadValue(idx, sz, 16)
            if word.IsNull(target) || !word.IsObject(target) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot perform 'IsArray' on a proxy that has been revoked")
            }
            cur = target
            continue
        }
        // 4. Return false.
        return word.False
    }
}

// ECMA-262 7.2.2 IsArray (sec-isarray)
/// Boolean wrapper over `IsArrayStatus` for internal helpers and test fixtures.
export IsArray(env: mut runtime.Env, v: word.Value): bool {
    return IsArrayStatus(env, v) == word.True
}

// ECMA-262 10.4.2.2 ArrayCreate (sec-arraycreate)
/// A new array of length `len` whose prototype is the current realm's %Array.prototype%: its word, or a sentinel (a
/// RangeError past 2^32 - 1).
export NewArray(env: mut runtime.Env, len: u64): word.Value {
    // 1. If length > 2^32 - 1, throw a RangeError exception.
    if len > 0xFFFF_FFFF {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid array length")
    }
    // 2. If proto is not present, set proto to %Array.prototype%: the realm's interned array root shape.
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    // 3-8. exotic.ArrayCreate: the cell, its `length` word and no store.
    a := exotic.ArrayCreate(mut h, sid, &rec, len) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(a)
}

/// Stores `v` as element `k` of `arr`, an array the fast write path admits (Writable: every element a default data
/// property, extensible, `length` writable) or one this call made: CreateDataPropertyOrThrow's fast form, one
/// ArraySetIndex.
export StoreElement(env: mut runtime.Env, arr: u32, k: u32, v: word.Value): word.Value {
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := runtime.HeapOf(mut *env.s)
    _ = exotic.ArraySetIndex(mut h, arr, k, v_r.Get(), true) else {
        return runtime.InternalIn(env)
    }
    return word.True
}

// ECMA-262 7.3.18 LengthOfArrayLike (sec-lengthofarraylike)
/// LengthOfArrayLike(o) for an object `o`: an array's `length` word, else ToLength(? Get(o, "length")); none with
/// `cx.pending` set.
export LengthOf(env: mut runtime.Env, o: word.Value): ?u64 {
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    if LookAt(env, word.RefIndex(o_r.Get())).instance_type == cell.InstanceArray {
        return some(u64(ArrayLen(env, word.RefIndex(o_r.Get()))))
    }
    // 1. Return ℝ(? ToLength(? Get(obj, "length"))).
    lv := runtime.GenericGetNamed(env, o_r.Get(), env.names.length)
    if word.IsSentinel(lv) {
        return none
    }
    return ToLength(env, lv)
}

// ECMA-262 7.1.22 ToLength (sec-tolength)
/// ToLength(v) as an integer, or none with `cx.pending` set.
export ToLength(env: mut runtime.Env, v: word.Value): ?u64 {
    // 1-3. runtime.ToLength's steps: ? ToIntegerOrInfinity(argument), +0 when not positive, else min(len, 2^53 - 1).
    n := runtime.ToLength(env, v)
    if word.IsSentinel(n) {
        return none
    }
    return some(Cast[u64](value.NumberValue(n)))
}

/// The storage key of integer index `k` <= MaxIndex (PR1): no lookup, no allocation.
IndexKey(k: u64): prop.PropertyKey {
    return prop.PropertyKey.Index(i: Trunc[u32](k))
}

/// Get(o, k) for an object `o` and an integer index `k`: one slot read when the element is in a lattice store, else
/// [[Get]]; the value or a sentinel.
export GetIndex(env: mut runtime.Env, o: word.Value, k: u64): word.Value {
    if k > MaxIndex {
        return runtime.GenericGetKeyed(env, o, Num(k))
    }
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    var h := runtime.HeapOf(mut *env.s)
    obj := word.RefIndex(o_r.Get())
    if elements.IsLatticeKind(h.Kind(obj)) {
        if v := elements.GetElement(&h, obj, Trunc[u32](k)) {
            return v
        }
    }
    o_now := o_r.Get()
    return runtime.GetProperty(env, word.RefIndex(o_now), IndexKey(k), o_now)
}

// ECMA-262 7.3.11 HasProperty (sec-hasproperty)
/// HasProperty(o, k) for an object `o` and an integer index `k`: True, False or a sentinel; an element present in a
/// lattice store answers with no walk.
export HasIndex(env: mut runtime.Env, o: word.Value, k: u64): word.Value {
    if k > MaxIndex {
        return runtime.GenericHasKeyed(env, o, Num(k))
    }
    obj := word.RefIndex(o)
    var h := runtime.HeapOf(mut *env.s)
    if elements.IsLatticeKind(h.Kind(obj)) && elements.GetElement(&h, obj, Trunc[u32](k)).IsSome() {
        return word.True
    }
    return runtime.ObjectHasProperty(env, obj, IndexKey(k))
}

/// The value of element `k` of the object in temporary `at` of `t` when it is present (HasProperty then Get, the
/// pair every skipping loop of 23.1.3 runs), none when absent, or a sentinel in `some`. HasProperty may run script
/// (a Proxy's trap), so Get reads the object from its temporary again.
export GetIfPresent(env: mut runtime.Env, t: &runtime.Temps, at: u64, k: u64): ?word.Value {
    if k <= MaxIndex {
        var h := runtime.HeapOf(mut *env.s)
        obj := word.RefIndex(t.Load(&*env.vs, at))
        if elements.IsLatticeKind(h.Kind(obj)) {
            if v := elements.GetElement(&h, obj, Trunc[u32](k)) {
                return some(v)
            }
        }
    }
    has := HasIndex(env, t.Load(&*env.vs, at), k)
    if word.IsSentinel(has) {
        return some(has)
    }
    if has == word.False {
        return none
    }
    return some(GetIndex(env, t.Load(&*env.vs, at), k))
}

// ECMA-262 7.3.4 Set (sec-set-o-p-v-throw)
/// Set(o, k, v, true) for an object `o` and an integer index `k`: `word.True` or a sentinel (a refused set is a
/// TypeError). An array on the fast write path stores in place when the element exists or no prototype holds
/// elements (so no setter can intercept); anything else takes [[Set]].
export SetIndex(env: mut runtime.Env, o: word.Value, k: u64, v: word.Value): word.Value {
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    if k <= MaxIndex {
        o_idx := word.RefIndex(o_r.Get())
        l := LookAt(env, o_idx)
        if Writable(&l) {
            var h := runtime.HeapOf(mut *env.s)
            present := elements.GetElement(&h, word.RefIndex(o_r.Get()), Trunc[u32](k)).IsSome()
            if present || ProtosElementFree(env, word.RefIndex(o_r.Get())) {
                var h2 := runtime.HeapOf(mut *env.s)
                _ = exotic.ArraySetIndex(mut h2, word.RefIndex(o_r.Get()), Trunc[u32](k), v_r.Get(), true) else {
                    return runtime.InternalIn(env)
                }
                return word.True
            }
        }
    }
    if k > MaxIndex {
        r := runtime.GenericSetKeyed(env, o_r.Get(), Num(k), v_r.Get(), true)
        return if word.IsSentinel(r) { r } else { word.True }
    }
    o_now := o_r.Get()
    return Refused(env, runtime.SetProperty(env, word.RefIndex(o_now), IndexKey(k), v_r.Get(), o_now), "Cannot assign to read only property")
}

/// A [[Set]], [[Delete]] or [[DefineOwnProperty]] result as an ...OrThrow operation sees it: False becomes a TypeError
/// with `message`; True and sentinels pass.
export Refused(env: mut runtime.Env, r: word.Value, message: str): word.Value {
    if r == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, message)
    }
    return r
}

// ECMA-262 7.3.6 CreateDataPropertyOrThrow (sec-createdatapropertyorthrow)
/// CreateDataPropertyOrThrow(o, k, v) for an object `o` and an integer index `k`: `word.True` or a sentinel. A plain
/// array whose element is absent or a lattice element is ArraySetIndex; anything else [[DefineOwnProperty]].
export CreateIndex(env: mut runtime.Env, o: word.Value, k: u64, v: word.Value): word.Value {
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    if k <= MaxIndex {
        o_idx := word.RefIndex(o_r.Get())
        l := LookAt(env, o_idx)
        if Writable(&l) {
            return StoreElement(env, word.RefIndex(o_r.Get()), Trunc[u32](k), v_r.Get())
        }
    }
    // 1. Let success be ? CreateDataProperty(O, P, V). 2. If success is false, throw a TypeError exception.
    if k > MaxIndex {
        r := runtime.GenericDefineKeyed(env, o_r.Get(), Num(k), v_r.Get())
        return if word.IsSentinel(r) { r } else { word.True }
    }
    r := runtime.DefineOwnProperty(env, word.RefIndex(o_r.Get()), IndexKey(k), &runtime.DataDescriptor(v_r.Get(), shape.AttrDefaultData))
    return Refused(env, r, "Cannot define property")
}

// ECMA-262 7.3.9 DeletePropertyOrThrow (sec-deletepropertyorthrow)
/// DeletePropertyOrThrow(o, k) for an object `o` and an integer index `k`: `word.True` or a sentinel.
export DeleteIndex(env: mut runtime.Env, o: word.Value, k: u64): word.Value {
    // 1. Let success be ? O.[[Delete]](P). 2. If success is false, throw a TypeError exception.
    if k > MaxIndex {
        r := runtime.GenericDeleteKeyed(env, o, Num(k), true)
        return if word.IsSentinel(r) { r } else { word.True }
    }
    return Refused(env, runtime.DeleteProperty(env, word.RefIndex(o), IndexKey(k)), "Cannot delete property")
}

/// Set(o, "length", len, true): an array on the fast write path sets its length in place (ArraySetLength's storage
/// half, which deletes the elements past it); anything else takes [[Set]]. `word.True` or a sentinel.
export SetLength(env: mut runtime.Env, o: word.Value, len: u64): word.Value {
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    o_idx := word.RefIndex(o_r.Get())
    l := LookAt(env, o_idx)
    if Writable(&l) && len <= 0xFFFF_FFFF {
        var h := runtime.HeapOf(mut *env.s)
        _ = elements.SetArrayLength(mut h, word.RefIndex(o_r.Get()), Trunc[u32](len), l.flags) else {
            return runtime.InternalIn(env)
        }
        return word.True
    }
    r := runtime.GenericSetNamed(env, o_r.Get(), env.names.length, Num(len), true)
    return if word.IsSentinel(r) { r } else { word.True }
}

// ECMA-262 10.4.2.3 ArraySpeciesCreate (sec-arrayspeciescreate)
/// ArraySpeciesCreate(original, length): obeys `@@species` and cross-realm `%Array%` reset (steps 1-8), rooting
/// `original` and `C` across every JS/allocating call.
export SpeciesCreate(env: mut runtime.Env, original: word.Value, len: u64): word.Value {
    t := runtime.ReserveTopWith(env, &[original, word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return SpeciesCreateIn(env, &t, len)
}

SpeciesCreateIn(env: mut runtime.Env, t: &runtime.Temps, len: u64): word.Value {
    // 1. Let isArray be ? IsArray(originalArray). 2. If isArray is false, return ? ArrayCreate(length).
    is_arr := IsArrayStatus(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(is_arr) {
        return is_arr
    }
    if is_arr == word.False {
        return NewArray(env, len)
    }
    // 3. Let C be ? Get(originalArray, "constructor").
    c := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), env.names.constructor)
    if word.IsSentinel(c) {
        return c
    }
    t.Store(mut *env.vs, 1, c)
    // 4. If IsConstructor(C) is true: if C is another realm's %Array%, set C to undefined.
    if IsConstructor(env, t.Load(&*env.vs, 1)) {
        var h := runtime.HeapOf(mut *env.s)
        cur_c := t.Load(&*env.vs, 1)
        crec := env.ss.GetShape(h.ShapeId(word.RefIndex(cur_c)))
        if crec.realm_subspace != env.realm.Subspace() {
            rid := env.realm.SubspaceRealmId(crec.realm_subspace)
            if rid != realm.InvalidRealmId {
                if other_arr := env.realm.GetIntrinsicIn(rid, realm.IntrinsicId.Array) {
                    if cur_c == other_arr {
                        t.Store(mut *env.vs, 1, word.Undefined)
                    }
                }
            }
        }
    }
    // 5. If C is an Object: a. Set C to ? Get(C, %Symbol.species%). b. If C is null, set C to undefined.
    if word.IsObject(t.Load(&*env.vs, 1)) && env.names.species != 0 {
        s := runtime.GenericGetKeyed(env, t.Load(&*env.vs, 1), word.EncodeSymbolUnchecked(env.names.species))
        if word.IsSentinel(s) {
            return s
        }
        if word.IsNull(s) {
            t.Store(mut *env.vs, 1, word.Undefined)
        } else {
            t.Store(mut *env.vs, 1, s)
        }
    }
    // 6. If C is undefined, return ? ArrayCreate(length).
    resolved := t.Load(&*env.vs, 1)
    if word.IsUndefined(resolved) || resolved == env.realm.GetIntrinsic(realm.IntrinsicId.Array) {
        return NewArray(env, len)
    }
    // 7. If IsConstructor(C) is false, throw a TypeError exception.
    if !IsConstructor(env, t.Load(&*env.vs, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "object constructor is not a constructor")
    }
    // 8. Return ? Construct(C, « 𝔽(length) »).
    ctor := t.Load(&*env.vs, 1)
    args := [Num(len)]
    return runtime.Construct(env, ctor, &args, ctor)
}
