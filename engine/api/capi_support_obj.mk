// Why: oct_capi needs moving-GC-safe Mk wrappers for JS objects, arrays, descriptors, TypedArrays, and shared atomics.
// What: CapiDesc*/CapiAttr* constants, CapiPropDesc, CapiTypedArrayInfo, Inside object/array/property/TypedArray/SharedArrayBuffer methods, and frame/error helpers.
// How: roots all JS values held across allocations or script execution via runtime.ReserveTop* frames.

import oct_exec.builtins.buffer
import oct_exec.builtins.object
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape

/// C ABI property descriptor field-presence bit: `value` present.
export const CapiDescValue: u8 = runtime.DescValue
/// C ABI property descriptor field-presence bit: `get` present.
export const CapiDescGet: u8 = runtime.DescGet
/// C ABI property descriptor field-presence bit: `set` present.
export const CapiDescSet: u8 = runtime.DescSet
/// C ABI property descriptor field-presence bit: `writable` present.
export const CapiDescWritable: u8 = runtime.DescWritable
/// C ABI property descriptor field-presence bit: `enumerable` present.
export const CapiDescEnumerable: u8 = runtime.DescEnumerable
/// C ABI property descriptor field-presence bit: `configurable` present.
export const CapiDescConfigurable: u8 = runtime.DescConfigurable
/// C ABI property attribute bit: writable.
export const CapiAttrWritable: u8 = shape.AttrWritable
/// C ABI property attribute bit: enumerable.
export const CapiAttrEnumerable: u8 = shape.AttrEnumerable
/// C ABI property attribute bit: configurable.
export const CapiAttrConfigurable: u8 = shape.AttrConfigurable

/// C ABI property descriptor payload exchanged with `oct_define_property` / `oct_get_own_property`.
export struct CapiPropDesc {
    export present: u8
    export attrs: u8
    export value: word.Value
    export get: word.Value
    export set: word.Value
}

/// C ABI TypedArray metadata returned by `oct_typedarray_info`.
export struct CapiTypedArrayInfo {
    export kind: u32
    export buffer: word.Value
    export byte_offset: u64
    export byte_length: u64
    export array_length: u64
    export length_tracking: bool
}

/// Sentinel length for length-tracking TypedArray / DataView views (`OCT_LENGTH_TRACKING`).
export const CapiLengthTracking: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// Allocates an ordinary JS object with optional prototype (`none` -> `%Object.prototype%`, `word.Null` -> null proto,
/// or custom object prototype, oct_object_new`).
export Inside.NewObjectValue(mut self, proto_opt: ?word.Value): EvalError!word.Value {
    proto := proto_opt else {
        return try CheckCapiSentinel(mut self.env, runtime.OrdinaryCreateFromConstructor(mut self.env, word.Undefined, realm.IntrinsicId.ObjectProto))
    }
    if word.IsNull(proto) {
        sid := self.env.ss.GetOrCreateRootShape(
            self.env.agent,
            shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, self.env.realm.Subspace(), 0),
        ) else { fail OutOfMemory }
        rec := self.env.ss.GetShape(sid)
        var h := runtime.HeapOf(mut *self.env.s)
        o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else { fail OutOfMemory }
        return word.EncodeObjectUnchecked(o.idx)
    }
    if !word.IsObject(proto) {
        fail OutOfMemory
    }
    t := runtime.ReserveTopWith(mut self.env, [proto][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    var h := runtime.HeapOf(mut *self.env.s)
    info := runtime.PrototypeKey(mut h, self.env.ss, word.RefIndex(t.Load(&*self.env.vs, 0))) else { fail OutOfMemory }
    owner: u32 = if info.private { self.env.realm.AgentId() } else { 0 }
    sid := self.env.ss.GetOrCreateRootShape(
        self.env.agent,
        shape.MakeRootShapeKey(cell.InstanceOrdinary, info.key, 4, 0, self.env.realm.Subspace(), owner),
    ) else { fail OutOfMemory }
    rec := self.env.ss.GetShape(sid)
    var h2 := runtime.HeapOf(mut *self.env.s)
    o := closure.NewObjectCell(mut h2, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else { fail OutOfMemory }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Allocates a JS Array of `length` elements with `%Array.prototype%` (oct_array_new).
export Inside.NewArrayValue(mut self, length: u32): EvalError!word.Value {
    sid := self.env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(
            cell.InstanceArray,
            realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto),
            0,
            1,
            self.env.realm.Subspace(),
            0,
        ),
    ) else { fail OutOfMemory }
    rec := self.env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *self.env.s)
    idx := exotic.ArrayCreate(mut h, sid, &rec, u64(length)) else { fail OutOfMemory }
    return word.EncodeObjectUnchecked(idx)
}

/// Reads the array length of `v` (fast path on `InstanceArray`, else `ToLength(Get(v, "length"))`,).
export Inside.ArrayLengthValue(mut self, v: word.Value): EvalError!?u64 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    sid := self.env.s.bt.CellLoadShapeId(self.env.s.c, idx, cage.ObjectHeaderBytes)
    if self.env.ss.GetShape(sid).instance_type == cell.InstanceArray {
        var h := runtime.HeapOf(mut *self.env.s)
        return some(u64(elements.ArrayLength(&h, idx)))
    }
    lv := try CheckCapiSentinel(mut self.env, runtime.GenericGetNamed(mut self.env, v, self.env.names.length))
    tl := try CheckCapiSentinel(mut self.env, runtime.ToLength(mut self.env, lv))
    if word.IsInt32(tl) {
        n := word.UnboxInt32(tl)
        return some(if n < 0 { u64(0) } else { Cast[u64](n) })
    }
    if word.IsDouble(tl) {
        d := word.UnboxDouble(tl)
        return some(if d <= 0.0 { u64(0) } else { Cast[u64](d) })
    }
    return some(0)
}

// Converts rooted JS value at `t[key_slot]` into a `prop.PropertyKey`, returning `none` on sentinel (pending set).
ToPropKeyRooted(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): EvalError!prop.PropertyKey {
    pk_w := try CheckCapiSentinel(env, runtime.ToPropertyKey(env, t.Load(&*env.vs, key_slot)))
    t.Store(mut *env.vs, key_slot, pk_w)
    pk_opt := prop.ToPropertyKey(mut *env.s, env.atoms, t.Load(&*env.vs, key_slot)) else { fail OutOfMemory }
    pk := pk_opt else { fail OutOfMemory }
    return pk
}

/// Reads property `key` from object `obj` (`oct_get`).
export Inside.ObjGetValue(mut self, obj: word.Value, key: word.Value): EvalError!word.Value {
    t := runtime.ReserveTopWith(mut self.env, [obj, key][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    return try CheckCapiSentinel(mut self.env, runtime.GenericGetKeyed(mut self.env, t.Load(&*self.env.vs, 0), t.Load(&*self.env.vs, 1)))
}

/// Sets property `key` on object `obj` to `val`, returning whether `[[Set]]` succeeded (`oct_set`).
export Inside.ObjSetValue(mut self, obj: word.Value, key: word.Value, val: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key, val][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    cur_obj := t.Load(&*self.env.vs, 0)
    r := try CheckCapiSentinel(mut self.env, runtime.SetProperty(mut self.env, word.RefIndex(cur_obj), pk, t.Load(&*self.env.vs, 2), cur_obj))
    return r == word.True
}

/// Reads indexed property `index` from object `obj` (`oct_get_index`).
export Inside.ObjGetIndexValue(mut self, obj: word.Value, index: u32): EvalError!word.Value {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    return try CheckCapiSentinel(mut self.env, runtime.GetProperty(mut self.env, word.RefIndex(obj), prop.PropertyKey.Index(i: index), obj))
}

/// Sets indexed property `index` on object `obj` to `val` (`oct_set_index`).
export Inside.ObjSetIndexValue(mut self, obj: word.Value, index: u32, val: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    r := try CheckCapiSentinel(mut self.env, runtime.SetProperty(mut self.env, word.RefIndex(obj), prop.PropertyKey.Index(i: index), val, obj))
    return r == word.True
}

/// Checks `HasProperty(obj, key)` (`oct_has`).
export Inside.ObjHasValue(mut self, obj: word.Value, key: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    r := try CheckCapiSentinel(mut self.env, runtime.ObjectHasProperty(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk))
    return r == word.True
}

/// Checks `HasOwnProperty(obj, key)` (`oct_has_own`).
export Inside.ObjHasOwnValue(mut self, obj: word.Value, key: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    st := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk)
    if st.outcome == runtime.ProxyOwnOutcome.Exc { fail runtime.ScriptThrow(phase: runtime.Phase.Runtime) }
    if st.outcome == runtime.ProxyOwnOutcome.Term {
        self.env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    return st.outcome == runtime.ProxyOwnOutcome.Found
}

/// Deletes property `key` on object `obj` (`oct_delete`).
export Inside.ObjDeleteValue(mut self, obj: word.Value, key: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    r := try CheckCapiSentinel(mut self.env, runtime.DeleteProperty(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk))
    return r == word.True
}

/// Defines own property `key` on `obj` with descriptor `d` (`oct_define_property`).
export Inside.ObjDefinePropValue(mut self, obj: word.Value, key: word.Value, d: CapiPropDesc): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key, d.value, d.get, d.set][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    desc := runtime.PropertyDescriptor(
        present: d.present,
        attrs: d.attrs,
        value: t.Load(&*self.env.vs, 2),
        get: t.Load(&*self.env.vs, 3),
        set: t.Load(&*self.env.vs, 4),
    )
    r := try CheckCapiSentinel(mut self.env, runtime.DefineOwnProperty(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk, &desc))
    return r == word.True
}

/// Reads own property descriptor for `key` on `obj` (`oct_get_own_property`).
export Inside.ObjGetOwnPropValue(mut self, obj: word.Value, key: word.Value): EvalError!?CapiPropDesc {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTopWith(mut self.env, [obj, key][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    pk := try ToPropKeyRooted(mut self.env, &t, 1)
    st := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk)
    if st.outcome == runtime.ProxyOwnOutcome.Exc { fail runtime.ScriptThrow(phase: runtime.Phase.Runtime) }
    if st.outcome == runtime.ProxyOwnOutcome.Term {
        self.env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    if st.outcome != runtime.ProxyOwnOutcome.Found {
        return none
    }
    return some(CapiPropDesc(
        present: st.desc.present,
        attrs: st.desc.attrs,
        value: st.desc.value,
        get: st.desc.get,
        set: st.desc.set,
    ))
}

/// Returns a JS Array of own property keys filtered by `flags` (1=strings, 2=symbols, 4=enumerable_only, `oct_own_keys`).
export Inside.ObjOwnKeysArray(mut self, obj: word.Value, flags: u32): EvalError!word.Value {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    want_str := (flags & 1) != 0 || (flags & 3) == 0
    want_sym := (flags & 2) != 0 || (flags & 3) == 0
    enum_only := (flags & 4) != 0
    t := runtime.ReserveTopWith(mut self.env, [obj, word.Undefined, word.Undefined][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    var sc := self.a.Sub() else { fail OutOfMemory }
    defer sc.Free()
    var idxs := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    _ = try CheckCapiSentinel(mut self.env, runtime.OwnPropertyKeysStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), mut idxs, mut names))

    // Root all collected name words on VM stack so allocations below are 100% CS38 safe.
    n_names := Cast[u64](names.Len())
    nt := runtime.ReserveTop(mut self.env, n_names) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, nt)
    for j in 0..names.Len() {
        nt.Store(mut *self.env.vs, Cast[u64](j), names.Items()[j])
    }

    arr := try self.NewArrayValue(0)
    t.Store(mut *self.env.vs, 1, arr)
    var out_i: u32 = 0

    if want_str {
        for idx_k in idxs.Items() {
            if enum_only {
                own := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), prop.PropertyKey.Index(i: idx_k))
                if own.outcome == runtime.ProxyOwnOutcome.Exc { fail runtime.ScriptThrow(phase: runtime.Phase.Runtime) }
                if own.outcome == runtime.ProxyOwnOutcome.Term {
                    self.env.s.agent_cx.pending = word.Undefined
                    fail runtime.ScriptTerminated
                }
                if own.outcome != runtime.ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
                    continue
                }
            }
            s_txt := sc.Fmt("{n}", (n: idx_k)) else { fail OutOfMemory }
            ks := try self.NewStringUtf8(s_txt.AsBytes())
            t.Store(mut *self.env.vs, 2, ks)
            cur_arr := t.Load(&*self.env.vs, 1)
            _ = runtime.SetProperty(mut self.env, word.RefIndex(cur_arr), prop.PropertyKey.Index(i: out_i), t.Load(&*self.env.vs, 2), cur_arr)
            out_i = out_i +% 1
        }
    }
    for j in 0..names.Len() {
        kw := nt.Load(&*self.env.vs, Cast[u64](j))
        is_sym := word.IsSymbol(kw)
        if is_sym && !want_sym {
            continue
        }
        if !is_sym && !want_str {
            continue
        }
        if enum_only {
            pk_opt := prop.ToPropertyKey(mut *self.env.s, self.env.atoms, kw) else { fail OutOfMemory }
            if pk := pk_opt {
                own := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), pk)
                if own.outcome == runtime.ProxyOwnOutcome.Exc { fail runtime.ScriptThrow(phase: runtime.Phase.Runtime) }
                if own.outcome == runtime.ProxyOwnOutcome.Term {
                    self.env.s.agent_cx.pending = word.Undefined
                    fail runtime.ScriptTerminated
                }
                if own.outcome != runtime.ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
                    continue
                }
            }
        }
        cur_arr := t.Load(&*self.env.vs, 1)
        _ = runtime.SetProperty(mut self.env, word.RefIndex(cur_arr), prop.PropertyKey.Index(i: out_i), nt.Load(&*self.env.vs, Cast[u64](j)), cur_arr)
        out_i = out_i +% 1
    }
    return t.Load(&*self.env.vs, 1)
}

/// Reads `[[GetPrototypeOf]]` of `obj` (`oct_get_prototype`).
export Inside.ObjGetProtoValue(mut self, obj: word.Value): EvalError!word.Value {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    return try CheckCapiSentinel(mut self.env, runtime.GetPrototypeOf(mut self.env, word.RefIndex(obj)))
}

/// Calls `[[SetPrototypeOf]](obj, proto)` (`oct_set_prototype`).
export Inside.ObjSetProtoValue(mut self, obj: word.Value, proto: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Target is not an object")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    if !word.IsObject(proto) && !word.IsNull(proto) {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Object prototype may only be an Object or null")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    r := try CheckCapiSentinel(mut self.env, runtime.SetPrototypeOf(mut self.env, word.RefIndex(obj), proto))
    return r == word.True
}

/// Calls `[[PreventExtensions]](obj)` (`oct_prevent_extensions`).
export Inside.ObjPreventExtensionsValue(mut self, obj: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        return true
    }
    r := try CheckCapiSentinel(mut self.env, runtime.PreventExtensions(mut self.env, word.RefIndex(obj)))
    return r == word.True
}

/// Calls `[[IsExtensible]](obj)` (`oct_is_extensible`).
export Inside.ObjIsExtensibleValue(mut self, obj: word.Value): EvalError!bool {
    if !word.IsObject(obj) {
        return false
    }
    r := try CheckCapiSentinel(mut self.env, runtime.IsExtensible(mut self.env, word.RefIndex(obj)))
    return r == word.True
}

/// Applies ECMA-262 `SetIntegrityLevel(obj, frozen, sealed)` directly via `object.SetIntegrityLevel`
/// (honoring Proxy traps, immune to user-JS mutation of `Object.freeze`, `Object.seal`, and CS38 moving-GC safe).
export Inside.ObjSetIntegrity(mut self, obj: word.Value, freeze: bool): EvalError!bool {
    if !word.IsObject(obj) {
        return true
    }
    t := runtime.ReserveTopWith(mut self.env, [obj][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    lvl := if freeze { object.Level.Frozen } else { object.Level.Sealed }
    r := try CheckCapiSentinel(mut self.env, object.SetIntegrityLevel(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)), lvl))
    return r == word.True
}

/// Evaluates `val instanceof ctor` (`oct_instance_of`).
export Inside.ObjInstanceOfValue(mut self, val: word.Value, ctor: word.Value): EvalError!bool {
    r := try CheckCapiSentinel(mut self.env, runtime.InstanceofOperator(mut self.env, val, ctor))
    return r == word.True
}

/// Creates a JS function object backed by dynamic C-ABI callback id `cb_id` dispatched through `dispatcher`.
export Inside.NewCapiFunction(
    mut self,
    name: str,
    arity: u32,
    constructor: bool,
    cb_id: i32,
    dispatcher: runtime.NativeFn,
): EvalError!word.Value {
    dyn_id := self.env.jobs.RegisterDynamicNative(dispatcher) else { fail OutOfMemory }
    atom := self.env.s.InternBytes(self.env.atoms, name.AsBytes()) else { fail OutOfMemory }
    var caps: [2]word.Value = [word.BoxInt32(Cast[i32](dyn_id)), word.BoxInt32(cb_id)]
    return NewCapturedHostFunction(mut self.env, NativeDynamicHost, atom, arity, constructor, caps[..]) else {
        fail OutOfMemory
    }
}

/// Reads the second capture slot (`cb_id`) from a C-ABI host function frame (`oct_function_new`).
export CapiFrameCallbackId(env: &runtime.Env, fp: u64): ?i32 {
    callee := runtime.CalleeArg(env, fp)
    if !word.IsObject(callee) {
        return none
    }
    idx := word.RefIndex(callee)
    fn_size := closure.FunctionCellSize(2, 2)
    cap1 := env.s.bt.CellLoadValue(env.s.c, idx, fn_size, closure.CaptureOffset(1))
    if !word.IsInt32(cap1) {
        return none
    }
    return some(word.UnboxInt32(cap1))
}

/// Reads the `this` receiver word of native frame `fp` (`oct_capi` trampoline helper).
export CapiFrameThis(env: &runtime.Env, fp: u64): word.Value { return runtime.ThisArg(env, fp) }
/// Reads the JS argument count of native frame `fp` (`oct_capi` trampoline helper).
export CapiFrameArgCount(env: &runtime.Env, fp: u64): u32 { return runtime.ArgCount(env, fp) }
/// Reads argument `i` of native frame `fp` (`oct_capi` trampoline helper).
export CapiFrameArg(env: &runtime.Env, fp: u64, i: u32): word.Value { return runtime.Arg(env, fp, i) }
/// Throws a JS `RangeError` with message `msg` in `env` (`oct_capi` trampoline helper).
export CapiThrowRangeError(env: mut runtime.Env, msg: str): word.Value { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg) }
/// Throws a JS `TypeError` with message `msg` in `env` (`oct_capi` trampoline helper).
export CapiThrowTypeError(env: mut runtime.Env, msg: str): word.Value { return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg) }
/// Throws a JS `EvalError` with message `msg` in `env` (`oct_capi` trampoline helper).
export CapiThrowEvalError(env: mut runtime.Env, msg: str): word.Value { return runtime.ThrowIn(env, runtime.ErrorKind.EvalError, msg) }
/// Returns the internal abrupt-exception sentinel word (`word.Exc`).
export CapiExcWord(): word.Value { return word.Exc }
/// Returns the internal termination sentinel word (`word.Term`).
export CapiTermWord(): word.Value { return word.Term }

/// Temporarily overrides `[[CanBlock]]` on `env` (used for K12 C-frame depth guard) and returns prior value.
export SwapCanBlock(env: mut runtime.Env, can_block: bool): bool {
    prev := env.jobs.CanBlock()
    env.jobs.SetCanBlock(can_block)
    return prev
}

/// Allocates a fixed or resizable JS `ArrayBuffer` (`max_len == 0` -> fixed-length).
export Inside.NewArrayBufferWithMax(mut self, len: u64, max_len: u64): EvalError!word.Value {
    resizable := max_len > 0
    if resizable && len > max_len {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.RangeError, "ArrayBuffer byteLength exceeds maxByteLength")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    _ = try CheckCapiSentinel(mut self.env, buffer.AllocateArrayBuffer(mut self.env, &t, 0, 1, 2, len, resizable, if resizable { max_len } else { len }))
    return t.Load(&*self.env.vs, 1)
}

/// Allocates a fixed or growable JS `SharedArrayBuffer` (`max_len == 0` -> fixed-length).
export Inside.NewSharedArrayBufferWithMax(mut self, len: u64, max_len: u64): EvalError!word.Value {
    growable := max_len > 0
    if growable && len > max_len {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.RangeError, "SharedArrayBuffer byteLength exceeds maxByteLength")
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
    _ = try CheckCapiSentinel(mut self.env, buffer.AllocateSharedArrayBuffer(mut self.env, &t, 0, 1, 2, len, growable, if growable { max_len } else { len }))
    return t.Load(&*self.env.vs, 1)
}

/// Tear-free load on a `SharedArrayBuffer` / view (width` in `{1, 2, 4, 8}, `seq_cst` order).
export Inside.SharedLoadValue(&self, sab: word.Value, offset: u64, width: u32, seq_cst: bool): ?u64 {
    sb := self.SharedBytesView(sab) else { return none }
    if width == 1 {
        v := if seq_cst { sb.LoadSeqCstU8(offset) } else { sb.LoadU8(offset) }
        return if x := v { some(u64(x)) } else { none }
    }
    if width == 2 {
        v := if seq_cst { sb.LoadSeqCstU16(offset) } else { sb.LoadU16(offset) }
        return if x := v { some(u64(x)) } else { none }
    }
    if width == 4 {
        v := if seq_cst { sb.LoadSeqCstU32(offset) } else { sb.LoadU32(offset) }
        return if x := v { some(u64(x)) } else { none }
    }
    if width == 8 {
        return if seq_cst { sb.LoadSeqCstU64(offset) } else { sb.LoadU64(offset) }
    }
    return none
}

/// Tear-free store on a `SharedArrayBuffer` / view (width` in `{1, 2, 4, 8}, `seq_cst` order).
export Inside.SharedStoreValue(&self, sab: word.Value, offset: u64, width: u32, seq_cst: bool, val: u64): bool {
    sb := self.SharedBytesView(sab) else { return false }
    if width == 1 {
        return if seq_cst { sb.StoreSeqCstU8(offset, Trunc[u8](val)) } else { sb.StoreU8(offset, Trunc[u8](val)) }
    }
    if width == 2 {
        return if seq_cst { sb.StoreSeqCstU16(offset, Trunc[u16](val)) } else { sb.StoreU16(offset, Trunc[u16](val)) }
    }
    if width == 4 {
        return if seq_cst { sb.StoreSeqCstU32(offset, Trunc[u32](val)) } else { sb.StoreU32(offset, Trunc[u32](val)) }
    }
    if width == 8 {
        return if seq_cst { sb.StoreSeqCstU64(offset, val) } else { sb.StoreU64(offset, val) }
    }
    return false
}

/// Sequentially-consistent compare-exchange on a `SharedArrayBuffer` / view (width` in `{1, 2, 4, 8}).
export Inside.SharedCasValue(&self, sab: word.Value, offset: u64, width: u32, expected: u64, desired: u64): ?u64 {
    sb := self.SharedBytesView(sab) else { return none }
    w64 := u64(width)
    if width != 1 && width != 2 && width != 4 && width != 8 {
        return none
    }
    if offset > sb.byte_len || sb.byte_len -% offset < w64 || ((sb.base_off +% offset) & (w64 -% 1)) != 0 {
        return none
    }
    off := sb.base_off +% offset
    if width == 1 { return some(u64(shared_mem.CompareExchange8(sb.c, off, Trunc[u8](expected), Trunc[u8](desired)))) }
    if width == 2 { return some(u64(shared_mem.CompareExchange16(sb.c, off, Trunc[u16](expected), Trunc[u16](desired)))) }
    if width == 4 { return some(u64(shared_mem.CompareExchange32(sb.c, off, Trunc[u32](expected), Trunc[u32](desired)))) }
    return some(shared_mem.CompareExchange64(sb.c, off, expected, desired))
}

TaKindFromCode(code: u32): ?typedarray.TypedArrayKind {
    return match code {
        0 { some(typedarray.TypedArrayKind.Int8) }
        1 { some(typedarray.TypedArrayKind.Uint8) }
        2 { some(typedarray.TypedArrayKind.Uint8Clamped) }
        3 { some(typedarray.TypedArrayKind.Int16) }
        4 { some(typedarray.TypedArrayKind.Uint16) }
        5 { some(typedarray.TypedArrayKind.Int32) }
        6 { some(typedarray.TypedArrayKind.Uint32) }
        7 { some(typedarray.TypedArrayKind.Float16) }
        8 { some(typedarray.TypedArrayKind.Float32) }
        9 { some(typedarray.TypedArrayKind.Float64) }
        10 { some(typedarray.TypedArrayKind.BigInt64) }
        11 { some(typedarray.TypedArrayKind.BigUint64) }
        _ { none }
    }
}

TaCodeFromKind(k: typedarray.TypedArrayKind): u32 {
    return match k {
        .Int8 { 0 }
        .Uint8 { 1 }
        .Uint8Clamped { 2 }
        .Int16 { 3 }
        .Uint16 { 4 }
        .Int32 { 5 }
        .Uint32 { 6 }
        .Float16 { 7 }
        .Float32 { 8 }
        .Float64 { 9 }
        .BigInt64 { 10 }
        .BigUint64 { 11 }
    }
}

/// Constructs a TypedArray view over `buf` at `byte_offset` with `length` (`CapiLengthTracking` for length-tracking).
export Inside.NewTypedArrayValue(mut self, kind_code: u32, buf: word.Value, byte_offset: u64, length: u64): EvalError!?word.Value {
    k := TaKindFromCode(kind_code) else { return none }
    spec := typedarray.SpecOf(k)
    ctor := self.env.realm.GetIntrinsic(spec.ctor_intrinsic)
    t := runtime.ReserveTopWith(mut self.env, [ctor, buf][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    if length == CapiLengthTracking {
        var args: [2]word.Value = [t.Load(&*self.env.vs, 1), SyncBoxU64(byte_offset)]
        return some(try self.ConstructValue(t.Load(&*self.env.vs, 0), args[..], t.Load(&*self.env.vs, 0)))
    }
    var args: [3]word.Value = [t.Load(&*self.env.vs, 1), SyncBoxU64(byte_offset), SyncBoxU64(length)]
    return some(try self.ConstructValue(t.Load(&*self.env.vs, 0), args[..], t.Load(&*self.env.vs, 0)))
}

/// Inspects a TypedArray view's metadata (`oct_typedarray_info`).
export Inside.InspectTypedArray(&self, v: word.Value): ?CapiTypedArrayInfo {
    k := typedarray.TypedArrayKindOf(&self.env, v) else { return none }
    idx := word.RefIndex(v)
    w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&self.env, idx, k)
    raw_len := typedarray.TypedArrayRawArrayLengthOf(&self.env, idx)
    lt := raw_len == typedarray.AutoLength
    oob := typedarray.IsTypedArrayOutOfBounds(&w)
    blen: u64 = if oob { 0 } else { typedarray.TypedArrayByteLength(&w) }
    alen: u64 = if oob { 0 } else { typedarray.TypedArrayLength(&w) }
    return some(CapiTypedArrayInfo(
        kind: TaCodeFromKind(k),
        buffer: typedarray.TypedArrayBufferOf(&self.env, idx),
        byte_offset: w.byte_offset,
        byte_length: blen,
        array_length: alen,
        length_tracking: lt,
    ))
}

/// Constructs a `DataView` over `buf` at `byte_offset` with `length` (`CapiLengthTracking` for length-tracking).
export Inside.NewDataViewValue(mut self, buf: word.Value, byte_offset: u64, length: u64): EvalError!word.Value {
    ctor := self.env.realm.GetIntrinsic(realm.IntrinsicId.DataView)
    t := runtime.ReserveTopWith(mut self.env, [ctor, buf][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    if length == CapiLengthTracking {
        var args: [2]word.Value = [t.Load(&*self.env.vs, 1), SyncBoxU64(byte_offset)]
        return try self.ConstructValue(t.Load(&*self.env.vs, 0), args[..], t.Load(&*self.env.vs, 0))
    }
    var args: [3]word.Value = [t.Load(&*self.env.vs, 1), SyncBoxU64(byte_offset), SyncBoxU64(length)]
    return try self.ConstructValue(t.Load(&*self.env.vs, 0), args[..], t.Load(&*self.env.vs, 0))
}
