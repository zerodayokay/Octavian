// WebAssembly JavaScript API builtins (`oct_exec.builtins/wasm`, W1E, L-677):
// `WebAssembly.validate`, `WebAssembly.compile`, `WebAssembly.instantiate`, `WebAssembly.compileStreaming`,
// `WebAssembly.instantiateStreaming`, `WebAssembly.{Module,Instance,Memory,Table,Global}`, and
// `WebAssembly.{CompileError,LinkError,RuntimeError}`.
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting throughout.

import builtins
import builtins.buffer
import builtins.errors
import builtins.object
import builtins.promise
import builtins.typedarray
import front_wasm = oct_front.wasm
import oct_heap.barrier
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime
import std.math
import wasm

/// Layer witness for workspace dependency checks (`oct_exec.builtins/wasm`).
export Layer(): int {
    return 1 + builtins.Layer() + buffer.Layer() + errors.Layer() + object.Layer() + promise.Layer() + front_wasm.Layer() + runtime.Layer() + wasm.Layer()
}

// ---- WebAssembly Error Constructors & Throw Helpers ----

/// The native of `WebAssembly.CompileError([message[, options]])`.
export WebAssemblyCompileErrorConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return errors.ConstructNativeErrorIn(env, fp, realm.IntrinsicId.WebAssemblyCompileErrorProto)
}

/// The native of `WebAssembly.LinkError([message[, options]])`.
export WebAssemblyLinkErrorConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return errors.ConstructNativeErrorIn(env, fp, realm.IntrinsicId.WebAssemblyLinkErrorProto)
}

/// The native of `WebAssembly.RuntimeError([message[, options]])`.
export WebAssemblyRuntimeErrorConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return errors.ConstructNativeErrorIn(env, fp, realm.IntrinsicId.WebAssemblyRuntimeErrorProto)
}

/// Throws a `WebAssembly.CompileError` with `message`, returning `word.Exc`.
ThrowCompileError(env: mut runtime.Env, message: str): word.Value {
    return errors.ThrowNative(env, realm.IntrinsicId.WebAssemblyCompileErrorProto, message)
}

/// Throws a `WebAssembly.LinkError` with `message`, returning `word.Exc`.
ThrowLinkError(env: mut runtime.Env, message: str): word.Value {
    return errors.ThrowNative(env, realm.IntrinsicId.WebAssemblyLinkErrorProto, message)
}

/// Throws a `WebAssembly.RuntimeError` with `message`, returning `word.Exc`.
ThrowRuntimeError(env: mut runtime.Env, message: str): word.Value {
    return errors.ThrowNative(env, realm.IntrinsicId.WebAssemblyRuntimeErrorProto, message)
}

/// Throws the JS exception corresponding to `trap` (preserving any already-pending JS exception on `HostError`).
ThrowWasmTrap(env: mut runtime.Env, trap: wasm.WasmTrap): word.Value {
    return match trap {
        .HostError { word.Exc }
        .Terminated { word.Term }
        .CallStackExhausted { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, trap.Message()) }
        .OutOfMemory { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, trap.Message()) }
        _ { ThrowRuntimeError(env, trap.Message()) }
    }
}

// ---- Shared Helpers: WebIDL Conversions, Object Property Helpers, BufferSource Extraction ----

/// Converts JS value `v` per WebIDL `[EnforceRange] unsigned long` (`0..=0xFFFF_FFFF`), throwing `TypeError` otherwise.
ToEnforceRangeU32(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    n := object.ToNumber(env, v) else {
        return none
    }
    if !math.IsFinite(n) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    t := math.RoundToZero(n)
    if t < 0.0 || t > 4294967295.0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(Cast[u32](t))
}

/// Reads named property `name` from the rooted object at `t[obj_slot]`.
GetNamedProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), atom)
}

/// Defines enumerable/writable/configurable data property `name = t[val_slot]` on `t[obj_slot]`.
DefineDataProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str, val_slot: u64, attrs: u8): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), key, &runtime.DataDescriptor(t.Load(&*env.vs, val_slot), attrs))
    return !word.IsSentinel(r)
}

/// Defines array element `arr[idx] = t[val_slot]` on the rooted Array at `t[arr_slot]`.
DefineArrayElem(env: mut runtime.Env, t: &runtime.Temps, arr_slot: u64, idx: u32, val_slot: u64): bool {
    key := prop.PropertyKey.Index(i: idx)
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, arr_slot)), key, &runtime.DataDescriptor(t.Load(&*env.vs, val_slot), shape.AttrDefaultData))
    return !word.IsSentinel(r)
}

/// Copies a JS String word into an owned UTF-8 `HeapList[u8]` on `alloc`, or returns `none` on OOM/error.
CopyJsStringUtf8(env: mut runtime.Env, t: &runtime.Temps, str_slot: u64, alloc: &Alloc): ?HeapList[u8] from alloc {
    s_w := runtime.ToString(env, t.Load(&*env.vs, str_slot))
    if word.IsSentinel(s_w) {
        return none
    }
    t.Store(mut *env.vs, str_slot, s_w)
    sp0 := object.FlatSpanOf(env, word.RefIndex(t.Load(&*env.vs, str_slot))) else {
        return none
    }
    slen := sp0.len
    var out := HeapList[u8].New(alloc)
    out.Reserve(alloc, Cast[int](slen)) else {
        out.Free(alloc)
        _ = runtime.InternalIn(env)
        return none
    }
    var i: u64 = 0
    for i < slen {
        out.Push(alloc, 0) else {
            out.Free(alloc)
            _ = runtime.InternalIn(env)
            return none
        }
        i = i +% 1
    }
    if slen > 0 {
        sp := object.FlatSpanOf(env, word.RefIndex(t.Load(&*env.vs, str_slot))) else {
            out.Free(alloc)
            return none
        }
        env.s.Cells().ReadBytes(sp.idx, sp.size, sp.off, out.ItemsMut())
    }
    return some(out)
}

/// Allocates a plain `InstanceOrdinary` holder cell with a `LayoutAnyStore` of `len` slots initialized to `word.Undefined`.
AllocAnyHolder(env: mut runtime.Env, len: u32): ?word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return none
    }
    defer runtime.Release(env, t)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return none
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(o.idx))
    if len > 0 {
        var h2 := runtime.HeapOf(mut *env.s)
        sv := elements.NewLatticeStore(mut h2, elements.KindPackedAny, len, len, 0) else {
            _ = runtime.InternalIn(env)
            return none
        }
        var k: u32 = 0
        for k < len {
            _ = elements.WriteSlot(mut h2, &sv, k, word.Undefined, true)
            k = k +% 1
        }
        if !elements.InstallStore(mut h2, word.RefIndex(t.Load(&*env.vs, 0)), &sv) {
            _ = runtime.InternalIn(env)
            return none
        }
    }
    return some(t.Load(&*env.vs, 0))
}

/// Reads slot `i` from a `LayoutAnyStore`-backed holder/table/global/instance cell `obj_idx`.
LoadAnySlot(env: &runtime.Env, obj_idx: u32, i: u32): word.Value {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return word.Undefined
    }
    len := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
    if i >= len {
        return word.Undefined
    }
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    off := elements.StoreHeaderBytes +% (u64(i) << 3)
    return env.s.bt.CellLoadValue(env.s.c, store_idx, size, off)
}

/// Writes `val` into slot `i` of a `LayoutAnyStore`-backed cell `obj_idx` with Halo write barrier.
StoreAnySlot(env: mut runtime.Env, obj_idx: u32, i: u32, val: word.Value): bool {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return false
    }
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    if i >= cap {
        return false
    }
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    off := elements.StoreHeaderBytes +% (u64(i) << 3)
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, store_idx, size, off, val)
}

/// Returns the slot count (`OffStoreLength`) of a `LayoutAnyStore`-backed cell `obj_idx`.
AnySlotLen(env: &runtime.Env, obj_idx: u32): u32 {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return 0
    }
    return env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
}

/// Appends `val` to a `LayoutAnyStore`-backed holder cell rooted in `t[holder_slot]`, growing capacity as needed.
/// Returns the 0-based index of the appended slot, or `none` on OOM.
PushAnySlot(env: mut runtime.Env, t: &runtime.Temps, holder_slot: u64, val_slot: u64): ?u32 {
    holder_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
    store_idx := env.s.bt.CellLoadRef32(env.s.c, holder_idx, cage.ObjectHeaderBytes, cage.OffElements)
    var len: u32 = 0
    var cap: u32 = 0
    if store_idx != 0 {
        len = env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
        cap = env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    }
    if len >= cap {
        new_cap := if cap == 0 { u32(8) } else { cap *% 2 }
        var h := runtime.HeapOf(mut *env.s)
        sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, new_cap, len +% 1, 0) else {
            _ = runtime.InternalIn(env)
            return none
        }
        // Reload holder after allocation (moving GC safety, CS38).
        old_store := h.Blocks().CellLoadRef32(h.Cage(), word.RefIndex(t.Load(&*env.vs, holder_slot)), cage.ObjectHeaderBytes, cage.OffElements)
        if old_store != 0 && len > 0 {
            old_cap := h.Blocks().CellLoadRef32(h.Cage(), old_store, elements.StoreHeaderBytes, elements.OffStoreCapacity)
            old_size := elements.LatticeStoreBytes(elements.KindPackedAny, old_cap)
            var i: u32 = 0
            for i < len {
                old_v := h.Blocks().CellLoadValue(h.Cage(), old_store, old_size, elements.StoreHeaderBytes +% (u64(i) << 3))
                _ = elements.WriteSlot(mut h, &sv, i, old_v, true)
                i = i +% 1
            }
        }
        _ = elements.WriteSlot(mut h, &sv, len, t.Load(&*env.vs, val_slot), true)
        var k := len +% 1
        for k < new_cap {
            _ = elements.WriteSlot(mut h, &sv, k, word.Undefined, true)
            k = k +% 1
        }
        if !elements.InstallStore(mut h, word.RefIndex(t.Load(&*env.vs, holder_slot)), &sv) {
            _ = runtime.InternalIn(env)
            return none
        }
        return some(len)
    }
    if !StoreAnySlot(env, holder_idx, len, t.Load(&*env.vs, val_slot)) {
        _ = runtime.InternalIn(env)
        return none
    }
    st_now := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(t.Load(&*env.vs, holder_slot)), cage.ObjectHeaderBytes, cage.OffElements)
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    _ = env.s.bt.CellStoreRef32(env.s.c, st_now, size, elements.OffStoreLength, len +% 1)
    return some(len)
}

/// Copies `count` bytes from `buf_idx` (`ArrayBuffer` or `SharedArrayBuffer`) at `offset` into `alloc`-owned `HeapList[u8]`.
CopyBufferSlice(env: &runtime.Env, alloc: &Alloc, buf_idx: u32, offset: u64, count: u64): OutOfMemory!HeapList[u8] from alloc {
    var out := HeapList[u8].New(alloc)
    onerr out.Free(alloc)
    if count == 0 {
        return out
    }
    try out.Reserve(alloc, Cast[int](count))
    var i: u64 = 0
    for i < count {
        try out.Push(alloc, 0)
        i = i +% 1
    }
    if buffer.IsSharedArrayBufferCell(env, buf_idx) {
        sv := buffer.SharedBufferView(env, buf_idx)
        dst := out.ItemsMut()
        var k: u64 = 0
        for k < count && (offset +% k) < sv.byte_len {
            dst[Cast[int](k)] = shared_mem.Load8(env.s.c, sv.offset +% offset +% k)
            k = k +% 1
        }
        return out
    }
    _ = buffer.ReadArrayBufferSlice(env, buf_idx, offset, out.ItemsMut())
    return out
}

/// Extracts raw bytes from a WebAssembly `BufferSource` (`ArrayBuffer`, `SharedArrayBuffer`, `TypedArray`, or `DataView`).
/// Throws `TypeError` and returns `none` if `src` is not a BufferSource; returns empty bytes for detached/OOB buffers.
ExtractBufferSourceBytes(env: mut runtime.Env, alloc: &Alloc, src: word.Value): ?HeapList[u8] from alloc {
    if !word.IsObject(src) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly argument must be a BufferSource")
        return none
    }
    idx := word.RefIndex(src)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    inst := env.ss.GetShape(sid).instance_type

    var buf_idx: u32 = 0
    var byte_off: u64 = 0
    var byte_len: u64 = 0
    var detached_or_oob := false

    if inst == cell.InstanceArrayBuffer {
        buf_idx = idx
        detached_or_oob = buffer.IsDetachedBuffer(&*env, buf_idx)
        byte_len = if detached_or_oob { 0 } else { buffer.ArrayBufferByteLength(&*env, buf_idx) }
    } else if inst == cell.InstanceSharedArrayBuffer {
        buf_idx = idx
        byte_len = buffer.SharedBufferByteLength(&*env, buf_idx)
    } else if inst == cell.InstanceDataView {
        w := buffer.MakeDataViewWithBufferWitnessRecord(&*env, idx)
        if buffer.IsDataViewOutOfBounds(&w) {
            detached_or_oob = true
        } else {
            buf_idx = w.buf_idx
            byte_off = w.view_offset
            byte_len = buffer.DataViewWitnessByteLength(&w)
        }
    } else if k := typedarray.KindFromInstanceType(inst) {
        w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, idx, k)
        if typedarray.IsTypedArrayOutOfBounds(&w) {
            detached_or_oob = true
        } else {
            buf_idx = w.buf_idx
            byte_off = w.byte_offset
            byte_len = typedarray.TypedArrayByteLength(&w)
        }
    } else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly argument must be a BufferSource")
        return none
    }

    if detached_or_oob || byte_len == 0 {
        return some(HeapList[u8].New(alloc))
    }
    if byte_len > Cast[u64](front_wasm.MaxModuleBytes) {
        _ = ThrowCompileError(env, "WebAssembly module exceeds maximum size")
        return none
    }
    out := CopyBufferSlice(&*env, alloc, buf_idx, byte_off, byte_len) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(out)
}

// ---- Top-Level `WebAssembly.*` Namespace Functions ----

/// The native of `WebAssembly.validate(bytes)`.
export WebAssemblyValidate(env: mut runtime.Env, fp: u64): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var bytes := ExtractBufferSourceBytes(env, alloc, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    defer bytes.Free(alloc)
    return word.BoxBool(front_wasm.ValidateBytes(alloc, bytes.Items()))
}

// Settles a fresh Promise capability in `t[0..2]` with `val` (resolving on normal value, rejecting on `word.Exc`).
SettlePromiseResult(env: mut runtime.Env, t: &runtime.Temps, val: word.Value): word.Value {
    if val == word.Term {
        return word.Term
    }
    if val == word.Exc {
        err_v := runtime.TakePending(env)
        done := runtime.CapReject(env, t, 0, err_v)
        return if word.IsSentinel(done) { done } else { t.Load(&*env.vs, 0) }
    }
    done := runtime.CapResolve(env, t, 0, val)
    return if word.IsSentinel(done) { done } else { t.Load(&*env.vs, 0) }
}

WebAssemblyCompileBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0..2 Promise capability, 3 out module, 4 proto/newTarget, 5 source bytes.
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    made := runtime.NewPromiseCapability(env, t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    t.Store(mut *env.vs, 4, word.Undefined)
    t.Store(mut *env.vs, 5, runtime.Arg(&*env, fp, 0))
    mod_w := CompileModuleFromSource(env, t, 3, 4, 5)
    return SettlePromiseResult(env, t, mod_w)
}

/// The native of `WebAssembly.compile(bytes)`.
export WebAssemblyCompile(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 6, WebAssemblyCompileBody)
}

WebAssemblyInstantiateBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0..2 Promise capability, 3 module, 4 instance, 5 result object / src, 6 proto / newTarget, 7 importObject.
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    made := runtime.NewPromiseCapability(env, t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    t.Store(mut *env.vs, 6, word.Undefined)
    t.Store(mut *env.vs, 7, runtime.Arg(&*env, fp, 1))
    src := runtime.Arg(&*env, fp, 0)
    if IsWasmModuleObj(&*env, src) {
        t.Store(mut *env.vs, 3, src)
        inst_w := InstantiateModuleObj(env, t, 3, 7, 6, 0)
        return SettlePromiseResult(env, t, inst_w)
    }
    t.Store(mut *env.vs, 5, src)
    mod_w := CompileModuleFromSource(env, t, 3, 6, 5)
    if word.IsSentinel(mod_w) {
        return SettlePromiseResult(env, t, mod_w)
    }
    t.Store(mut *env.vs, 3, mod_w)
    t.Store(mut *env.vs, 6, word.Undefined)
    inst_w := InstantiateModuleObj(env, t, 3, 7, 6, 0)
    if word.IsSentinel(inst_w) {
        return SettlePromiseResult(env, t, inst_w)
    }
    t.Store(mut *env.vs, 4, inst_w)
    res_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(res_obj) {
        return SettlePromiseResult(env, t, res_obj)
    }
    t.Store(mut *env.vs, 5, res_obj)
    if !DefineDataProp(env, t, 5, "module", 3, shape.AttrDefaultData) || !DefineDataProp(env, t, 5, "instance", 4, shape.AttrDefaultData) {
        return SettlePromiseResult(env, t, word.Exc)
    }
    return SettlePromiseResult(env, t, t.Load(&*env.vs, 5))
}

/// The native of `WebAssembly.instantiate(source[, importObject])`.
export WebAssemblyInstantiate(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 8, WebAssemblyInstantiateBody)
}

// Extracts a BufferSource from a Response-like object (`source.arrayBuffer()`), or rejects cleanly with TypeError.
ExtractStreamingBytes(env: mut runtime.Env, t: &runtime.Temps, src_slot: u64, tmp_slot: u64): word.Value {
    src := t.Load(&*env.vs, src_slot)
    if word.IsObject(src) {
        if buffer.IsAnyBufferObj(&*env, src) || buffer.IsDataViewObj(&*env, src) || typedarray.IsTypedArrayObj(&*env, src) {
            return src
        }
        ab_fn := GetNamedProp(env, t, src_slot, "arrayBuffer")
        if word.IsSentinel(ab_fn) {
            return ab_fn
        }
        t.Store(mut *env.vs, tmp_slot, ab_fn)
        if runtime.IsCallable(env, t.Load(&*env.vs, tmp_slot)) {
            var no_args: [0]word.Value = []
            buf := runtime.Call(env, t.Load(&*env.vs, tmp_slot), t.Load(&*env.vs, src_slot), no_args[..])
            if word.IsSentinel(buf) {
                return buf
            }
            if word.IsObject(buf) && (buffer.IsAnyBufferObj(&*env, buf) || buffer.IsDataViewObj(&*env, buf) || typedarray.IsTypedArrayObj(&*env, buf)) {
                return buf
            }
        }
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming API requires a Response object with arrayBuffer()")
}

WebAssemblyCompileStreamingBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0..2 Promise capability, 3 src/buf, 4 out module, 5 proto/newTarget.
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    made := runtime.NewPromiseCapability(env, t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 0))
    buf_w := ExtractStreamingBytes(env, t, 3, 4)
    if word.IsSentinel(buf_w) {
        return SettlePromiseResult(env, t, buf_w)
    }
    t.Store(mut *env.vs, 3, buf_w)
    t.Store(mut *env.vs, 5, word.Undefined)
    mod_w := CompileModuleFromSource(env, t, 4, 5, 3)
    return SettlePromiseResult(env, t, mod_w)
}

/// The native of `WebAssembly.compileStreaming(source)`.
export WebAssemblyCompileStreaming(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 6, WebAssemblyCompileStreamingBody)
}

WebAssemblyInstantiateStreamingBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0..2 Promise capability, 3 src/buf, 4 module, 5 instance, 6 result/proto, 7 importObject.
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    made := runtime.NewPromiseCapability(env, t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 7, runtime.Arg(&*env, fp, 1))
    buf_w := ExtractStreamingBytes(env, t, 3, 4)
    if word.IsSentinel(buf_w) {
        return SettlePromiseResult(env, t, buf_w)
    }
    t.Store(mut *env.vs, 3, buf_w)
    t.Store(mut *env.vs, 6, word.Undefined)
    mod_w := CompileModuleFromSource(env, t, 4, 6, 3)
    if word.IsSentinel(mod_w) {
        return SettlePromiseResult(env, t, mod_w)
    }
    t.Store(mut *env.vs, 4, mod_w)
    t.Store(mut *env.vs, 6, word.Undefined)
    inst_w := InstantiateModuleObj(env, t, 4, 7, 6, 0)
    if word.IsSentinel(inst_w) {
        return SettlePromiseResult(env, t, inst_w)
    }
    t.Store(mut *env.vs, 5, inst_w)
    res_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(res_obj) {
        return SettlePromiseResult(env, t, res_obj)
    }
    t.Store(mut *env.vs, 6, res_obj)
    if !DefineDataProp(env, t, 6, "module", 4, shape.AttrDefaultData) || !DefineDataProp(env, t, 6, "instance", 5, shape.AttrDefaultData) {
        return SettlePromiseResult(env, t, word.Exc)
    }
    return SettlePromiseResult(env, t, t.Load(&*env.vs, 6))
}

/// The native of `WebAssembly.instantiateStreaming(source[, importObject])`.
export WebAssemblyInstantiateStreaming(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 8, WebAssemblyInstantiateStreamingBody)
}
