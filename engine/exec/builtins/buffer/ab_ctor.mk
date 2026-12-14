import builtins.object
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import oct_platform.vm
import runtime

// ArrayBuffer constructor, allocation abstract operations, and ArrayBuffer statics
// (ECMA-262 25.1.3.1, 25.1.3.7, 25.1.4.1, 25.1.5; 13-builtins.md section 12).

/// Converts `v` via `ToIndex` into a `u64`, or returns `none` with an exception/termination pending.
export ToIndexU64(env: mut runtime.Env, v: word.Value): ?u64 {
    w := runtime.ToIndex(env, v)
    if word.IsSentinel(w) {
        return none
    }
    if word.IsInt32(w) {
        return some(Cast[u64](word.UnboxInt32(w)))
    }
    return some(Cast[u64](value.NumberValue(w)))
}

/// Allocates a new object cell of `instance_type` (`internal_words`) with prototype `t[proto_slot]` (or `default_proto`).
export AllocWithProto(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    instance_type: u16,
    internal_words: u8,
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
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

/// Bytes of zeros `ZeroStoreWords` copies per checked bulk write.
const ZeroFillChunkBytes: int = 4096
/// The zero source of `ZeroStoreWords` (read-only data).
const ZeroFillChunk: [ZeroFillChunkBytes]u8 = [0; ZeroFillChunkBytes]

/// Zero-initializes slots `0..len_words` of fresh `LayoutInt32Store` `sv` (unpublished, AL1) with one HV4-checked
/// `CellWriteBytes` copy per `ZeroFillChunkBytes` chunk instead of one checked store per word.
ZeroStoreWords(env: &runtime.Env, sv: &elements.StoreView, len_words: u32): bool {
    total := u64(len_words) << 2
    chunk := Cast[u64](ZeroFillChunkBytes)
    var off: u64 = 0
    for off < total {
        n := if total -% off < chunk { total -% off } else { chunk }
        at := elements.StoreHeaderBytes +% off
        if !env.s.bt.CellWriteBytes(env.s.c, sv.idx, sv.size, at, ZeroFillChunk[0..Cast[int](n)]) {
            return false
        }
        off = off +% n
    }
    return true
}

// ECMA-262 25.1.3.7 GetArrayBufferMaxByteLengthOption (sec-getarraybuffermaxbytelengthoption)
/// Extracts `{ maxByteLength }` from `options`, returning `(has: false, max: 0)` when absent.
export GetArrayBufferMaxByteLengthOption(env: mut runtime.Env, options: word.Value): ?(has: bool, max: u64) {
    // 1. If options is not an Object, return empty.
    if !word.IsObject(options) {
        return some((has: false, max: 0))
    }
    t := runtime.ReserveTopWith(env, &[options]) else {
        return none
    }
    defer runtime.Release(env, t)
    // 2. Let maxByteLength be ? Get(options, "maxByteLength").
    atom := object.Atom(env, "maxByteLength") else {
        return none
    }
    max_val := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), atom)
    if word.IsSentinel(max_val) {
        return none
    }
    // 3. If maxByteLength is undefined, return empty.
    if word.IsUndefined(max_val) {
        return some((has: false, max: 0))
    }
    // 4. Return ? ToIndex(maxByteLength).
    max_len := ToIndexU64(env, max_val) else {
        return none
    }
    return some((has: true, max: max_len))
}

// ECMA-262 25.1.3.1 AllocateArrayBuffer (sec-allocatearraybuffer)
/// Allocates an `ArrayBuffer` (fixed when `!has_max`, resizable when `has_max`) using constructor in `t[ctor_slot]`.
export AllocateArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctor_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    byte_len: u64,
    has_max: bool,
    max_byte_len: u64,
): word.Value {
    return AllocateArrayBufferCore(env, t, ctor_slot, out_slot, proto_slot, byte_len, has_max, max_byte_len, true)
}

/// Allocates an `ArrayBuffer` initialized with `data` using a single bulk copy, skipping redundant full zero-fill
/// and zeroing only a partial final 4-byte tail word when `data.Len()` is not 4-byte aligned.
export AllocateArrayBufferFromBytes(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctor_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    data: []u8,
): word.Value {
    n := Cast[u64](data.Len())
    ab := AllocateArrayBufferCore(env, t, ctor_slot, out_slot, proto_slot, n, false, n, false)
    if word.IsSentinel(ab) {
        return ab
    }
    if n > 0 {
        ab_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
        store_idx := BufferStoreIdx(&*env, ab_idx)
        store_size := BufferStoreSize(&*env, store_idx)
        if (n & 3) != 0 {
            len_words := BufferStoreWords(n)
            tail_off := u64(len_words - 1) << 2
            if !env.s.bt.CellWriteBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% tail_off, ZeroFillChunk[0..4]) {
                return runtime.InternalIn(env)
            }
        }
        if !env.s.bt.CellWriteBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes, data) {
            return runtime.InternalIn(env)
        }
    }
    return t.Load(&*env.vs, out_slot)
}

AllocateArrayBufferCore(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctor_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    byte_len: u64,
    has_max: bool,
    max_byte_len: u64,
    zero_fill: bool,
): word.Value {
    // 1-2. If maxByteLength is not empty and byteLength > maxByteLength, throw RangeError before creating object.
    if has_max && byte_len > max_byte_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer byteLength exceeds maxByteLength")
    }
    // 3. Let obj be ? OrdinaryCreateFromConstructor(constructor, "%ArrayBuffer.prototype%", slots).
    proto := runtime.IntrinsicConstructorPrototype(env, t.Load(&*env.vs, ctor_slot), realm.IntrinsicId.ArrayBuffer, realm.IntrinsicId.ArrayBufferProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, proto_slot, proto)
    if !AllocWithProto(env, t, out_slot, proto_slot, cell.InstanceArrayBuffer, 2, realm.IntrinsicId.ArrayBufferProto) {
        return runtime.FailSentinel(&*env)
    }
    // 4-8. Initialize [[ArrayBufferByteLength]], [[ArrayBufferMaxByteLength]], OffBufferExt = 0, and optionally zeroed [[ArrayBufferData]].
    // The implementation's storage limit is checked after the observable
    // prototype lookup, unlike the explicit maxByteLength constraint.
    effective_max := if has_max { max_byte_len } else { byte_len }
    if effective_max > MaxBufferBytes {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer allocation failed: byte length exceeds limit")
    }
    meta := PackBufferMeta(byte_len, effective_max, false, has_max)
    ab_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
    if !WriteBufferMeta(&*env, ab_idx, meta) || !WriteBufferExt(&*env, ab_idx, 0) {
        return runtime.InternalIn(env)
    }
    if effective_max > 0 {
        cap_words := BufferStoreWords(effective_max)
        len_words := BufferStoreWords(byte_len)
        sv := AllocBufferStore(env, cap_words, len_words) else {
            return runtime.FailSentinel(&*env)
        }
        if zero_fill && !ZeroStoreWords(&*env, &sv, len_words) {
            return runtime.InternalIn(env)
        }
        if !LinkBufferStore(env, t, out_slot, &sv) {
            return runtime.FailSentinel(&*env)
        }
    }
    // 9. Return obj.
    return t.Load(&*env.vs, out_slot)
}

/// Allocates the `LayoutInt32Store` backing cell of `cap_words` capacity and `len_words` initial length.
/// Under a hard Halo `memory_limit`, runs a synchronous full GC and retries once before terminating cleanly.
AllocBufferStore(env: mut runtime.Env, cap_words: u32, len_words: u32): ?elements.StoreView {
    env.s.chunks.SetSyncRetryArmed(true)
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedInt32, cap_words, len_words, 0) else err {
        env.s.chunks.SetSyncRetryArmed(false)
        if !env.s.chunks.OomTriggered() && env.s.chunks.GcRetryRequested() {
            runtime.ForceFullGcForMemoryLimit(env)
            var h2 := runtime.HeapOf(mut *env.s)
            sv_retry := elements.NewLatticeStore(mut h2, elements.KindPackedInt32, cap_words, len_words, 0) else err2 {
                if runtime.HeapLost(&*env) {
                    return none
                }
                match err2 {
                    vm.RangeError {
                        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer allocation failed")
                    }
                    _ {
                        _ = runtime.InternalIn(env)
                    }
                }
                return none
            }
            return some(sv_retry)
        }
        if runtime.HeapLost(&*env) {
            return none
        }
        match err {
            vm.RangeError {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer allocation failed")
            }
            _ {
                _ = runtime.InternalIn(env)
            }
        }
        return none
    }
    env.s.chunks.SetSyncRetryArmed(false)
    return some(sv)
}

/// Links `sv` as `OffElements` on the rooted ArrayBuffer in `t[out_slot]`.
LinkBufferStore(env: mut runtime.Env, t: &runtime.Temps, out_slot: u64, sv: &elements.StoreView): bool {
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreRef32(word.RefIndex(t.Load(&*env.vs, out_slot)), cage.ObjectHeaderBytes, cage.OffElements, sv.idx) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

AbCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If NewTarget is undefined, throw TypeError.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor ArrayBuffer requires 'new'")
    }
    t.Store(mut *env.vs, 0, nt)
    // 2. Let byteLength be ? ToIndex(length).
    len_arg := runtime.Arg(&*env, fp, 0)
    byte_len := ToIndexU64(env, len_arg) else {
        return word.Exc
    }
    // 3. Let requestedMaxByteLength be ? GetArrayBufferMaxByteLengthOption(options).
    opt := GetArrayBufferMaxByteLengthOption(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 4. Return ? AllocateArrayBuffer(NewTarget, byteLength, requestedMaxByteLength).
    return AllocateArrayBuffer(env, t, 0, 1, 2, byte_len, opt.has, opt.max)
}

// ECMA-262 25.1.4.1 ArrayBuffer (sec-arraybuffer-length)
/// The native of `new ArrayBuffer(length[, options])`.
export ArrayBufferConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 3, AbCtorBody)
}

// ECMA-262 25.1.5.1 ArrayBuffer.isView (sec-arraybuffer.isview)
/// The native of `ArrayBuffer.isView(arg)`.
export ArrayBufferIsView(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If arg is not an Object, return false.
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return word.False
    }
    // 2. If arg has a [[ViewedArrayBuffer]] internal slot, return true.
    idx := word.RefIndex(arg)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    inst := env.ss.GetShape(sid).instance_type
    if inst == cell.InstanceDataView || cell.IsTypedArrayType(inst) {
        return word.True
    }
    // 3. Return false.
    return word.False
}

// ECMA-262 25.1.5.3 get ArrayBuffer [ %Symbol.species% ] (sec-get-arraybuffer-%symbol.species%)
/// The getter of `ArrayBuffer[Symbol.species]`: returns `this`.
export ArrayBufferSpeciesGetter(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}
