// Why: Implements the `SharedArrayBuffer` constructor, shared allocation abstract operation, and `SharedArrayBuffer[Symbol.species]`.
// What: `AllocateSharedArrayBuffer`, `SharedArrayBufferConstructor`, `SharedArrayBufferSpeciesGetter`.
// How: Enforces shared-buffer feature gating and per-agent shared-memory reservation budgets, allocates backing storage in shared/public memory, and constructs `InstanceSharedArrayBuffer` cells.

import oct_heap.data
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_platform.vm
import runtime

// ECMA-262 25.2.2.1 AllocateSharedArrayBuffer (sec-allocatesharedarraybuffer)
/// Allocates a `SharedArrayBuffer` (fixed when `!has_max`, growable when `has_max`) using constructor in `t[ctor_slot]`.
/// Reservations are charged to the creating agent's budget; exceeding the remaining limit throws `RangeError`.
export AllocateSharedArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctor_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    byte_len: u64,
    has_max: bool,
    max_byte_len: u64,
): word.Value {
    if !env.realm.SharedMemory() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArrayBuffer is disabled without shared_memory")
    }
    // 1-2. If maxByteLength is not empty and byteLength > maxByteLength, throw RangeError before creating object.
    if has_max && byte_len > max_byte_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer byteLength exceeds maxByteLength")
    }
    // 3. Let obj be ? OrdinaryCreateFromConstructor(constructor, "%SharedArrayBuffer.prototype%", slots).
    proto := runtime.IntrinsicConstructorPrototype(env, t.Load(&*env.vs, ctor_slot), realm.IntrinsicId.SharedArrayBuffer, realm.IntrinsicId.SharedArrayBufferProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, proto_slot, proto)
    if !AllocWithProto(env, t, out_slot, proto_slot, cell.InstanceSharedArrayBuffer, 1, realm.IntrinsicId.SharedArrayBufferProto) {
        return word.Exc
    }
    // 4-9. Create shared backing store after OrdinaryCreateFromConstructor (ECMA-262 25.2.2.1) and charge to agent budget.
    effective_max := if has_max { max_byte_len } else { byte_len }
    if byte_len > data.MaxStoreBytes || effective_max > data.MaxStoreBytes {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer allocation failed: byte length exceeds limit")
    }
    if !runtime.TryReserveExternalMemory(env, effective_max) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer reservation exceeds agent budget")
    }
    flags := trusted.StoreFlagShared | (if has_max { trusted.StoreFlagResizable } else { 0 })
    store_idx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, byte_len, effective_max, flags) else err {
        match err {
            vm.Unsupported {
                return runtime.InternalIn(env)
            }
            _ {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer allocation failed: reservation exceeds limit")
            }
        }
    }
    runtime.ChargeExternalMemory(env, effective_max, false)
    if !WriteSharedBufferStoreIdx(&*env, word.RefIndex(t.Load(&*env.vs, out_slot)), store_idx) {
        return runtime.InternalIn(env)
    }
    // 10. Return obj.
    return t.Load(&*env.vs, out_slot)
}

SabCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If NewTarget is undefined, throw TypeError.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor SharedArrayBuffer requires 'new'")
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
    // 4. Return ? AllocateSharedArrayBuffer(NewTarget, byteLength, requestedMaxByteLength).
    return AllocateSharedArrayBuffer(env, t, 0, 1, 2, byte_len, opt.has, opt.max)
}

// ECMA-262 25.2.3.1 SharedArrayBuffer (sec-sharedarraybuffer-length)
/// The native of `new SharedArrayBuffer(length[, options])`.
export SharedArrayBufferConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 3, SabCtorBody)
}

// ECMA-262 25.2.4.2 get SharedArrayBuffer [ %Symbol.species% ] (sec-sharedarraybuffer-%symbol.species%)
/// The getter of `SharedArrayBuffer[Symbol.species]`: returns `this`.
export SharedArrayBufferSpeciesGetter(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}
