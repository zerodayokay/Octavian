// Why: Root module of `Atomics`, providing TypedArray integer/waitable validation and atomic byte-index calculation/revalidation abstract operations.
// What: `Layer`, `IsIntegerTypedArrayKind`, `IsWaitableTypedArrayKind`, `IsSharedBufferObj`, `ValidateIntegerTypedArray`, `ValidateAtomicAccess`, `ValidateAtomicAccessOnWitness`, `ValidateAtomicAccessOnIntegerTypedArray`, `ValidateAtomicAccessArg`, `RevalidateAtomicAccess`, `RevalidateTypedArray`.
// How: Implements ECMA-262 25.4.3.1-4 in safe Mk, capturing element shift and byte offset before `ToIndex` coercion and revalidating bounds against detached or resized buffers afterwards.

import builtins
import builtins.bigint
import builtins.buffer
import builtins.object
import builtins.typedarray
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + bigint.Layer() + buffer.Layer() + object.Layer() + typedarray.Layer()
}

/// Returns `true` when `kind` is one of the 8 integer TypedArray kinds allowed by `Atomics`
/// (`Int8`, `Uint8`, `Int16`, `Uint16`, `Int32`, `Uint32`, `BigInt64`, `BigUint64`; rejects `Uint8Clamped` and `Float*`).
export IsIntegerTypedArrayKind(kind: typedarray.TypedArrayKind): bool {
    return match kind {
        typedarray.TypedArrayKind.Uint8Clamped | typedarray.TypedArrayKind.Float16 | typedarray.TypedArrayKind.Float32 | typedarray.TypedArrayKind.Float64 { false }
        _ { true }
    }
}

/// Returns `true` when `kind` is waitable (`Int32` or `BigInt64`).
export IsWaitableTypedArrayKind(kind: typedarray.TypedArrayKind): bool {
    return kind == typedarray.TypedArrayKind.Int32 || kind == typedarray.TypedArrayKind.BigInt64
}

/// Returns `true` when `buf` is a `SharedArrayBuffer` object (`cell.InstanceSharedArrayBuffer`).
export IsSharedBufferObj(env: &runtime.Env, buf: word.Value): bool {
    if !word.IsObject(buf) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(buf), cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceSharedArrayBuffer
}

// ECMA-262 25.4.3.1 ValidateIntegerTypedArray (sec-validateintegertypedarray)
/// Validates that `ta` is a non-detached, in-bounds integer TypedArray (and waitable when `waitable == true`).
export ValidateIntegerTypedArray(env: mut runtime.Env, ta: word.Value, waitable: bool): ?typedarray.TypedArrayWitness {
    // 2. Let taRecord be ? ValidateTypedArray(ta, unordered).
    w := typedarray.ValidateTypedArray(env, ta, "Atomics operation called on invalid TypedArray") else {
        return none
    }
    // 3-5. Check waitable (`Int32` / `BigInt64`) or unclamped integer / BigInt element type.
    if waitable {
        if !IsWaitableTypedArrayKind(w.kind) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics wait/notify requires an Int32Array or BigInt64Array")
            return none
        }
    } else if !IsIntegerTypedArrayKind(w.kind) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics operation requires an integer TypedArray")
        return none
    }
    // 6. Return taRecord.
    return some(w)
}

// ECMA-262 25.4.3.2 ValidateAtomicAccess (sec-validateatomicaccess)
/// Validates `request_index` via `ToIndex` and bounds against `ta_record`, returning `byteIndexInBuffer` or `none`.
export ValidateAtomicAccess(
    env: mut runtime.Env,
    ta_record: &typedarray.TypedArrayWitness,
    request_index: word.Value,
): ?u64 {
    // 1. Let length be TypedArrayLength(taRecord).
    len := typedarray.TypedArrayLength(ta_record)
    // 5-7. Read elementShift and [[ByteOffset]] before ToIndex so nothing borrows `ta_record` across collection.
    elem_shift := typedarray.SpecOf(ta_record.kind).elem_shift
    offset := ta_record.byte_offset
    // 2. Let accessIndex be ? ToIndex(requestIndex).
    access_idx := buffer.ToIndexU64(env, request_index) else {
        return none
    }
    // 3-4. Assert accessIndex >= 0; if accessIndex >= length, throw RangeError.
    if access_idx >= len {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomic index out of bounds")
        return none
    }
    // 8. Return (accessIndex * elementSize) + offset.
    return some((access_idx << elem_shift) +% offset)
}

/// Witness-parameterized alias for `ValidateAtomicAccess`.
export ValidateAtomicAccessOnWitness(
    env: mut runtime.Env,
    ta_record: &typedarray.TypedArrayWitness,
    request_index: word.Value,
): ?u64 {
    return ValidateAtomicAccess(env, ta_record, request_index)
}

// ECMA-262 25.4.3.3 ValidateAtomicAccessOnIntegerTypedArray (sec-validateatomicaccessonintegertypedarray)
/// Validates `ta` as an integer TypedArray and `request_index` as an in-bounds element index, returning `byteIndexInBuffer`.
export ValidateAtomicAccessOnIntegerTypedArray(
    env: mut runtime.Env,
    ta: word.Value,
    request_index: word.Value,
): ?u64 {
    // 1-2. Let taRecord be ? ValidateIntegerTypedArray(ta, false). Return ? ValidateAtomicAccess(taRecord, requestIndex).
    t := runtime.ReserveTopWith(env, [ta, request_index][..]) else {
        return none
    }
    defer runtime.Release(env, t)
    w := ValidateIntegerTypedArray(env, t.Load(&*env.vs, 0), false) else {
        return none
    }
    return ValidateAtomicAccess(env, &w, t.Load(&*env.vs, 1))
}

/// Validates frame argument `arg_idx` against `ta_record`, returning `byteIndexInBuffer` or `none`.
export ValidateAtomicAccessArg(
    env: mut runtime.Env,
    ta_record: &typedarray.TypedArrayWitness,
    fp: u64,
    arg_idx: u32,
): ?u64 {
    return ValidateAtomicAccess(env, ta_record, runtime.Arg(&*env, fp, arg_idx))
}

// ECMA-262 25.4.3.4 RevalidateAtomicAccess (sec-revalidateatomicaccess)
/// Re-validates `ta` and `byte_index` after user-observable argument coercions (throws `TypeError` if OOB/detached,
/// `RangeError` if an `AUTO` buffer shrunk past `byte_index + elementSize - 1`).
export RevalidateAtomicAccess(
    env: mut runtime.Env,
    ta: word.Value,
    byte_index: u64,
): ?typedarray.TypedArrayWitness {
    // 2. Let taRecord be ? ValidateTypedArrayBounds(ta, unordered).
    w := typedarray.ValidateTypedArray(env, ta, "TypedArray is detached or out of bounds") else {
        return none
    }
    // 3-4. Assert byteIndexInBuffer >= ta.[[ByteOffset]]; let elementSize be TypedArrayElementSize(ta).
    elem_size := typedarray.SpecOf(w.kind).elem_size
    // 5-6. Let elementLastByteIndex be byteIndexInBuffer + elementSize - 1; if >= [[CachedBufferByteLength]], throw RangeError.
    last_byte := byte_index +% (elem_size -% 1)
    if byte_index < w.byte_offset || last_byte >= w.cached_buf_len {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomic access out of bounds after buffer resize")
        return none
    }
    // 7. Return taRecord.
    return some(w)
}

/// Reloads and revalidates a `TypedArrayWitness` stored in `t[ta_slot]`, returning `none` with TypeError if detached/OOB.
export RevalidateTypedArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ta_slot: u64,
    msg: str,
): ?typedarray.TypedArrayWitness {
    return typedarray.RevalidateTypedArray(env, t, ta_slot, msg)
}
