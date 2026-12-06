// Why: Implements all standard `Atomics` operations (`add`, `and`, `compareExchange`, `exchange`, `isLockFree`, `load`, `notify`, `or`, `pause`, `store`, `sub`, `wait`, `waitAsync`, `xor`).
// What: `AtomicsAdd`, `AtomicsAnd`, `AtomicsExchange`, `AtomicsOr`, `AtomicsSub`, `AtomicsXor`, `AtomicsCompareExchange`, `AtomicsLoad`, `AtomicsStore`, `AtomicsIsLockFree`, `AtomicsWait`, `AtomicsWaitAsync`, `AtomicsNotify`, `AtomicsPause`.
// How: Validates integer TypedArrays (or dispatches `SharedStruct`/`SharedArray` targets to `shared_struct.mk`), routes `SharedArrayBuffer` accesses through `oct_heap.shared_mem` and non-shared buffers through safe store slots, and dispatches `wait`/`waitAsync`/`notify`/`pause` via `cx.AtomicsHooks`.

import builtins.bigint
import builtins.buffer
import builtins.object
import builtins.typedarray
import oct_base.bits
import oct_heap.cx
import oct_heap.shared_mem
import oct_heap.word
import obj_bigint = oct_object.bigint
import oct_object.value
import runtime
import std.atomic
import std.math

/// Temps slot holding the validated TypedArray argument across ToIndex/ToIntegerOrInfinity/ToBigInt coercions.
const SlotTa: u64 = 0

/// Temps slot holding the coerced BigInt value for `Atomics.store` on BigInt64/BigUint64 TypedArrays.
const SlotCoerced: u64 = 1

/// Read-modify-write operations supported by `AtomicReadModifyWrite`.
enum AtomicRmwOp: u8 {
    Add
    Sub
    And
    Or
    Xor
    Exchange
}

/// Extracts the low 64 bits (modulo 2^64, two's complement) of a BigInt value word without allocating.
BigIntLowU64(env: &runtime.Env, bi: word.Value): u64 {
    idx := word.RefIndex(bi)
    cl := obj_bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(idx)
    if n == 0 {
        return 0
    }
    lo := cl.Limb(idx, n, 0)
    return if cl.IsNegative(idx) { 0 -% lo } else { lo }
}

/// Bitmask covering the element width in bits for integer TypedArray kind `kind`.
WidthMask(kind: typedarray.TypedArrayKind): u64 {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 { 0xFF }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 { 0xFFFF }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 { 0xFFFF_FFFF }
        typedarray.TypedArrayKind.BigInt64 | typedarray.TypedArrayKind.BigUint64 { 0xFFFF_FFFF_FFFF_FFFF }
        _ { 0 }
    }
}

/// Converts a Number `n` (already coerced via `ToIntegerOrInfinity`) to the masked raw unsigned bits of `kind`.
NumberToRawBits(n: f64, kind: typedarray.TypedArrayKind): u64 {
    return u64(math.WrapU32(n)) & WidthMask(kind)
}

/// Reads an integer TypedArray element of `kind` at `byte_idx` from `store_idx` as zero-extended `u64` bits.
ReadStoreRawBits(
    env: &runtime.Env,
    store_idx: u32,
    store_size: u64,
    byte_idx: u64,
    kind: typedarray.TypedArrayKind,
): u64 {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            u64(buffer.ReadByte(env, store_idx, store_size, byte_idx))
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            u64(buffer.ReadU16(env, store_idx, store_size, byte_idx, true))
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            u64(buffer.ReadU32(env, store_idx, store_size, byte_idx, true))
        }
        typedarray.TypedArrayKind.BigInt64 | typedarray.TypedArrayKind.BigUint64 {
            buffer.ReadU64(env, store_idx, store_size, byte_idx, true)
        }
        _ { 0 }
    }
}

/// Writes `raw` (masked to element width) at `byte_idx` into `store_idx` in host little-endian byte order.
WriteStoreRawBits(
    env: &runtime.Env,
    store_idx: u32,
    store_size: u64,
    byte_idx: u64,
    kind: typedarray.TypedArrayKind,
    raw: u64,
): bool {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            buffer.WriteByte(env, store_idx, store_size, byte_idx, Trunc[u8](raw & 0xFF))
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            buffer.WriteU16(env, store_idx, store_size, byte_idx, Trunc[u16](raw & 0xFFFF), true)
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            buffer.WriteU32(env, store_idx, store_size, byte_idx, Trunc[u32](raw & 0xFFFF_FFFF), true)
        }
        typedarray.TypedArrayKind.BigInt64 | typedarray.TypedArrayKind.BigUint64 {
            buffer.WriteU64(env, store_idx, store_size, byte_idx, raw, true)
        }
        _ { false }
    }
}

/// Converts raw element bits `raw` of `kind` into a JS Number or BigInt return value (`RawBytesToNumeric`, 25.1.3.14).
RawBitsToReturnWord(env: mut runtime.Env, raw: u64, kind: typedarray.TypedArrayKind): word.Value {
    return match kind {
        typedarray.TypedArrayKind.Int8 { word.BoxInt32(i32(Trunc[i8](Trunc[u8](raw & 0xFF)))) }
        typedarray.TypedArrayKind.Uint8 { word.BoxInt32(i32(Trunc[u8](raw & 0xFF))) }
        typedarray.TypedArrayKind.Int16 { word.BoxInt32(i32(Trunc[i16](Trunc[u16](raw & 0xFFFF)))) }
        typedarray.TypedArrayKind.Uint16 { word.BoxInt32(i32(Trunc[u16](raw & 0xFFFF))) }
        typedarray.TypedArrayKind.Int32 { word.BoxInt32(bits.U32AsI32(Trunc[u32](raw & 0xFFFF_FFFF))) }
        typedarray.TypedArrayKind.Uint32 { value.FromNumber(f64(Trunc[u32](raw & 0xFFFF_FFFF))) }
        typedarray.TypedArrayKind.BigInt64 { bigint.FromInt64(env, Trunc[i64](raw)) }
        typedarray.TypedArrayKind.BigUint64 { bigint.FromUint64(env, raw) }
        _ { runtime.InternalIn(env) }
    }
}

/// Applies modular `op` between `old` and `arg` masked to `mask`.
ApplyRmw(op: AtomicRmwOp, old: u64, arg: u64, mask: u64): u64 {
    return match op {
        AtomicRmwOp.Add { (old +% arg) & mask }
        AtomicRmwOp.Sub { (old -% arg) & mask }
        AtomicRmwOp.And { (old & arg) & mask }
        AtomicRmwOp.Or { (old | arg) & mask }
        AtomicRmwOp.Xor { (old ^ arg) & mask }
        AtomicRmwOp.Exchange { arg & mask }
    }
}

// ECMA-262 25.4.3.17 AtomicReadModifyWrite (sec-atomicreadmodifywrite)
/// Shared implementation for `Atomics.{add, sub, and, or, xor, exchange}` with GC rooting over `ToIndex`/`ToBigInt`/`ToIntegerOrInfinity`.
AtomicReadModifyWriteIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, op: AtomicRmwOp): word.Value {
    // 1. Let byteIndexInBuffer be ? ValidateAtomicAccessOnIntegerTypedArray(typedArray, index).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w0 := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), false) else {
        return word.Exc
    }
    kind0 := w0.kind
    is_bigint := typedarray.SpecOf(kind0).is_bigint
    byte_idx := ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 2-3. Coerce value to BigInt or Number via ToIntegerOrInfinity before revalidating.
    var arg_bits: u64 = 0
    if is_bigint {
        u := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        arg_bits = u
    } else {
        n := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        arg_bits = NumberToRawBits(n, kind0)
    }
    // 4. Perform ? RevalidateAtomicAccess(typedArray, byteIndexInBuffer).
    w := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    // 5-7. Perform GetModifySetValueInBuffer and return RawBytesToNumeric(old).
    if IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w.ta_idx)) {
        sv := buffer.SharedBufferView(&*env, w.buf_idx)
        old := SharedRmw(&*env, sv.offset +% byte_idx, w.kind, op, arg_bits)
        return RawBitsToReturnWord(env, old, w.kind)
    }
    store_idx := buffer.BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := buffer.BufferStoreSize(&*env, store_idx)
    old := ReadStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind)
    next := ApplyRmw(op, old, arg_bits, WidthMask(w.kind))
    if !WriteStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind, next) {
        return runtime.InternalIn(env)
    }
    return RawBitsToReturnWord(env, old, w.kind)
}

RmwAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.Add)
}

RmwSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.Sub)
}

RmwAndIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.And)
}

RmwOrIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.Or)
}

RmwXorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.Xor)
}

RmwExchangeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AtomicReadModifyWriteIn(env, fp, t, AtomicRmwOp.Exchange)
}

// ECMA-262 25.4.4 Atomics.add (sec-atomics.add)
/// The native of `Atomics.add(typedArray, index, value)`.
export AtomicsAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, RmwAddIn)
}

// ECMA-262 25.4.5 Atomics.and (sec-atomics.and)
/// The native of `Atomics.and(typedArray, index, value)`.
export AtomicsAnd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, RmwAndIn)
}

// ECMA-262 25.4.7 Atomics.exchange (sec-atomics.exchange)
/// The native of `Atomics.exchange(typedArrayOrSharedStruct, indexOrField, value)`.
export AtomicsExchange(env: mut runtime.Env, fp: u64): word.Value {
    if IsSharedStructOrArray(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.WithTemps(env, fp, 3, 2, SharedAtomicExchangeIn)
    }
    return runtime.WithTemps(env, fp, 3, 1, RmwExchangeIn)
}

// ECMA-262 25.4.11 Atomics.or (sec-atomics.or)
/// The native of `Atomics.or(typedArray, index, value)`.
export AtomicsOr(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, RmwOrIn)
}

// ECMA-262 25.4.14 Atomics.sub (sec-atomics.sub)
/// The native of `Atomics.sub(typedArray, index, value)`.
export AtomicsSub(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, RmwSubIn)
}

// ECMA-262 25.4.17 Atomics.xor (sec-atomics.xor)
/// The native of `Atomics.xor(typedArray, index, value)`.
export AtomicsXor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, RmwXorIn)
}

// ---- Atomics.compareExchange ----

CompareExchangeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let byteIndexInBuffer be ? ValidateAtomicAccessOnIntegerTypedArray(typedArray, index).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w0 := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), false) else {
        return word.Exc
    }
    kind0 := w0.kind
    is_bigint := typedarray.SpecOf(kind0).is_bigint
    byte_idx := ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 4-5. Coerce expectedValue then replacementValue (ToBigInt or ToIntegerOrInfinity).
    var exp_bits: u64 = 0
    var rep_bits: u64 = 0
    if is_bigint {
        eb := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        exp_bits = eb
        rb := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 3)) else {
            return word.Exc
        }
        rep_bits = rb
    } else {
        en := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        exp_bits = NumberToRawBits(en, kind0)
        rn := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 3)) else {
            return word.Exc
        }
        rep_bits = NumberToRawBits(rn, kind0)
    }
    // 6. Perform ? RevalidateAtomicAccess(typedArray, byteIndexInBuffer).
    w := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    // 7-14. Compare raw bytes and replace if equal; return old numeric value.
    if IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w.ta_idx)) {
        sv := buffer.SharedBufferView(&*env, w.buf_idx)
        old := SharedCompareExchange(&*env, sv.offset +% byte_idx, w.kind, exp_bits, rep_bits)
        return RawBitsToReturnWord(env, old, w.kind)
    }
    store_idx := buffer.BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := buffer.BufferStoreSize(&*env, store_idx)
    old := ReadStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind)
    mask := WidthMask(w.kind)
    if (old & mask) == (exp_bits & mask) {
        if !WriteStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind, rep_bits & mask) {
            return runtime.InternalIn(env)
        }
    }
    return RawBitsToReturnWord(env, old, w.kind)
}

// ECMA-262 25.4.6 Atomics.compareExchange (sec-atomics.compareexchange)
/// The native of `Atomics.compareExchange(typedArrayOrSharedStruct, indexOrField, expectedValue, replacementValue)`.
export AtomicsCompareExchange(env: mut runtime.Env, fp: u64): word.Value {
    if IsSharedStructOrArray(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.WithTemps(env, fp, 4, 4, SharedAtomicCompareExchangeIn)
    }
    return runtime.WithTemps(env, fp, 4, 1, CompareExchangeIn)
}

// ---- Atomics.load ----

LoadIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let byteIndexInBuffer be ? ValidateAtomicAccessOnIntegerTypedArray(typedArray, index).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w0 := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), false) else {
        return word.Exc
    }
    byte_idx := ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 2. Perform ? RevalidateAtomicAccess(typedArray, byteIndexInBuffer).
    w := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    // 3-5. Return GetValueFromBuffer(buffer, byteIndexInBuffer, elementType, true, seq-cst).
    if IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w.ta_idx)) {
        sv := buffer.SharedBufferView(&*env, w.buf_idx)
        raw := SharedLoadSeqCst(&*env, sv.offset +% byte_idx, w.kind)
        return RawBitsToReturnWord(env, raw, w.kind)
    }
    store_idx := buffer.BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := buffer.BufferStoreSize(&*env, store_idx)
    raw := ReadStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind)
    return RawBitsToReturnWord(env, raw, w.kind)
}

// ECMA-262 25.4.9 Atomics.load (sec-atomics.load)
/// The native of `Atomics.load(typedArrayOrSharedStruct, indexOrField)`.
export AtomicsLoad(env: mut runtime.Env, fp: u64): word.Value {
    if IsSharedStructOrArray(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.WithTemps(env, fp, 2, 1, SharedAtomicLoadIn)
    }
    return runtime.WithTemps(env, fp, 2, 1, LoadIn)
}

// ---- Atomics.store ----

StoreIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let byteIndexInBuffer be ? ValidateAtomicAccessOnIntegerTypedArray(typedArray, index).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w0 := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), false) else {
        return word.Exc
    }
    kind0 := w0.kind
    is_bigint := typedarray.SpecOf(kind0).is_bigint
    byte_idx := ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 2-3. Coerce value to BigInt or Number via ToIntegerOrInfinity (which becomes the return value).
    var raw_bits: u64 = 0
    var coerced_num: f64 = 0.0
    if is_bigint {
        bi := bigint.ToBigInt(env, runtime.Arg(&*env, fp, 2))
        if word.IsSentinel(bi) {
            return bi
        }
        t.Store(mut *env.vs, SlotCoerced, bi)
        raw_bits = BigIntLowU64(&*env, t.Load(&*env.vs, SlotCoerced))
    } else {
        n := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        coerced_num = n
        raw_bits = NumberToRawBits(n, kind0)
    }
    // 4. Perform ? RevalidateAtomicAccess(typedArray, byteIndexInBuffer).
    w := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    // 5-7. SetValueInBuffer(buffer, byteIndexInBuffer, elementType, coerced, true, seq-cst).
    if IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w.ta_idx)) {
        sv := buffer.SharedBufferView(&*env, w.buf_idx)
        SharedStoreSeqCst(&*env, sv.offset +% byte_idx, w.kind, raw_bits)
        if is_bigint {
            return t.Load(&*env.vs, SlotCoerced)
        }
        return value.FromNumber(coerced_num)
    }
    store_idx := buffer.BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := buffer.BufferStoreSize(&*env, store_idx)
    if !WriteStoreRawBits(&*env, store_idx, store_size, byte_idx, w.kind, raw_bits) {
        return runtime.InternalIn(env)
    }
    // 8. Return coerced.
    if is_bigint {
        return t.Load(&*env.vs, SlotCoerced)
    }
    return value.FromNumber(coerced_num)
}

// ECMA-262 25.4.13 Atomics.store (sec-atomics.store)
/// The native of `Atomics.store(typedArrayOrSharedStruct, indexOrField, value)`.
export AtomicsStore(env: mut runtime.Env, fp: u64): word.Value {
    if IsSharedStructOrArray(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.WithTemps(env, fp, 3, 2, SharedAtomicStoreIn)
    }
    return runtime.WithTemps(env, fp, 3, 2, StoreIn)
}

// ---- Atomics.isLockFree ----

// ECMA-262 25.4.8 Atomics.isLockFree (sec-atomics.islockfree)
/// The native of `Atomics.isLockFree(size)`: `true` for 1, 2, 4, 8 on x86-64.
export AtomicsIsLockFree(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let n be ? ToIntegerOrInfinity(size).
    n := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 2-7. On x86-64, [[IsLockFree1]], [[IsLockFree2]], 4, and [[IsLockFree8]] are all true; others false.
    return word.BoxBool(n == 1.0 || n == 2.0 || n == 4.0 || n == 8.0)
}

// ---- Atomics.wait / Atomics.waitAsync / Atomics.notify / Atomics.pause ----

/// Performs SeqCst read-modify-write on a SharedArrayBuffer via `oct_heap.shared_mem`.
SharedRmw(env: &runtime.Env, abs: u64, kind: typedarray.TypedArrayKind, op: AtomicRmwOp, arg_bits: u64): u64 {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            v := Trunc[u8](arg_bits & 0xFF)
            u64(match op {
                AtomicRmwOp.Add { shared_mem.Add8(env.s.c, abs, v) }
                AtomicRmwOp.Sub { shared_mem.Sub8(env.s.c, abs, v) }
                AtomicRmwOp.And { shared_mem.And8(env.s.c, abs, v) }
                AtomicRmwOp.Or { shared_mem.Or8(env.s.c, abs, v) }
                AtomicRmwOp.Xor { shared_mem.Xor8(env.s.c, abs, v) }
                AtomicRmwOp.Exchange { shared_mem.Exchange8(env.s.c, abs, v) }
            })
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            v := Trunc[u16](arg_bits & 0xFFFF)
            u64(match op {
                AtomicRmwOp.Add { shared_mem.Add16(env.s.c, abs, v) }
                AtomicRmwOp.Sub { shared_mem.Sub16(env.s.c, abs, v) }
                AtomicRmwOp.And { shared_mem.And16(env.s.c, abs, v) }
                AtomicRmwOp.Or { shared_mem.Or16(env.s.c, abs, v) }
                AtomicRmwOp.Xor { shared_mem.Xor16(env.s.c, abs, v) }
                AtomicRmwOp.Exchange { shared_mem.Exchange16(env.s.c, abs, v) }
            })
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            v := Trunc[u32](arg_bits & 0xFFFF_FFFF)
            u64(match op {
                AtomicRmwOp.Add { shared_mem.Add32(env.s.c, abs, v) }
                AtomicRmwOp.Sub { shared_mem.Sub32(env.s.c, abs, v) }
                AtomicRmwOp.And { shared_mem.And32(env.s.c, abs, v) }
                AtomicRmwOp.Or { shared_mem.Or32(env.s.c, abs, v) }
                AtomicRmwOp.Xor { shared_mem.Xor32(env.s.c, abs, v) }
                AtomicRmwOp.Exchange { shared_mem.Exchange32(env.s.c, abs, v) }
            })
        }
        _ {
            match op {
                AtomicRmwOp.Add { shared_mem.Add64(env.s.c, abs, arg_bits) }
                AtomicRmwOp.Sub { shared_mem.Sub64(env.s.c, abs, arg_bits) }
                AtomicRmwOp.And { shared_mem.And64(env.s.c, abs, arg_bits) }
                AtomicRmwOp.Or { shared_mem.Or64(env.s.c, abs, arg_bits) }
                AtomicRmwOp.Xor { shared_mem.Xor64(env.s.c, abs, arg_bits) }
                AtomicRmwOp.Exchange { shared_mem.Exchange64(env.s.c, abs, arg_bits) }
            }
        }
    }
}

/// Performs SeqCst compareExchange on a SharedArrayBuffer via `oct_heap.shared_mem`.
SharedCompareExchange(env: &runtime.Env, abs: u64, kind: typedarray.TypedArrayKind, exp_bits: u64, rep_bits: u64): u64 {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            u64(shared_mem.CompareExchange8(env.s.c, abs, Trunc[u8](exp_bits & 0xFF), Trunc[u8](rep_bits & 0xFF)))
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            u64(shared_mem.CompareExchange16(env.s.c, abs, Trunc[u16](exp_bits & 0xFFFF), Trunc[u16](rep_bits & 0xFFFF)))
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            u64(shared_mem.CompareExchange32(env.s.c, abs, Trunc[u32](exp_bits & 0xFFFF_FFFF), Trunc[u32](rep_bits & 0xFFFF_FFFF)))
        }
        _ {
            shared_mem.CompareExchange64(env.s.c, abs, exp_bits, rep_bits)
        }
    }
}

/// Performs SeqCst load on a SharedArrayBuffer via `oct_heap.shared_mem`.
SharedLoadSeqCst(env: &runtime.Env, abs: u64, kind: typedarray.TypedArrayKind): u64 {
    return match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            u64(shared_mem.LoadSeqCst8(env.s.c, abs))
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            u64(shared_mem.LoadSeqCst16(env.s.c, abs))
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            u64(shared_mem.LoadSeqCst32(env.s.c, abs))
        }
        _ {
            shared_mem.LoadSeqCst64(env.s.c, abs)
        }
    }
}

/// Performs SeqCst store on a SharedArrayBuffer via `oct_heap.shared_mem`.
SharedStoreSeqCst(env: &runtime.Env, abs: u64, kind: typedarray.TypedArrayKind, raw_bits: u64) {
    match kind {
        typedarray.TypedArrayKind.Int8 | typedarray.TypedArrayKind.Uint8 {
            shared_mem.StoreSeqCst8(env.s.c, abs, Trunc[u8](raw_bits & 0xFF))
        }
        typedarray.TypedArrayKind.Int16 | typedarray.TypedArrayKind.Uint16 {
            shared_mem.StoreSeqCst16(env.s.c, abs, Trunc[u16](raw_bits & 0xFFFF))
        }
        typedarray.TypedArrayKind.Int32 | typedarray.TypedArrayKind.Uint32 {
            shared_mem.StoreSeqCst32(env.s.c, abs, Trunc[u32](raw_bits & 0xFFFF_FFFF))
        }
        _ {
            shared_mem.StoreSeqCst64(env.s.c, abs, raw_bits)
        }
    }
}

// ECMA-262 25.4.3.14 DoWait (sec-dowait)
/// Coerces wait/waitAsync arguments per ECMA-262 25.4.3.14 and dispatches through `AtomicsHooks`.
DoWaitIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_async: bool): word.Value {
    // 1. Let taRecord be ? ValidateIntegerTypedArray(typedArray, true).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w0 := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), true) else {
        return word.Exc
    }
    // 2-3. Let buffer be taRecord.[[Object]].[[ViewedArrayBuffer]]. If IsSharedArrayBuffer(buffer) is false, throw TypeError.
    if !IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w0.ta_idx)) {
        msg := if is_async { "Atomics.waitAsync requires a SharedArrayBuffer" } else { "Atomics.wait requires a SharedArrayBuffer" }
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
    }
    // 4. Let i be ? ValidateAtomicAccess(taRecord, index).
    is_i64 := w0.kind == typedarray.TypedArrayKind.BigInt64
    byte_idx := ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 5-6. Coerce expected value: ToBigInt64 if BigInt64, else ToInt32.
    var expected: i64 = 0
    if is_i64 {
        u := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        expected = Trunc[i64](u)
    } else {
        n := object.ToNumber(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        expected = i64(object.Int32Of(n))
    }
    // 7. Coerce timeout to finite non-negative nanoseconds or infinite (no timeout).
    q := object.ToNumber(env, runtime.Arg(&*env, fp, 3)) else {
        return word.Exc
    }
    var has_timeout := false
    var timeout_ns: f64 = 0.0
    if !math.IsNan(q) {
        if q <= 0.0 {
            has_timeout = true
            timeout_ns = 0.0
        } else if !math.IsInf(q) {
            has_timeout = true
            timeout_ns = q * 1_000_000.0
        }
    }
    // 8-9. Re-validate typed array after user-observable coercions and dispatch via `AtomicsHooks`.
    w := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    store_idx := buffer.SharedBufferStoreIdx(&*env, w.buf_idx)
    if is_async {
        res := env.realm.AtomicsHooks().InvokeWaitAsync(store_idx.raw, byte_idx, is_i64, expected, has_timeout, timeout_ns)
        return match res.status {
            cx.AtomicsTerm { word.Term }
            cx.AtomicsExc { word.Exc }
            _ {
                runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.waitAsync is not enabled on this cluster")
            }
        }
    }
    status := env.realm.AtomicsHooks().InvokeWait(store_idx.raw, byte_idx, is_i64, expected, has_timeout, timeout_ns)
    return match status {
        cx.AtomicsOk { object.AtomString(env, "ok") }
        cx.AtomicsNotEqual { object.AtomString(env, "not-equal") }
        cx.AtomicsTimedOut { object.AtomString(env, "timed-out") }
        cx.AtomicsTerm { word.Term }
        cx.AtomicsExc { word.Exc }
        _ {
            runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.wait is not enabled on this cluster")
        }
    }
}

DoWaitSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DoWaitIn(env, fp, t, false)
}

DoWaitAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DoWaitIn(env, fp, t, true)
}

// ECMA-262 25.4.15 Atomics.wait (sec-atomics.wait)
/// The native of `Atomics.wait(typedArray, index, value, timeout)`.
export AtomicsWait(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 4, 1, DoWaitSyncIn)
}

// ECMA-262 25.4.16 Atomics.waitAsync (sec-atomics.waitasync)
/// The native of `Atomics.waitAsync(typedArray, index, value, timeout)`.
export AtomicsWaitAsync(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 4, 1, DoWaitAsyncIn)
}

NotifyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let taRecord be ? ValidateIntegerTypedArray(typedArray, true).
    t.Store(mut *env.vs, SlotTa, runtime.Arg(&*env, fp, 0))
    w := ValidateIntegerTypedArray(env, t.Load(&*env.vs, SlotTa), true) else {
        return word.Exc
    }
    // 2. Let byteIndexInBuffer be ? ValidateAtomicAccess(taRecord, index).
    idx_arg := runtime.Arg(&*env, fp, 1)
    byte_idx := ValidateAtomicAccess(env, &w, idx_arg) else {
        return word.Exc
    }
    // 3-4. If count is undefined, let c be +∞; else let c be max(? ToIntegerOrInfinity(count), 0).
    var count_u64: u64 = 0xFFFF_FFFF_FFFF_FFFF
    c_arg := runtime.Arg(&*env, fp, 2)
    if !word.IsUndefined(c_arg) {
        c := runtime.ToIntegerOrInfinity(env, c_arg) else {
            return word.Exc
        }
        if c <= 0.0 {
            count_u64 = 0
        } else if !math.IsInf(c) && c < 18_446_744_073_709_551_615.0 {
            count_u64 = Cast[u64](c)
        }
    }
    // 5-6. Let buffer be ta.[[ViewedArrayBuffer]]. If IsSharedArrayBuffer(buffer) is false, return +0.
    ta_idx := word.RefIndex(t.Load(&*env.vs, SlotTa))
    if !IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, ta_idx)) {
        return word.BoxInt32(0)
    }
    w_cur := RevalidateAtomicAccess(env, t.Load(&*env.vs, SlotTa), byte_idx) else {
        return word.Exc
    }
    store_idx := buffer.SharedBufferStoreIdx(&*env, w_cur.buf_idx)
    res := env.realm.AtomicsHooks().InvokeNotify(store_idx.raw, byte_idx, count_u64)
    return match res.status {
        cx.AtomicsOk { value.FromNumber(Cast[f64](res.woken)) }
        cx.AtomicsTerm { word.Term }
        cx.AtomicsExc { word.Exc }
        _ {
            runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.notify is not enabled on this cluster")
        }
    }
}

// ECMA-262 25.4.10 Atomics.notify (sec-atomics.notify)
/// The native of `Atomics.notify(typedArray, index, count)`.
export AtomicsNotify(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, NotifyIn)
}

// ECMA-262 25.4.12 Atomics.pause (sec-atomics.pause)
/// The native of `Atomics.pause()`: updates the agent's spinning hint flag, issues `atomic.Pause()`, and returns `undefined`.
export AtomicsPause(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Signal CPU spin-wait hint and mark spinning flag via `AtomicsHooks`.
    env.realm.AtomicsHooksMut().SetPauseFlag(true)
    atomic.Pause()
    // 2. Return undefined.
    return word.Undefined
}
