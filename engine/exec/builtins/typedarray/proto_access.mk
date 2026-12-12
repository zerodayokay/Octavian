// Why: TypedArray methods must remain correct across user callbacks and aliased buffers.
// What: Accessors, fill, copyWithin, reverse, set, slice, subarray, toReversed and with.
// How: Revalidate views after coercion, then select a copy strategy based on kind and overlap.

import builtins.array
import builtins.buffer
import oct_heap.word
import oct_object.realm
import runtime
import std.math

// %TypedArray%.prototype getters and structural/mutating/copying methods:
// buffer, byteLength, byteOffset, length, [Symbol.toStringTag],
// at, copyWithin, fill, reverse, set, slice, subarray, toReversed, with
// (ECMA-262 23.2.3.1-4, .6, .9, .21, .25-27, .30, .32, .36, .38).

// ---- Getters ----

// ECMA-262 23.2.3.2 get %TypedArray%.prototype.buffer (sec-get-%typedarray%.prototype.buffer)
/// The getter of `%TypedArray%.prototype.buffer`.
export TypedArrayProtoBuffer(env: mut runtime.Env, fp: u64): word.Value {
    info := RequireTypedArray(env, runtime.ThisArg(&*env, fp), "get %TypedArray%.prototype.buffer called on incompatible receiver") else {
        return word.Exc
    }
    return TypedArrayBufferOf(&*env, info.idx)
}

// ECMA-262 23.2.3.3 get %TypedArray%.prototype.byteLength (sec-get-%typedarray%.prototype.bytelength)
/// The getter of `%TypedArray%.prototype.byteLength` (returns `0` when detached or out of bounds).
export TypedArrayProtoByteLength(env: mut runtime.Env, fp: u64): word.Value {
    info := RequireTypedArray(env, runtime.ThisArg(&*env, fp), "get %TypedArray%.prototype.byteLength called on incompatible receiver") else {
        return word.Exc
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, info.idx, info.kind)
    return LenWord(TypedArrayByteLength(&w))
}

// ECMA-262 23.2.3.4 get %TypedArray%.prototype.byteOffset (sec-get-%typedarray%.prototype.byteoffset)
/// The getter of `%TypedArray%.prototype.byteOffset` (returns `0` when detached or out of bounds).
export TypedArrayProtoByteOffset(env: mut runtime.Env, fp: u64): word.Value {
    info := RequireTypedArray(env, runtime.ThisArg(&*env, fp), "get %TypedArray%.prototype.byteOffset called on incompatible receiver") else {
        return word.Exc
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, info.idx, info.kind)
    if IsTypedArrayOutOfBounds(&w) {
        return word.BoxInt32(0)
    }
    return LenWord(w.byte_offset)
}

// ECMA-262 23.2.3.21 get %TypedArray%.prototype.length (sec-get-%typedarray%.prototype.length)
/// The getter of `%TypedArray%.prototype.length` (returns `0` when detached or out of bounds).
export TypedArrayProtoLength(env: mut runtime.Env, fp: u64): word.Value {
    info := RequireTypedArray(env, runtime.ThisArg(&*env, fp), "get %TypedArray%.prototype.length called on incompatible receiver") else {
        return word.Exc
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, info.idx, info.kind)
    if IsTypedArrayOutOfBounds(&w) {
        return word.BoxInt32(0)
    }
    return LenWord(TypedArrayLength(&w))
}

// ECMA-262 23.2.3.38 get %TypedArray%.prototype [ %Symbol.toStringTag% ] (sec-get-%typedarray%.prototype-%symbol.tostringtag%)
/// The getter of `%TypedArray%.prototype[Symbol.toStringTag]` (`undefined` if receiver is not a TypedArray).
export TypedArrayProtoToStringTag(env: mut runtime.Env, fp: u64): word.Value {
    kind := TypedArrayKindOf(&*env, runtime.ThisArg(&*env, fp)) else {
        return word.Undefined
    }
    return array.AtomString(env, SpecOf(kind).name)
}

// ---- at ----

AtIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.at called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Let relativeIndex be ? ToIntegerOrInfinity(index).
    rel := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 4-6. Compute k and check bounds.
    k := if rel >= 0.0 { rel } else { Cast[f64](len) + rel }
    if k < 0.0 || k >= Cast[f64](len) {
        return word.Undefined
    }
    // 7. Return ! Get(O, ! ToString(𝔽(k))).
    return ReadRootedElement(env, t, 0, Cast[u64](k))
}

// ECMA-262 23.2.3.1 %TypedArray%.prototype.at (sec-%typedarray%.prototype.at)
/// The native of `%TypedArray%.prototype.at(index)`.
export TypedArrayProtoAt(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, AtIn)
}

// ---- fill ----

// Amortize the store lookup and the first few short moves over at least a cache line of bytes.
const FillBulkMin: u64 = 64

// Double the initialized prefix until it spans a poll interval. Reuse that prefix in bounded chunks.
RepeatHeapElement(env: &runtime.Env, buf: u32, base: u64, width: u64, size: u64): word.Value {
    var done := width
    for done < size {
        step := MinU64(done, MinU64(size -% done, PollMask +% 1))
        if done +% step >= PollMask +% 1 && runtime.TermPending(env) {
            return word.Term
        }
        r := buffer.MoveArrayBufferBytes(env, buf, base +% done, base, step)
        if word.IsSentinel(r) {
            return r
        }
        done = done +% step
    }
    return word.True
}

FillIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.fill called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    kind := w0.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3-4. Convert value via ToBigInt or ToNumber.
    conv := ConvertArgValue(env, fp, 0, kind) else {
        return word.Exc
    }
    // 5-7. Convert start and end relative indices.
    k_start := RelativeArgAt(env, fp, 1, len, 0) else {
        return word.Exc
    }
    k_end := RelativeArgAt(env, fp, 2, len, len) else {
        return word.Exc
    }
    // 8-9. Re-validate TypedArray (valueOf on value/start/end may have detached or shrunk it).
    w := RevalidateTypedArray(env, t, 0, "TypedArray was detached or out of bounds during fill") else {
        return word.Exc
    }
    cur_len := TypedArrayLength(&w)
    final := if k_end < cur_len { k_end } else { cur_len }
    if k_start < final {
        if buffer.IsSharedArrayBufferCell(&*env, w.buf_idx) {
            res := SharedFillElements(&*env, w.buf_idx, w.byte_offset, k_start, final, kind, conv.num, conv.bi)
            if res == word.Term {
                return word.Term
            }
            return t.Load(&*env.vs, 0)
        }
        spec := SpecOf(kind)
        sr := OpenStoreRef(&*env, w.buf_idx) else {
            return runtime.InternalIn(env)
        }
        // Store one converted element, then repeat its exact representation, including -0 and NaNs.
        // The raw heap store is agent-local. External buffers retain their callback semantics.
        if sr.backing_kind == StoreKindHeap && final -% k_start >= FillBulkMin {
            base := w.byte_offset +% (k_start << spec.elem_shift)
            if !WriteTypedElementToStore(&*env, &sr, base, kind, conv.num, conv.bi) {
                return runtime.InternalIn(env)
            }
            result := RepeatHeapElement(&*env, w.buf_idx, base, spec.elem_size, (final -% k_start) << spec.elem_shift)
            if result == word.Term {
                return result
            }
            if word.IsSentinel(result) {
                return runtime.InternalIn(env)
            }
            return t.Load(&*env.vs, 0)
        }
        for k in k_start..final {
            if (k & PollMask) == PollMask && runtime.TermPending(&*env) {
                return word.Term
            }
            pos := w.byte_offset +% (k << spec.elem_shift)
            if !WriteTypedElementToStore(&*env, &sr, pos, kind, conv.num, conv.bi) {
                return runtime.InternalIn(env)
            }
        }
    }
    // 13. Return O.
    return t.Load(&*env.vs, 0)
}

// ECMA-262 23.2.3.9 %TypedArray%.prototype.fill (sec-%typedarray%.prototype.fill)
/// The native of `%TypedArray%.prototype.fill(value[, start[, end]])`.
export TypedArrayProtoFill(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, FillIn)
}

// ---- copyWithin & shared byte-move ----

/// Moves `byte_count` bytes inside `store_idx` from `src_off` to `dst_off` handling overlap and BI3 polling.
MoveSameStoreBytes(
    env: &runtime.Env,
    store_idx: u32,
    store_size: u64,
    dst_off: u64,
    src_off: u64,
    byte_count: u64,
): word.Value {
    if byte_count == 0 || dst_off == src_off {
        return word.True
    }
    if dst_off < src_off {
        for i in 0..byte_count {
            if (i & PollMask) == PollMask && runtime.TermPending(env) {
                return word.Term
            }
            b := buffer.ReadByte(env, store_idx, store_size, src_off +% i)
            if !buffer.WriteByte(env, store_idx, store_size, dst_off +% i, b) {
                return word.Exc
            }
        }
        return word.True
    }
    var i := byte_count
    for i > 0 {
        i = i -% 1
        if (i & PollMask) == PollMask && runtime.TermPending(env) {
            return word.Term
        }
        b := buffer.ReadByte(env, store_idx, store_size, src_off +% i)
        if !buffer.WriteByte(env, store_idx, store_size, dst_off +% i, b) {
            return word.Exc
        }
    }
    return word.True
}

MinU64(a: u64, b: u64): u64 {
    return if a < b { a } else { b }
}

CopyWithinIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.copyWithin called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3-8. Compute to, from, final.
    to := RelativeArgAt(env, fp, 0, len, 0) else {
        return word.Exc
    }
    from := RelativeArgAt(env, fp, 1, len, 0) else {
        return word.Exc
    }
    final := RelativeArgAt(env, fp, 2, len, len) else {
        return word.Exc
    }
    // 9. Let count be min(final - from, len - to).
    var count: u64 = if final > from && len > to { MinU64(final -% from, len -% to) } else { 0 }
    if count > 0 {
        // 10. Re-validate O after ToIntegerOrInfinity calls.
        w := RevalidateTypedArray(env, t, 0, "TypedArray was detached or out of bounds during copyWithin") else {
            return word.Exc
        }
        cur_len := TypedArrayLength(&w)
        if from >= cur_len || to >= cur_len {
            count = 0
        } else {
            count = MinU64(count, MinU64(cur_len -% from, cur_len -% to))
        }
        if count > 0 && from != to {
            spec := SpecOf(w.kind)
            dst_off := w.byte_offset +% (to << spec.elem_shift)
            src_off := w.byte_offset +% (from << spec.elem_shift)
            if buffer.IsSharedArrayBufferCell(&*env, w.buf_idx) {
                mv := SharedCopyByteOffsets(&*env, w.buf_idx, dst_off, src_off, count, spec.elem_shift)
                if mv == word.Term {
                    return word.Term
                }
            } else {
                mv := buffer.MoveArrayBufferBytes(&*env, w.buf_idx, dst_off, src_off, count << spec.elem_shift)
                if mv == word.Term {
                    return word.Term
                }
                if word.IsSentinel(mv) {
                    return runtime.InternalIn(env)
                }
            }
        }
    }
    // 11. Return O.
    return t.Load(&*env.vs, 0)
}

// ECMA-262 23.2.3.6 %TypedArray%.prototype.copyWithin (sec-%typedarray%.prototype.copywithin)
/// The native of `%TypedArray%.prototype.copyWithin(target, start[, end])`.
export TypedArrayProtoCopyWithin(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, CopyWithinIn)
}

// ---- reverse ----

// ECMA-262 23.2.3.25 %TypedArray%.prototype.reverse (sec-%typedarray%.prototype.reverse)
/// The native of `%TypedArray%.prototype.reverse()`.
export TypedArrayProtoReverse(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.reverse called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    if len <= 1 {
        return runtime.ThisArg(&*env, fp)
    }
    spec := SpecOf(w.kind)
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    half := len >> 1
    for lower in 0..half {
        if (lower & PollMask) == PollMask && runtime.TermPending(&*env) {
            return word.Term
        }
        upper := len -% 1 -% lower
        lo_pos := w.byte_offset +% (lower << spec.elem_shift)
        hi_pos := w.byte_offset +% (upper << spec.elem_shift)
        var ok := false
        if spec.elem_size == 1 {
            a := StoreReadByte(&*env, &sr, lo_pos)
            b := StoreReadByte(&*env, &sr, hi_pos)
            ok = StoreWriteByte(&*env, &sr, lo_pos, b) && StoreWriteByte(&*env, &sr, hi_pos, a)
        } else if spec.elem_size == 2 {
            a := StoreReadU16(&*env, &sr, lo_pos)
            b := StoreReadU16(&*env, &sr, hi_pos)
            ok = StoreWriteU16(&*env, &sr, lo_pos, b) && StoreWriteU16(&*env, &sr, hi_pos, a)
        } else if spec.elem_size == 4 {
            a := StoreReadU32(&*env, &sr, lo_pos)
            b := StoreReadU32(&*env, &sr, hi_pos)
            ok = StoreWriteU32(&*env, &sr, lo_pos, b) && StoreWriteU32(&*env, &sr, hi_pos, a)
        } else {
            a := StoreReadU64(&*env, &sr, lo_pos)
            b := StoreReadU64(&*env, &sr, hi_pos)
            ok = StoreWriteU64(&*env, &sr, lo_pos, b) && StoreWriteU64(&*env, &sr, hi_pos, a)
        }
        if !ok {
            return runtime.InternalIn(env)
        }
    }
    return runtime.ThisArg(&*env, fp)
}

// ---- set ----

// An integer conversion at equal width preserves the representation modulo 2^width.
// A negative Int8 must saturate when targeting Uint8Clamped, so it cannot take this path.
PreservesBits(src: TypedArrayKind, dst: TypedArrayKind): bool {
    if src == dst {
        return true
    }
    return match src {
        TypedArrayKind.Int8 { dst == TypedArrayKind.Uint8 }
        TypedArrayKind.Uint8 { dst == TypedArrayKind.Int8 || dst == TypedArrayKind.Uint8Clamped }
        TypedArrayKind.Uint8Clamped { dst == TypedArrayKind.Int8 || dst == TypedArrayKind.Uint8 }
        TypedArrayKind.Int16 { dst == TypedArrayKind.Uint16 }
        TypedArrayKind.Uint16 { dst == TypedArrayKind.Int16 }
        TypedArrayKind.Int32 { dst == TypedArrayKind.Uint32 }
        TypedArrayKind.Uint32 { dst == TypedArrayKind.Int32 }
        TypedArrayKind.BigInt64 { dst == TypedArrayKind.BigUint64 }
        TypedArrayKind.BigUint64 { dst == TypedArrayKind.BigInt64 }
        TypedArrayKind.Float16 | TypedArrayKind.Float32 | TypedArrayKind.Float64 { false }
    }
}

// ECMA-262 23.2.3.26.2 SetTypedArrayFromTypedArray (sec-settypedarrayfromtypedarray)
/// Copies elements from TypedArray `t[src_slot]` into `t[dst_slot]` starting at `target_off_f`.
SetTypedArrayFromTypedArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    dst_slot: u64,
    src_slot: u64,
    tmp_ctor_slot: u64,
    tmp_buf_slot: u64,
    tmp_proto_slot: u64,
    target_off_f: f64,
): word.Value {
    // 1-4. Validate target and source TypedArrays.
    dst_w0 := RevalidateTypedArray(env, t, dst_slot, "Target TypedArray is detached or out of bounds") else {
        return word.Exc
    }
    src_w0 := RevalidateTypedArray(env, t, src_slot, "Source TypedArray is detached or out of bounds") else {
        return word.Exc
    }
    dst_len := TypedArrayLength(&dst_w0)
    src_len := TypedArrayLength(&src_w0)
    // 10. If targetOffset = +inf or srcLength + targetOffset > targetLength, throw RangeError.
    if !math.IsFinite(target_off_f) || target_off_f > Cast[f64](dst_len) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray.prototype.set offset is out of bounds")
    }
    target_off := Cast[u64](target_off_f)
    if src_len > (dst_len -% target_off) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Source is too large for TypedArray.prototype.set")
    }
    // 16. If target.[[ContentType]] != source.[[ContentType]], throw TypeError.
    dst_spec := SpecOf(dst_w0.kind)
    src_spec := SpecOf(src_w0.kind)
    if dst_spec.is_bigint != src_spec.is_bigint {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot mix BigInt and other types in TypedArray.prototype.set")
    }
    if src_len == 0 {
        return word.Undefined
    }
    same_buf := AreSameUnderlyingBuffer(&*env, src_w0.buf_idx, dst_w0.buf_idx)
    dst_byte_off := dst_w0.byte_offset +% (target_off << dst_spec.elem_shift)
    if PreservesBits(src_w0.kind, dst_w0.kind) {
        byte_count := src_len << dst_spec.elem_shift
        if same_buf {
            if buffer.IsSharedArrayBufferCell(&*env, dst_w0.buf_idx) {
                mv := SharedCopyBetweenBuffers(&*env, dst_w0.buf_idx, dst_byte_off, src_w0.buf_idx, src_w0.byte_offset, src_len, dst_spec.elem_shift)
                if word.IsSentinel(mv) {
                    return mv
                }
                return word.Undefined
            }
            mv := buffer.MoveArrayBufferBytes(&*env, dst_w0.buf_idx, dst_byte_off, src_w0.byte_offset, byte_count)
            if mv == word.Term {
                return word.Term
            }
            if word.IsSentinel(mv) {
                return runtime.InternalIn(env)
            }
            return word.Undefined
        }
        cp := CopyTypedElements(&*env, dst_w0.buf_idx, dst_byte_off, src_w0.buf_idx, src_w0.byte_offset, src_len, dst_spec.elem_shift)
        if word.IsSentinel(cp) {
            return cp
        }
        return word.Undefined
    }
    // SetTypedArrayFromTypedArray: snapshot only when conversion writes can alter unread source bytes.
    src_bytes := src_len << src_spec.elem_shift
    dst_bytes := src_len << dst_spec.elem_shift
    if same_buf && src_w0.byte_offset < dst_byte_off +% dst_bytes && dst_byte_off < src_w0.byte_offset +% src_bytes {
        t.Store(mut *env.vs, tmp_ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
        scratch_ab := buffer.AllocateArrayBuffer(env, t, tmp_ctor_slot, tmp_buf_slot, tmp_proto_slot, src_bytes, false, 0)
        if word.IsSentinel(scratch_ab) {
            return scratch_ab
        }
        src_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, src_slot)), src_w0.kind)
        dst_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, dst_slot)), dst_w0.kind)
        scratch_idx := word.RefIndex(t.Load(&*env.vs, tmp_buf_slot))
        cp := CopyTypedElements(&*env, scratch_idx, 0, src_w.buf_idx, src_w.byte_offset, src_len, src_spec.elem_shift)
        if word.IsSentinel(cp) {
            return cp
        }
        src_sr := OpenStoreRef(&*env, scratch_idx) else {
            return runtime.InternalIn(env)
        }
        dst_sr := OpenStoreRef(&*env, dst_w.buf_idx) else {
            return runtime.InternalIn(env)
        }
        return ConvertCopyLoop(&*env, &src_sr, 0, src_w.kind, &dst_sr, dst_w.byte_offset +% (target_off << dst_spec.elem_shift), dst_w.kind, src_len)
    }
    src_sr := OpenStoreRef(&*env, src_w0.buf_idx) else {
        return runtime.InternalIn(env)
    }
    dst_sr := OpenStoreRef(&*env, dst_w0.buf_idx) else {
        return runtime.InternalIn(env)
    }
    return ConvertCopyLoop(&*env, &src_sr, src_w0.byte_offset, src_w0.kind, &dst_sr, dst_w0.byte_offset +% (target_off << dst_spec.elem_shift), dst_w0.kind, src_len)
}

/// Forward element-wise conversion. Only slice permits overlapping ranges (`src_kind.is_bigint == dst_kind.is_bigint`).
ConvertCopyLoop(
    env: &runtime.Env,
    src_sr: &StoreRef,
    src_byte_off: u64,
    src_kind: TypedArrayKind,
    dst_sr: &StoreRef,
    dst_byte_off: u64,
    dst_kind: TypedArrayKind,
    count: u64,
): word.Value {
    src_spec := SpecOf(src_kind)
    dst_spec := SpecOf(dst_kind)
    for k in 0..count {
        if (k & PollMask) == PollMask && runtime.TermPending(env) {
            return word.Term
        }
        spos := src_byte_off +% (k << src_spec.elem_shift)
        dpos := dst_byte_off +% (k << dst_spec.elem_shift)
        if dst_spec.is_bigint {
            raw64 := StoreReadU64(env, src_sr, spos)
            if !StoreWriteU64(env, dst_sr, dpos, raw64) {
                return word.Exc
            }
        } else {
            num := ReadNumberElementFromStore(env, src_sr, spos, src_kind)
            if !WriteTypedElementToStore(env, dst_sr, dpos, dst_kind, num, 0) {
                return word.Exc
            }
        }
    }
    return word.Undefined
}

// ECMA-262 23.2.3.26.1 SetTypedArrayFromArrayLike (sec-settypedarrayfromarraylike)
/// Copies elements from array-like `t[src_slot]` into `t[dst_slot]` starting at `target_off_f`.
SetTypedArrayFromArrayLike(
    env: mut runtime.Env,
    t: &runtime.Temps,
    dst_slot: u64,
    src_slot: u64,
    target_off_f: f64,
): word.Value {
    dst_w0 := RevalidateTypedArray(env, t, dst_slot, "Target TypedArray is detached or out of bounds") else {
        return word.Exc
    }
    dst_len := TypedArrayLength(&dst_w0)
    // 5-6. Let src be ? ToObject(source). Let srcLength be ? LengthOfArrayLike(src).
    src_obj := runtime.ToObject(env, t.Load(&*env.vs, src_slot))
    if word.IsSentinel(src_obj) {
        return src_obj
    }
    t.Store(mut *env.vs, src_slot, src_obj)
    src_len := array.LengthOf(env, t.Load(&*env.vs, src_slot)) else {
        return word.Exc
    }
    // 7-8. Bounds check against targetLength.
    if !math.IsFinite(target_off_f) || target_off_f > Cast[f64](dst_len) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray.prototype.set offset is out of bounds")
    }
    target_off := Cast[u64](target_off_f)
    if src_len > (dst_len -% target_off) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Source is too large for TypedArray.prototype.set")
    }
    copied := CopyArrayLike(env, t, dst_slot, src_slot, target_off, src_len)
    return if word.IsSentinel(copied) { copied } else { word.Undefined }
}

// Constructors, from and set share the same read, convert and write order.
CopyArrayLike(
    env: mut runtime.Env, t: &runtime.Temps, dst_slot: u64, src_slot: u64, target_off: u64, src_len: u64,
): word.Value {
    if result := CopyDenseNumbers(env, t, dst_slot, src_slot, target_off, src_len) {
        return if word.IsSentinel(result) { result } else { t.Load(&*env.vs, dst_slot) }
    }
    // 8. TypedArraySetElement converts every source value, even when a getter or conversion
    // detached the target or made it out of bounds. A later resize may restore the view.
    for k in 0..src_len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        kv := array.GetIndex(env, t.Load(&*env.vs, src_slot), k)
        if word.IsSentinel(kv) {
            return kv
        }
        if !TypedArraySetElement(env, t, dst_slot, target_off +% k, kv) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, dst_slot)
}

SetIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Require TypedArray target.
    _ = RequireTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.set called on incompatible receiver") else {
        return word.Exc
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-4. Let targetOffset be ? ToIntegerOrInfinity(offset). If targetOffset < 0, throw RangeError.
    target_off_f := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    if target_off_f < 0.0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray.prototype.set offset must be non-negative")
    }
    // 5-6. Dispatch TypedArray vs ArrayLike source.
    if IsTypedArrayObj(&*env, t.Load(&*env.vs, 1)) {
        return SetTypedArrayFromTypedArray(env, t, 0, 1, 2, 3, 4, target_off_f)
    }
    return SetTypedArrayFromArrayLike(env, t, 0, 1, target_off_f)
}

// ECMA-262 23.2.3.26 %TypedArray%.prototype.set (sec-%typedarray%.prototype.set)
/// The native of `%TypedArray%.prototype.set(source[, offset])`.
export TypedArrayProtoSet(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, SetIn)
}

// ---- subarray ----

SubarrayKindAndLen(env: mut runtime.Env, t: &runtime.Temps, slot: u64, msg: str): ?(kind: TypedArrayKind, src_len: u64) {
    info := RequireTypedArray(env, t.Load(&*env.vs, slot), msg) else {
        return none
    }
    w0 := MakeTypedArrayWithBufferWitnessRecord(&*env, info.idx, info.kind)
    src_len := if IsTypedArrayOutOfBounds(&w0) { u64(0) } else { TypedArrayLength(&w0) }
    return some((kind: info.kind, src_len: src_len))
}

SubarrayIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-5. RequireInternalSlot(O, [[TypedArrayName]]) and read witness record (OOB -> srcLength = 0).
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    head := SubarrayKindAndLen(env, t, 0, "%TypedArray%.prototype.subarray called on incompatible receiver") else {
        return word.Exc
    }
    kind := head.kind
    src_len := head.src_len
    spec := SpecOf(kind)
    // 6-11. Relative start and end.
    begin_idx := RelativeArgAt(env, fp, 0, src_len, 0) else {
        return word.Exc
    }
    end_idx := RelativeArgAt(env, fp, 1, src_len, src_len) else {
        return word.Exc
    }
    new_len := if end_idx > begin_idx { end_idx -% begin_idx } else { 0 }
    // 13-16. Compute beginByteOffset and invoke TypedArraySpeciesCreate.
    ta_idx := word.RefIndex(t.Load(&*env.vs, 0))
    src_byte_off := TypedArrayByteOffsetOf(&*env, ta_idx)
    begin_byte_off := src_byte_off +% (begin_idx << spec.elem_shift)
    buf_val := TypedArrayBufferOf(&*env, ta_idx)
    is_auto := TypedArrayRawArrayLengthOf(&*env, ta_idx) == AutoLength
    if is_auto && word.IsUndefined(runtime.Arg(&*env, fp, 1)) {
        args: [2]word.Value = [buf_val, LenWord(begin_byte_off)]
        return TypedArraySpeciesCreate(env, t, 0, 1, 2, 3, kind, &args)
    }
    args: [3]word.Value = [buf_val, LenWord(begin_byte_off), LenWord(new_len)]
    return TypedArraySpeciesCreate(env, t, 0, 1, 2, 3, kind, &args)
}

// ECMA-262 23.2.3.30 %TypedArray%.prototype.subarray (sec-%typedarray%.prototype.subarray)
/// The native of `%TypedArray%.prototype.subarray(start, end)`.
export TypedArrayProtoSubarray(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, SubarrayIn)
}

// ---- slice ----

SliceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.slice called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    src_kind := w0.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3-8. Relative start and end.
    k := RelativeArgAt(env, fp, 0, len, 0) else {
        return word.Exc
    }
    final := RelativeArgAt(env, fp, 1, len, len) else {
        return word.Exc
    }
    count := if final > k { final -% k } else { 0 }
    // 9. Let A be ? TypedArraySpeciesCreate(O, « 𝔽(count) »).
    args: [1]word.Value = [LenWord(count)]
    if word.IsSentinel(TypedArraySpeciesCreate(env, t, 0, 1, 2, 3, src_kind, &args)) {
        return word.Exc
    }
    if count > 0 {
        // 10.a-c. Re-validate O after species constructor (may have detached or shrunk O).
        src_w := RevalidateTypedArray(env, t, 0, "Source TypedArray was detached or out of bounds during slice") else {
            return word.Exc
        }
        cur_len := TypedArrayLength(&src_w)
        actual_count := if k >= cur_len { 0 } else { MinU64(count, cur_len -% k) }
        if actual_count > 0 {
            dst_w := RevalidateTypedArray(env, t, 2, "Target TypedArray is detached or out of bounds") else {
                return word.Exc
            }
            src_w1 := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), src_kind)
            src_spec := SpecOf(src_kind)
            same_buf := AreSameUnderlyingBuffer(&*env, dst_w.buf_idx, src_w1.buf_idx)
            src_off := src_w1.byte_offset +% (k << src_spec.elem_shift)
            if dst_w.kind == src_kind && !same_buf {
                cp := CopyTypedElements(&*env, dst_w.buf_idx, dst_w.byte_offset, src_w1.buf_idx, src_off, actual_count, src_spec.elem_shift)
                if word.IsSentinel(cp) {
                    return cp
                }
            } else {
                src_sr := OpenStoreRef(&*env, src_w1.buf_idx) else {
                    return runtime.InternalIn(env)
                }
                dst_sr := OpenStoreRef(&*env, dst_w.buf_idx) else {
                    return runtime.InternalIn(env)
                }
                // ECMA-262 23.2.3.27 step 8: a species constructor may return an overlapping
                // view. Each read observes earlier writes. Same-kind copies preserve every byte.
                if dst_w.kind == src_kind {
                    total := actual_count << src_spec.elem_shift
                    for i in 0..total {
                        if (i & PollMask) == PollMask && runtime.TermPending(&*env) {
                            return word.Term
                        }
                        byte := StoreReadByte(&*env, &src_sr, src_off +% i)
                        if !StoreWriteByte(&*env, &dst_sr, dst_w.byte_offset +% i, byte) {
                            return runtime.InternalIn(env)
                        }
                    }
                } else {
                    res := ConvertCopyLoop(&*env, &src_sr, src_off, src_kind, &dst_sr, dst_w.byte_offset, dst_w.kind, actual_count)
                    if word.IsSentinel(res) {
                        return res
                    }
                }
            }
        }
    }
    return t.Load(&*env.vs, 2)
}

// ECMA-262 23.2.3.27 %TypedArray%.prototype.slice (sec-%typedarray%.prototype.slice)
/// The native of `%TypedArray%.prototype.slice(start, end)`.
export TypedArrayProtoSlice(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, SliceIn)
}

// ---- with ----

WithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.with called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    kind := w0.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3-4. Convert index and value.
    rel := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    actual_f := if rel >= 0.0 { rel } else { Cast[f64](len) + rel }
    conv := ConvertArgValue(env, fp, 1, kind) else {
        return word.Exc
    }
    // 8. Re-check IsValidIntegerIndex after conversions.
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), kind)
    if IsTypedArrayOutOfBounds(&w) || actual_f < 0.0 || actual_f >= Cast[f64](TypedArrayLength(&w)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid index for TypedArray.prototype.with")
    }
    actual_idx := Cast[u64](actual_f)
    // 9. Let A be ? TypedArrayCreateSameType(O, « 𝔽(len) »).
    created := TypedArrayCreateSameType(env, t, 1, 2, 3, 4, kind, len)
    if word.IsSentinel(created) {
        return created
    }
    src_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), kind)
    dst_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 1)), kind)
    spec := SpecOf(kind)
    // 10-11. The result keeps the original length. Coercion may have shortened
    // a tracking view, so only the still-readable prefix can be copied as bytes.
    readable := MinU64(len, TypedArrayLength(&src_w))
    cp := CopyTypedElements(&*env, dst_w.buf_idx, dst_w.byte_offset, src_w.buf_idx, src_w.byte_offset, readable, spec.elem_shift)
    if word.IsSentinel(cp) {
        return cp
    }
    if actual_idx < len {
        dst_sr := OpenStoreRef(&*env, dst_w.buf_idx) else {
            return runtime.InternalIn(env)
        }
        if !WriteTypedElementToStore(&*env, &dst_sr, dst_w.byte_offset +% (actual_idx << spec.elem_shift), kind, conv.num, conv.bi) {
            return runtime.InternalIn(env)
        }
    }
    // The replacement passed IsValidIntegerIndex above and cannot fall in
    // the missing suffix. Get on those indices yields undefined. The target
    // converts it to zero, NaN or a TypeError according to its element kind.
    for k in readable..len {
        if (k & PollMask) == PollMask && runtime.TermPending(&*env) {
            return word.Term
        }
        if !TypedArraySetElement(env, t, 1, k, word.Undefined) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 1)
}

// ECMA-262 23.2.3.36 %TypedArray%.prototype.with (sec-%typedarray%.prototype.with)
/// The native of `%TypedArray%.prototype.with(index, value)`.
export TypedArrayProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, WithIn)
}

// ---- toReversed ----

ToReversedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.toReversed called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    kind := w0.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Let A be ? TypedArrayCreateSameType(O, « 𝔽(len) »).
    if word.IsSentinel(TypedArrayCreateSameType(env, t, 1, 2, 3, 4, kind, len)) {
        return word.Exc
    }
    if len == 0 {
        return t.Load(&*env.vs, 1)
    }
    src_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), kind)
    dst_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 1)), kind)
    src_sr := OpenStoreRef(&*env, src_w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    dst_sr := OpenStoreRef(&*env, dst_w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    spec := SpecOf(kind)
    for k in 0..len {
        if (k & PollMask) == PollMask && runtime.TermPending(&*env) {
            return word.Term
        }
        src_pos := src_w.byte_offset +% ((len -% 1 -% k) << spec.elem_shift)
        dst_pos := dst_w.byte_offset +% (k << spec.elem_shift)
        var ok := false
        if spec.elem_size == 1 {
            ok = StoreWriteByte(&*env, &dst_sr, dst_pos, StoreReadByte(&*env, &src_sr, src_pos))
        } else if spec.elem_size == 2 {
            ok = StoreWriteU16(&*env, &dst_sr, dst_pos, StoreReadU16(&*env, &src_sr, src_pos))
        } else if spec.elem_size == 4 {
            ok = StoreWriteU32(&*env, &dst_sr, dst_pos, StoreReadU32(&*env, &src_sr, src_pos))
        } else {
            ok = StoreWriteU64(&*env, &dst_sr, dst_pos, StoreReadU64(&*env, &src_sr, src_pos))
        }
        if !ok {
            return runtime.InternalIn(env)
        }
    }
    return t.Load(&*env.vs, 1)
}

// ECMA-262 23.2.3.32 %TypedArray%.prototype.toReversed (sec-%typedarray%.prototype.toreversed)
/// The native of `%TypedArray%.prototype.toReversed()`.
export TypedArrayProtoToReversed(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 5, ToReversedIn)
}
