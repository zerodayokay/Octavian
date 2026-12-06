// Why: Implements `%ArrayBuffer.prototype%` getters (`byteLength`, `detached`, `maxByteLength`, `resizable`) and methods (`resize`, `slice`, `transfer`, `transferToFixedLength`).
// What: `ArrayBufferProtoByteLength`, `ArrayBufferProtoDetached`, `ArrayBufferProtoMaxByteLength`, `ArrayBufferProtoResizable`, `ArrayBufferProtoResize`, `ArrayBufferProtoSlice`, `ArrayBufferCopyAndDetach`, `ArrayBufferProtoTransfer`, `ArrayBufferProtoTransferToFixedLength`.
// How: Enforces `[[ArrayBufferData]]` non-shared receiver checks, revalidates detachment after `ToIndex`/species-constructor side effects, and resizes or detaches stores while preserving byte contents.

import oct_heap.word
import oct_object.realm
import oct_object.value
import runtime

/// Converts `len` (`u64`) to a JS Number word (`Int32` when in `[0, 2^31 - 1]`, else `Double`).
LenWord(n: u64): word.Value {
    return value.FromNumber(Cast[f64](n))
}

/// Converts `arg` to a clamped slice boundary in `[0, len]` via `ToIntegerOrInfinity`.
RelativeIndex(env: mut runtime.Env, arg: word.Value, len: u64, default_val: u64): ?u64 {
    if word.IsUndefined(arg) {
        return some(default_val)
    }
    rel := runtime.ToIntegerOrInfinity(env, arg) else {
        return none
    }
    f_len := Cast[f64](len)
    if rel < 0.0 {
        if rel <= -f_len {
            return some(0)
        }
        return some(Cast[u64](f_len + rel))
    }
    if rel >= f_len {
        return some(len)
    }
    return some(Cast[u64](rel))
}

// ECMA-262 25.1.6.1 get ArrayBuffer.prototype.byteLength (sec-get-arraybuffer.prototype.bytelength)
/// The getter of `ArrayBuffer.prototype.byteLength`.
export ArrayBufferProtoByteLength(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Let O be this; RequireInternalSlot(O, [[ArrayBufferData]]).
    buf_idx := RequireArrayBuffer(env, runtime.ThisArg(&*env, fp), "get ArrayBuffer.prototype.byteLength called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If IsDetachedBuffer(O) is true, return +0. 4. Return 𝔽(O.[[ArrayBufferByteLength]]).
    return LenWord(ArrayBufferByteLength(&*env, buf_idx))
}

// ECMA-262 25.1.6.3 get ArrayBuffer.prototype.detached (sec-get-arraybuffer.prototype.detached)
/// The getter of `ArrayBuffer.prototype.detached`.
export ArrayBufferProtoDetached(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Let O be this; RequireInternalSlot(O, [[ArrayBufferData]]).
    buf_idx := RequireArrayBuffer(env, runtime.ThisArg(&*env, fp), "get ArrayBuffer.prototype.detached called on incompatible receiver") else {
        return word.Exc
    }
    // 3. Return IsDetachedBuffer(O).
    return word.BoxBool(IsDetachedBuffer(&*env, buf_idx))
}

// ECMA-262 25.1.6.4 get ArrayBuffer.prototype.maxByteLength (sec-get-arraybuffer.prototype.maxbytelength)
/// The getter of `ArrayBuffer.prototype.maxByteLength`.
export ArrayBufferProtoMaxByteLength(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Let O be this; RequireInternalSlot(O, [[ArrayBufferData]]).
    buf_idx := RequireArrayBuffer(env, runtime.ThisArg(&*env, fp), "get ArrayBuffer.prototype.maxByteLength called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If IsDetachedBuffer(O) is true, return +0.
    meta := ReadBufferMeta(&*env, buf_idx)
    if MetaDetached(meta) {
        return word.BoxInt32(0)
    }
    // 4-5. Return [[ArrayBufferByteLength]] if fixed, else [[ArrayBufferMaxByteLength]].
    if !MetaResizable(meta) {
        return LenWord(MetaByteLen(meta))
    }
    return LenWord(MetaMaxByteLen(meta))
}

// ECMA-262 25.1.6.5 get ArrayBuffer.prototype.resizable (sec-get-arraybuffer.prototype.resizable)
/// The getter of `ArrayBuffer.prototype.resizable`.
export ArrayBufferProtoResizable(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Let O be this; RequireInternalSlot(O, [[ArrayBufferData]]).
    buf_idx := RequireArrayBuffer(env, runtime.ThisArg(&*env, fp), "get ArrayBuffer.prototype.resizable called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If IsFixedLengthArrayBuffer(O) is true, return false; return true.
    return word.BoxBool(!IsFixedLengthArrayBuffer(&*env, buf_idx))
}

ResizeBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Let O be this; RequireInternalSlot(O, [[ArrayBufferMaxByteLength]]).
    this := runtime.ThisArg(&*env, fp)
    if !IsArrayBufferObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer.prototype.resize called on incompatible receiver")
    }
    if IsFixedLengthArrayBuffer(&*env, word.RefIndex(this)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer is not resizable")
    }
    t.Store(mut *env.vs, 0, this)
    // 3. Let newByteLength be ? ToIndex(newLength).
    new_len := ToIndexU64(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 4. If IsDetachedBuffer(O) is true, throw TypeError (reloading O after ToIndex).
    buf_idx := word.RefIndex(t.Load(&*env.vs, 0))
    meta := ReadBufferMeta(&*env, buf_idx)
    if MetaDetached(meta) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot resize a detached ArrayBuffer")
    }
    // 5. If newByteLength > O.[[ArrayBufferMaxByteLength]], throw RangeError.
    if new_len > MetaMaxByteLen(meta) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer resize length exceeds maxByteLength")
    }
    // 6-8. Resize in place.
    if !ResizeBufferInPlace(env, buf_idx, new_len) {
        return runtime.InternalIn(env)
    }
    // 9. Return undefined.
    return word.Undefined
}

// ECMA-262 25.1.6.6 ArrayBuffer.prototype.resize (sec-arraybuffer.prototype.resize)
/// The native of `ArrayBuffer.prototype.resize(newLength)`.
export ArrayBufferProtoResize(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, ResizeBody)
}

// ECMA-262 7.3.22 SpeciesConstructor (sec-speciesconstructor)
/// Resolves `SpeciesConstructor(O, %ArrayBuffer%)` into `t[ctor_slot]`.
BufferSpecies(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, ctor_slot: u64): bool {
    c := runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), env.names.constructor)
    if word.IsSentinel(c) {
        return false
    }
    if word.IsUndefined(c) {
        t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
        return true
    }
    if !word.IsObject(c) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer constructor property is not an object")
        return false
    }
    t.Store(mut *env.vs, ctor_slot, c)
    if env.names.species != 0 {
        s := runtime.GenericGetKeyed(env, t.Load(&*env.vs, ctor_slot), word.EncodeSymbolUnchecked(env.names.species))
        if word.IsSentinel(s) {
            return false
        }
        if word.IsUndefinedOrNull(s) {
            t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
            return true
        }
        t.Store(mut *env.vs, ctor_slot, s)
    }
    if !runtime.IsConstructor(env, t.Load(&*env.vs, ctor_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer species is not a constructor")
        return false
    }
    return true
}

SliceBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-3. Require ArrayBuffer receiver and check detached.
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    buf_idx := RequireArrayBuffer(env, t.Load(&*env.vs, 0), "ArrayBuffer.prototype.slice called on incompatible receiver") else {
        return word.Exc
    }
    if IsDetachedBuffer(&*env, buf_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot slice a detached ArrayBuffer")
    }
    // 4. Let len be O.[[ArrayBufferByteLength]].
    buf_word := t.Load(&*env.vs, 0)
    len := ArrayBufferByteLength(&*env, word.RefIndex(buf_word))
    // 5-6. Let first be clamped relative start.
    start_arg := runtime.Arg(&*env, fp, 0)
    first := RelativeIndex(env, start_arg, len, 0) else {
        return word.Exc
    }
    // 7-8. Let final be clamped relative end (default len).
    end_arg := runtime.Arg(&*env, fp, 1)
    final := RelativeIndex(env, end_arg, len, len) else {
        return word.Exc
    }
    // 9. Let newLen be max(final - first, 0).
    new_len: u64 = if final > first { final -% first } else { 0 }
    // 10. Let ctor be ? SpeciesConstructor(O, %ArrayBuffer%).
    if !BufferSpecies(env, t, 0, 1) {
        return word.Exc
    }
    // 11. Let new be ? Construct(ctor, « 𝔽(newLen) »).
    if t.Load(&*env.vs, 1) == env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer) {
        ab := AllocateArrayBuffer(env, t, 1, 2, 3, new_len, false, 0)
        if word.IsSentinel(ab) {
            return ab
        }
    } else {
        ctor := t.Load(&*env.vs, 1)
        args: [1]word.Value = [LenWord(new_len)]
        nb := runtime.Construct(env, ctor, args[..], ctor)
        if word.IsSentinel(nb) {
            return nb
        }
        t.Store(mut *env.vs, 2, nb)
    }
    // 12-15. Validate `new`: ArrayBuffer, non-detached, not SameValue(new, O), byteLength >= newLen.
    new_val := t.Load(&*env.vs, 2)
    if !IsArrayBufferObj(&*env, new_val) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor did not return an ArrayBuffer")
    }
    if IsDetachedBuffer(&*env, word.RefIndex(new_val)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor returned a detached ArrayBuffer")
    }
    if new_val == t.Load(&*env.vs, 0) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor returned the same ArrayBuffer")
    }
    if ArrayBufferByteLength(&*env, word.RefIndex(new_val)) < new_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor returned an ArrayBuffer that is too small")
    }
    // 16-21. Re-check O is not detached, clamp count against current length, and copy bytes.
    src_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if IsDetachedBuffer(&*env, src_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer was detached during slice")
    }
    cur_len := ArrayBufferByteLength(&*env, src_idx)
    if first < cur_len && new_len > 0 {
        avail := cur_len -% first
        count := if new_len < avail { new_len } else { avail }
        cp := CopyBufferBytes(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 0, src_idx, first, count)
        if word.IsSentinel(cp) {
            return cp
        }
    }
    // 22. Return new.
    return t.Load(&*env.vs, 2)
}

// ECMA-262 25.1.6.7 ArrayBuffer.prototype.slice (sec-arraybuffer.prototype.slice)
/// The native of `ArrayBuffer.prototype.slice(start, end)`.
export ArrayBufferProtoSlice(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, SliceBody)
}

// ECMA-262 25.1.3.3 ArrayBufferCopyAndDetach (sec-arraybuffercopyanddetach)
/// Copies `t[buf_slot]` into a new ArrayBuffer of `new_length` (preserving resizability iff `preserve_resizability`)
/// and detaches the original.
export ArrayBufferCopyAndDetach(
    env: mut runtime.Env,
    t: &runtime.Temps,
    buf_slot: u64,
    ctor_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    new_len_arg: word.Value,
    preserve_resizability: bool,
): word.Value {
    // 1-2. RequireInternalSlot(arrayBuffer, [[ArrayBufferData]]).
    if !IsArrayBufferObj(&*env, t.Load(&*env.vs, buf_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer transfer method called on incompatible receiver")
    }
    // 3-4. If newLength is undefined, let newByteLength be arrayBuffer.[[ArrayBufferByteLength]]; else ? ToIndex(newLength).
    var new_byte_len: u64 = 0
    if word.IsUndefined(new_len_arg) {
        new_byte_len = ArrayBufferByteLength(&*env, word.RefIndex(t.Load(&*env.vs, buf_slot)))
    } else {
        new_byte_len = ToIndexU64(env, new_len_arg) else {
            return word.Exc
        }
    }
    // 5. If IsDetachedBuffer(arrayBuffer) is true, throw TypeError (reloading after ToIndex).
    src_idx := word.RefIndex(t.Load(&*env.vs, buf_slot))
    meta := ReadBufferMeta(&*env, src_idx)
    if MetaDetached(meta) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot transfer a detached ArrayBuffer")
    }
    // 6. Determine newMaxByteLength if preserve_resizability and resizable.
    has_max := preserve_resizability && MetaResizable(meta)
    max_len := if has_max { MetaMaxByteLen(meta) } else { 0 }
    // 7-8. Allocate newBuffer via %ArrayBuffer% (validates newByteLength <= newMaxByteLength before detaching).
    t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    nb := AllocateArrayBuffer(env, t, ctor_slot, out_slot, proto_slot, new_byte_len, has_max, max_len)
    if word.IsSentinel(nb) {
        return nb
    }
    // 9-12. Copy min(newByteLength, arrayBuffer.[[ArrayBufferByteLength]]) bytes.
    src_cur := word.RefIndex(t.Load(&*env.vs, buf_slot))
    old_len := ArrayBufferByteLength(&*env, src_cur)
    copy_len := if new_byte_len < old_len { new_byte_len } else { old_len }
    if copy_len > 0 {
        cp := CopyBufferBytes(&*env, word.RefIndex(t.Load(&*env.vs, out_slot)), 0, src_cur, 0, copy_len)
        if word.IsSentinel(cp) {
            return cp
        }
    }
    // 13. Perform ! DetachArrayBuffer(arrayBuffer).
    if !DetachArrayBuffer(env, word.RefIndex(t.Load(&*env.vs, buf_slot))) {
        return runtime.InternalIn(env)
    }
    // 14. Return newBuffer.
    return t.Load(&*env.vs, out_slot)
}

TransferBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, preserve: bool): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return ArrayBufferCopyAndDetach(env, t, 0, 1, 2, 3, runtime.Arg(&*env, fp, 0), preserve)
}

TransferKeepBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return TransferBody(env, fp, t, true)
}

TransferFixedBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return TransferBody(env, fp, t, false)
}

// ECMA-262 25.1.6.8 ArrayBuffer.prototype.transfer (sec-arraybuffer.prototype.transfer)
/// The native of `ArrayBuffer.prototype.transfer([newLength])`.
export ArrayBufferProtoTransfer(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 4, TransferKeepBody)
}

// ECMA-262 25.1.6.9 ArrayBuffer.prototype.transferToFixedLength (sec-arraybuffer.prototype.transfertofixedlength)
/// The native of `ArrayBuffer.prototype.transferToFixedLength([newLength])`.
export ArrayBufferProtoTransferToFixedLength(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 4, TransferFixedBody)
}
