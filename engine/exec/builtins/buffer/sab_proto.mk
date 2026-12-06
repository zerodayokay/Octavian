// Why: Implements `%SharedArrayBuffer.prototype%` getters (`byteLength`, `growable`, `maxByteLength`) and methods (`grow`, `slice`).
// What: `SharedArrayBufferProtoByteLength`, `SharedArrayBufferProtoGrowable`, `SharedArrayBufferProtoMaxByteLength`, `SharedArrayBufferProtoGrow`, `SharedArrayBufferProtoSlice`.
// How: Reads and updates growable shared byte lengths with `SeqCst` semantics, forbids shrinking, and copies sliced bytes via `CopyBufferBytes` after species validation.

import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.value
import oct_platform.vm
import runtime

SabLenWord(n: u64): word.Value {
    return value.FromNumber(Cast[f64](n))
}

// ECMA-262 25.2.5.1 get SharedArrayBuffer.prototype.byteLength (sec-get-sharedarraybuffer.prototype.bytelength)
/// The getter of `SharedArrayBuffer.prototype.byteLength` (SeqCst length load).
export SharedArrayBufferProtoByteLength(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Let O be this; Perform ? RequireInternalSlot(O, [[ArrayBufferData]]) and ensure IsSharedArrayBuffer(O).
    sab_idx := RequireSharedArrayBuffer(env, runtime.ThisArg(&*env, fp), "get SharedArrayBuffer.prototype.byteLength called on incompatible receiver") else {
        return word.Exc
    }
    // 3. Let length be O.[[ArrayBufferByteLength]] (SeqCst read on shared backing store).
    return SabLenWord(SharedBufferByteLength(&*env, sab_idx))
}

// ECMA-262 25.2.5.4 get SharedArrayBuffer.prototype.growable (sec-get-sharedarraybuffer.prototype.growable)
/// The getter of `SharedArrayBuffer.prototype.growable`.
export SharedArrayBufferProtoGrowable(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. RequireInternalSlot + IsSharedArrayBuffer check.
    sab_idx := RequireSharedArrayBuffer(env, runtime.ThisArg(&*env, fp), "get SharedArrayBuffer.prototype.growable called on incompatible receiver") else {
        return word.Exc
    }
    // 3. Return true iff [[ArrayBufferMaxByteLength]] is present (StoreFlagResizable).
    return word.BoxBool(IsGrowableSharedArrayBuffer(&*env, sab_idx))
}

// ECMA-262 25.2.5.5 get SharedArrayBuffer.prototype.maxByteLength (sec-get-sharedarraybuffer.prototype.maxbytelength)
/// The getter of `SharedArrayBuffer.prototype.maxByteLength`.
export SharedArrayBufferProtoMaxByteLength(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. RequireInternalSlot + IsSharedArrayBuffer check.
    sab_idx := RequireSharedArrayBuffer(env, runtime.ThisArg(&*env, fp), "get SharedArrayBuffer.prototype.maxByteLength called on incompatible receiver") else {
        return word.Exc
    }
    // 3-4. Fixed-length returns [[ArrayBufferByteLength]]; growable returns [[ArrayBufferMaxByteLength]].
    if !IsGrowableSharedArrayBuffer(&*env, sab_idx) {
        return SabLenWord(SharedBufferByteLength(&*env, sab_idx))
    }
    return SabLenWord(SharedBufferMaxByteLength(&*env, sab_idx))
}

SabGrowBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Let O be this; Perform ? RequireInternalSlot(O, [[ArrayBufferMaxByteLength]]) and IsSharedArrayBuffer(O).
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    sab_idx0 := RequireSharedArrayBuffer(env, t.Load(&*env.vs, 0), "SharedArrayBuffer.prototype.grow called on incompatible receiver") else {
        return word.Exc
    }
    if !IsGrowableSharedArrayBuffer(&*env, sab_idx0) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArrayBuffer is not growable")
    }
    // 3. Let newByteLength be ? ToIndex(newLength).
    new_len := ToIndexU64(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 4-6. Reload O, read current SeqCst byteLength & maxByteLength, check bounds (never shrinks, never past max).
    sab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    cur_len := SharedBufferByteLength(&*env, sab_idx)
    max_len := SharedBufferMaxByteLength(&*env, sab_idx)
    if new_len < cur_len || new_len > max_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer grow length out of range")
    }
    // 7-11. Grow shared backing store (SeqCst byteLength update inside Stores.Resize).
    store_idx := SharedBufferStoreIdx(&*env, sab_idx)
    env.realm.ResizeSharedStore(env.s.c, env.s.tbl, store_idx, new_len) else err {
        match err {
            vm.Unsupported {
                return runtime.InternalIn(env)
            }
            _ {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "SharedArrayBuffer grow failed")
            }
        }
    }
    // 12. Return undefined.
    return word.Undefined
}

// ECMA-262 25.2.5.3 SharedArrayBuffer.prototype.grow (sec-sharedarraybuffer.prototype.grow)
/// The native of `SharedArrayBuffer.prototype.grow(newLength)`.
export SharedArrayBufferProtoGrow(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, SabGrowBody)
}

/// Resolves `SpeciesConstructor(O, %SharedArrayBuffer%)` into `t[ctor_slot]`.
SabSpecies(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, ctor_slot: u64): word.Value {
    c := runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), env.names.constructor)
    if word.IsSentinel(c) {
        return c
    }
    if word.IsUndefined(c) {
        t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
        return word.True
    }
    if !word.IsObject(c) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArrayBuffer constructor property is not an object")
    }
    t.Store(mut *env.vs, ctor_slot, c)
    if env.names.species != 0 {
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.species))
        s := runtime.GetProperty(env, word.RefIndex(c), key, c)
        if word.IsSentinel(s) {
            return s
        }
        if word.IsUndefinedOrNull(s) {
            t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
            return word.True
        }
        t.Store(mut *env.vs, ctor_slot, s)
    }
    if !runtime.IsConstructor(env, t.Load(&*env.vs, ctor_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArrayBuffer species is not a constructor")
    }
    return word.True
}

SabSliceBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Require SharedArrayBuffer receiver.
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    sab_idx0 := RequireSharedArrayBuffer(env, t.Load(&*env.vs, 0), "SharedArrayBuffer.prototype.slice called on incompatible receiver") else {
        return word.Exc
    }
    // 3. Let len be O.[[ArrayBufferByteLength]] (SeqCst).
    len := SharedBufferByteLength(&*env, sab_idx0)
    // 4-5. Let first be clamped relative start.
    start_arg := runtime.Arg(&*env, fp, 0)
    first := RelativeIndex(env, start_arg, len, 0) else {
        return word.Exc
    }
    // 6-7. Let final be clamped relative end (default len).
    end_arg := runtime.Arg(&*env, fp, 1)
    final := RelativeIndex(env, end_arg, len, len) else {
        return word.Exc
    }
    // 8. Let newLen be max(final - first, 0).
    new_len: u64 = if final > first { final -% first } else { 0 }
    // 9. Let ctor be ? SpeciesConstructor(O, %SharedArrayBuffer%).
    sp := SabSpecies(env, t, 0, 1)
    if word.IsSentinel(sp) {
        return sp
    }
    // 10. Let new be ? Construct(ctor, « 𝔽(newLen) »).
    if t.Load(&*env.vs, 1) == env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer) {
        sab := AllocateSharedArrayBuffer(env, t, 1, 2, 3, new_len, false, 0)
        if word.IsSentinel(sab) {
            return sab
        }
    } else {
        ctor := t.Load(&*env.vs, 1)
        args: [1]word.Value = [SabLenWord(new_len)]
        nb := runtime.Construct(env, ctor, args[..], ctor)
        if word.IsSentinel(nb) {
            return nb
        }
        t.Store(mut *env.vs, 2, nb)
    }
    // 11-14. Validate `new`: SharedArrayBuffer, not SameValue(new, O), byteLength >= newLen.
    new_val := t.Load(&*env.vs, 2)
    if !IsSharedArrayBufferObj(&*env, new_val) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor did not return a SharedArrayBuffer")
    }
    if new_val == t.Load(&*env.vs, 0) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor returned the same SharedArrayBuffer")
    }
    if SharedBufferByteLength(&*env, word.RefIndex(new_val)) < new_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor returned a SharedArrayBuffer that is too small")
    }
    // 15-17. Copy bytes via `shared_mem` (`CopyBufferBytes`).
    src_idx := word.RefIndex(t.Load(&*env.vs, 0))
    cur_len := SharedBufferByteLength(&*env, src_idx)
    if first < cur_len && new_len > 0 {
        avail := cur_len -% first
        count := if new_len < avail { new_len } else { avail }
        cp := CopyBufferBytes(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 0, src_idx, first, count)
        if word.IsSentinel(cp) {
            return cp
        }
    }
    // 18. Return new.
    return t.Load(&*env.vs, 2)
}

// ECMA-262 25.2.5.6 SharedArrayBuffer.prototype.slice (sec-sharedarraybuffer.prototype.slice)
/// The native of `SharedArrayBuffer.prototype.slice(start, end)`.
export SharedArrayBufferProtoSlice(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, SabSliceBody)
}
