// Why: Provides shared callable/constructor checks, relative-index clamping, and string construction fault mapping for `Array` and `JSON` builtins.
// What: `IsCallable`, `IsConstructor`, `ShapeFlags`, `RelativeIndex`, `RelativeArg`, `AtomString`, `NewString`, `StringFault`.
// How: Inspects object shape flags for `[[Call]]` and `[[Construct]]`, clamps signed integer indices into `[0, len]`, and translates `string.StrError` faults into JS `RangeError` or internal error sentinels.

import oct_heap.word
import oct_object.shape
import oct_object.string
import runtime

// ECMA-262 7.2.3 IsCallable (sec-iscallable)
/// True when `v` is an object with [[Call]] (one shape read of the callable flag).
export IsCallable(env: mut runtime.Env, v: word.Value): bool {
    // 1. If argument is not an Object, return false. 2. If it has a [[Call]] internal method, return true. 3. false.
    return word.IsObject(v) && (ShapeFlags(env, word.RefIndex(v)) & shape.ShapeFlagCallable) != 0
}

// ECMA-262 7.2.4 IsConstructor (sec-isconstructor)
/// True when `v` is an object with [[Construct]].
export IsConstructor(env: mut runtime.Env, v: word.Value): bool {
    // 1. If argument is not an Object, return false. 2. If it has a [[Construct]] internal method, return true.
    return word.IsObject(v) && (ShapeFlags(env, word.RefIndex(v)) & shape.ShapeFlagConstructor) != 0
}

/// Object `obj`'s shape flags: one shape read.
export ShapeFlags(env: mut runtime.Env, obj: u32): u16 {
    var h := runtime.HeapOf(mut *env.s)
    return env.ss.GetShape(h.ShapeId(obj)).flags
}

/// The relative-index clamp the methods share: `rel` (ToIntegerOrInfinity's result) from the end when negative,
/// clamped to [0, len] (e.g. ECMA-262 23.1.3.28 slice steps 4 to 6).
export RelativeIndex(rel: f64, len: u64): u64 {
    if rel < 0.0 {
        r := Cast[f64](len) + rel
        return if r <= 0.0 { 0 } else { Cast[u64](r) }
    }
    return if rel >= Cast[f64](len) { len } else { Cast[u64](rel) }
}

/// The relative-index argument `v` clamped against `len` (RelativeIndex), `undefined` giving `dflt`; none with
/// `cx.pending` set.
export RelativeArg(env: mut runtime.Env, v: word.Value, len: u64, dflt: u64): ?u64 {
    if word.IsUndefined(v) {
        return some(dflt)
    }
    rel := runtime.ToIntegerOrInfinity(env, v) else {
        return none
    }
    return some(RelativeIndex(rel, len))
}

/// The String of atom `name` (interned: a later call allocates nothing), or a sentinel.
export AtomString(env: mut runtime.Env, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

/// A new flat String of WTF-8 bytes `b`, or a sentinel (StringFault).
export NewString(env: mut runtime.Env, b: []u8): word.Value {
    s := env.s.NewFlat(b) else err {
        return StringFault(env, err)
    }
    return word.EncodeStringUnchecked(s)
}

/// A failed string construction as a thrown value: a String past the maximum length is `RangeError`, anything else
/// an internal error.
export StringFault(env: mut runtime.Env, err: string.StrError): word.Value {
    return match err {
        string.StringTooLong { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length") }
        _ { runtime.InternalIn(env) }
    }
}
