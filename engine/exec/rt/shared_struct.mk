// Why: Forwards `SharedStruct` and `SharedArray` declaration, instantiation, and property dispatch between Ray and `runtime`.
// What: `SharedStructShapeOfCtor`, `CreateSharedStructIn`, `CreateSharedStructFromConst`, `NewSharedStructIn`, `NewSharedArrayIn`, `SharedArrayConstructor`, `SharedGetNamed`, `SharedSetNamed`, `SharedGetKeyed`, and `SharedSetKeyed`.
// How: Delegates cluster-shape interning, public-space allocation, and atomic/fixed-field reads and writes to `runtime` helpers.

import atomics = builtins.atomics
import oct_heap.word
import runtime

/// Returns the cluster-interned `shape_id` of SharedStruct constructor `ctor`, or `none` if `ctor` is not one.
export SharedStructShapeOfCtor(env: &runtime.Env, ctor: word.Value): ?u32 {
    return runtime.SharedStructShapeOfCtor(env, ctor)
}

/// Evaluates a `shared struct` declaration (`CreateSharedStruct`), reading the `StructBlueprint`
/// payload (`u32 name_atom, u8 has_super, N * (u8 computed, u32 field_atom)`), interning the cluster shape when
/// `eval_token != 0`, and returning a new SharedStruct constructor function object (`null` prototype).
export CreateSharedStructIn(
    env: mut runtime.Env,
    super_ctor: word.Value,
    blob: []u8,
    eval_token: u64,
): word.Value {
    return runtime.CreateSharedStructIn(env, super_ctor, blob, eval_token)
}

/// Evaluates `CreateSharedStruct` from verified image bytes `img_bytes` at constant index `const_idx` (`StructBlueprint`).
export CreateSharedStructFromConst(
    env: mut runtime.Env,
    img_bytes: []u8,
    const_idx: u32,
    super_ctor: word.Value,
    eval_token: u64,
): word.Value {
    return runtime.CreateSharedStructFromConst(env, img_bytes, const_idx, super_ctor, eval_token)
}

/// Instantiates a `SharedStruct` in public space from constructor `ctor_val`.
export NewSharedStructIn(env: mut runtime.Env, ctor_val: word.Value, args: []word.Value): word.Value {
    return runtime.NewSharedStructIn(env, ctor_val, args)
}

/// Allocates a `SharedArray` of `length` elements directly in public space.
export NewSharedArrayIn(env: mut runtime.Env, length: u32): word.Value {
    return atomics.NewSharedArrayIn(env, length)
}

/// The native constructor of `new SharedArray(length)`.
export SharedArrayConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return atomics.SharedArrayConstructor(env, fp)
}

/// Named property read on any value, handling `SharedStruct` / `SharedArray` and delegating others to
/// `runtime.GenericGetNamed`.
export SharedGetNamed(env: mut runtime.Env, base: word.Value, atom: u32): word.Value {
    return runtime.GenericGetNamed(env, base, atom)
}

/// Named property write on any value, handling `SharedStruct` / `SharedArray` and
/// delegating others to `runtime.GenericSetNamed`.
export SharedSetNamed(env: mut runtime.Env, base: word.Value, atom: u32, v: word.Value, strict: bool): word.Value {
    return runtime.GenericSetNamed(env, base, atom, v, strict)
}

/// Keyed property read on any value, handling `SharedStruct` / `SharedArray` and delegating others to
/// `runtime.GenericGetKeyed`.
export SharedGetKeyed(env: mut runtime.Env, base: word.Value, key: word.Value): word.Value {
    return runtime.GenericGetKeyed(env, base, key)
}

/// Keyed property write on any value, handling `SharedStruct` / `SharedArray` and
/// delegating others to `runtime.GenericSetKeyed`.
export SharedSetKeyed(env: mut runtime.Env, base: word.Value, key: word.Value, v: word.Value, strict: bool): word.Value {
    return runtime.GenericSetKeyed(env, base, key, v, strict)
}
