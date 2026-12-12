import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape

// ECMA-262 10.4.7 immutable `%Object.prototype%` helper and fast `FreezeIntrinsics()`.
// Covers ALL `0..realm.IntrinsicCount` installed intrinsics, `Array.prototype[Symbol.unscopables]`,
// and eagerly materializes + freezes all 9 lazy generator/async primordials (`%GeneratorFunction%`,
// `%GeneratorFunction.prototype%`, `%GeneratorPrototype%`, `%AsyncFunction%`, `%AsyncFunction.prototype%`,
// `%AsyncGeneratorFunction%`, `%AsyncGeneratorFunction.prototype%`, `%AsyncGeneratorPrototype%`,
// `%AsyncIteratorPrototype%`).

const GenProtoSlotCount: u32 = 3
const AsyncGenProtoSlotCount: u32 = 4
const AsyncFnProtoSlotCount: u32 = 2

/// Returns true iff `obj` is `%Object.prototype%` of any realm owned by `r` (`ECMA-262 10.4.7`).
IsAnyRealmObjectProto(r: &realm.Realm, obj: u32): bool {
    pc := r.PeerCount()
    for p in 0..pc {
        w := r.PeerIntrinsicAt(p, realm.IntrinsicId.ObjectProto)
        if word.IsObject(w) && word.RefIndex(w) == obj {
            return true
        }
    }
    return false
}

/// Freezes a single object `word.Value` via O(1) interned `EdgeFreeze` shape transition.
FreezeObjectWord(env: mut Env, w: word.Value): bool {
    if !word.IsObject(w) {
        return true
    }
    idx := word.RefIndex(w)
    var h := HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if shape.IntegrityHolds(rec.flags, shape.EdgeFreeze) {
        return true
    }
    prop.SetIntegrity(mut h, env.ss, env.agent, idx, shape.EdgeFreeze) else {
        return false
    }
    return true
}

/// Freezes every object slot inside a rooted `CaptureList` (CS38-safe across `SetIntegrity`; `[B-4]`).
FreezeCaptureListSlots(env: mut Env, cl_val: word.Value, nslots: u32): bool {
    if !word.IsObject(cl_val) {
        return false
    }
    init_cl := [cl_val]
    t := ReserveTopWith(env, &init_cl) else {
        return false
    }
    defer Release(env, t)
    var ok := true
    var i: u32 = 0
    for i < nslots {
        item := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 0)), nslots, i)
        if !FreezeObjectWord(env, item) {
            ok = false
        }
        i = i +% 1
    }
    return ok
}

/// Freezes `Array.prototype[Symbol.unscopables]` without invoking user getters (`[B-4]`).
FreezeArrayUnscopables(env: mut Env): bool {
    if env.names.unscopables == 0 {
        return true
    }
    arr_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto)
    if !word.IsObject(arr_proto) {
        return true
    }
    arr_idx := word.RefIndex(arr_proto)
    var h := HeapOf(mut *env.s)
    key := prop.SymbolPropertyKey(prop.CellsOf(&h), env.names.unscopables)
    keys := KeysOf(&h)
    p := prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, arr_idx, key) else {
        return true
    }
    if (p.attrs & shape.AttrAccessor) != 0 || !word.IsObject(p.value) {
        return true
    }
    idx := word.RefIndex(p.value)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if shape.IntegrityHolds(rec.flags, shape.EdgeFreeze) {
        return true
    }
    prop.SetIntegrity(mut h, env.ss, env.agent, idx, shape.EdgeFreeze) else {
        return false
    }
    return true
}

/// Fast O(1)-per-object freeze of ALL installed primordial prototypes, constructors, namespaces,
/// `Array.prototype[Symbol.unscopables]`, and all 9 lazy generator/async primordials.
export FreezeIntrinsics(env: mut Env): bool {
    env.realm.SetIntrinsicsFrozen(true)
    var ok := true

    // 1. Eagerly materialize and freeze all 9 lazy generator/async primordials BEFORE freezing parent prototypes.
    if PromiseInternalIndex(&*env).IsSome() && word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto)) {
        gen_cl := GetGeneratorProtos(env)
        if word.IsObject(gen_cl) {
            if !FreezeCaptureListSlots(env, gen_cl, GenProtoSlotCount) {
                ok = false
            }
        } else {
            ok = false
        }
        agen_cl := GetAsyncGeneratorProtos(env)
        if word.IsObject(agen_cl) {
            if !FreezeCaptureListSlots(env, agen_cl, AsyncGenProtoSlotCount) {
                ok = false
            }
        } else {
            ok = false
        }
        afn_cl := GetAsyncFunctionProtos(env)
        if word.IsObject(afn_cl) {
            if !FreezeCaptureListSlots(env, afn_cl, AsyncFnProtoSlotCount) {
                ok = false
            }
        } else {
            ok = false
        }
    }

    // 2. Freeze `Array.prototype[Symbol.unscopables]` (plain null-prototype data bag).
    if !FreezeArrayUnscopables(env) {
        ok = false
    }

    // 3. Freeze EVERY installed intrinsic in `0..realm.IntrinsicCount` (covers Error/Collection/TypedArray/
    //    Promise/DisposableStack/Temporal/WebAssembly/ShadowRealm/SharedArray/global functions with zero omissions).
    for raw_idx in 0..realm.IntrinsicCount {
        id := realm.IntrinsicFromIndex(raw_idx) else { continue }
        w := env.realm.GetIntrinsic(id)
        if !word.IsObject(w) {
            continue
        }
        if !FreezeObjectWord(env, w) {
            ok = false
        }
    }

    _ = env.realm.InvalidateProtoChain(1)
    return ok
}
