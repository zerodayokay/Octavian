// Why: Expose the key-walking `Object` static methods as `runtime.NativeFn` wrappers backed by a per-call scratch sub-arena and `runtime.Temps`.
// What: `KeysNative`, `ValuesNative`, `EntriesNative`, `GetOwnPropertyNamesNative`, `GetOwnPropertySymbolsNative`, `GetOwnPropertyDescriptorsNative`, `AssignNative`, `DefinePropertiesNative`, `CreateNative`, `IsFrozenNative`, and `IsSealedNative`.
// How: `WithScratchTemps` opens an isolated `env.scratch.Sub()` arena and reserves `runtime.Temps` per call so nested script calls cannot clobber an outer walk's key lists.

import oct_heap.word
import runtime

/// A key-walking static's body: its scratch arena, its frame and its temporaries.
type ScratchBody = fn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value

/// Runs `body` with a scratch arena and `n` temporaries reserved above the native's first `arity` arguments, both
/// given back on every exit.
WithScratchTemps(env: mut runtime.Env, fp: u64, arity: u32, n: u64, body: ScratchBody): word.Value {
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    t := runtime.Reserve(env, fp, arity, n) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return body(env, &sc, fp, &t)
}

/// The native of Object.keys (20.1.2.18).
export KeysNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, EnCells, KeysIn)
}

KeysIn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    return EnumerableOwnProperties(env, a, fp, t, Kind.Key)
}

/// The native of Object.values (20.1.2.24).
export ValuesNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, EnCells, ValuesIn)
}

ValuesIn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    return EnumerableOwnProperties(env, a, fp, t, Kind.Value)
}

/// The native of Object.entries (20.1.2.5).
export EntriesNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, EnCells, EntriesIn)
}

EntriesIn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    return EnumerableOwnProperties(env, a, fp, t, Kind.KeyValue)
}

/// The native of Object.getOwnPropertyNames (20.1.2.10).
export GetOwnPropertyNamesNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, 3, NamesIn)
}

NamesIn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    return GetOwnPropertyKeys(env, a, fp, t, KeyType.Strings)
}

/// The native of Object.getOwnPropertySymbols (20.1.2.11).
export GetOwnPropertySymbolsNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, 3, SymbolsIn)
}

SymbolsIn(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    return GetOwnPropertyKeys(env, a, fp, t, KeyType.Symbols)
}

/// The native of Object.getOwnPropertyDescriptors (20.1.2.9).
export GetOwnPropertyDescriptorsNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 1, GoCells, GetOwnPropertyDescriptors)
}

/// The native of Object.assign (20.1.2.1): the sources are arguments 1 onward, read from the frame, their count
/// taken before the temporaries are reserved above them.
export AssignNative(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    t := runtime.Reserve(env, fp, 1, AsCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return Assign(env, &sc, fp, &t, argc)
}

/// The native of Object.defineProperties (20.1.2.3).
export DefinePropertiesNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 2, DfCells, DefinePropertiesStatic)
}

/// The native of Object.create (20.1.2.2).
export CreateNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithScratchTemps(env, fp, 2, DfCells, Create)
}

/// The native of Object.isFrozen (20.1.2.17).
export IsFrozenNative(env: mut runtime.Env, fp: u64): word.Value {
    return Integrity(env, fp, Level.Frozen)
}

/// The native of Object.isSealed (20.1.2.18).
export IsSealedNative(env: mut runtime.Env, fp: u64): word.Value {
    return Integrity(env, fp, Level.Sealed)
}

/// IsFrozen of argument 0 at level `l`, its key walk in a scratch arena. It needs no temporaries: the object is
/// argument 0, and the walk reads descriptors only (no script, no allocation).
Integrity(env: mut runtime.Env, fp: u64, l: Level): word.Value {
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    return IsFrozen(env, &sc, runtime.Arg(&*env, fp, 0), l)
}
