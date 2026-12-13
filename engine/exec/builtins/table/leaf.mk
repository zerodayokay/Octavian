// Why: A read or a write to an existing table needs no native stack frame.
// What: Identify collection methods by the installer's own ordinal numbering.
// How: Resolve the names at compile time. Ordinary callbacks, bound methods,
// growing tables and invalid receivers all retain the normal invocation path.

import builtins.collections
import oct_heap.word
import oct_object.realm
import runtime

const MapGet: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "get").Must() fuel 2_000_000
const MapHas: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "has").Must() fuel 2_000_000
const MapSet: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "set").Must() fuel 2_000_000
const SetHas: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.SetProto, "has").Must() fuel 2_000_000
const SetAdd: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.SetProto, "add").Must() fuel 2_000_000
const WeakMapHas: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.WeakMapProto, "has").Must() fuel 2_000_000
const WeakSetHas: u32 = NativeOrdinalOfMethod(realm.IntrinsicId.WeakSetProto, "has").Must() fuel 2_000_000

/// Attempt a non-allocating collection call identified by its registered ordinal.
export CollectionLeaf(env: mut runtime.Env, index: u32, receiver: word.Value, argc: u32, key: word.Value, val: word.Value): ?word.Value {
    if env.realm.SecondaryRealmCount() != 0 || runtime.TermPending(&*env) { return none }
    if argc == 2 {
        if index == MapSet { return collections.TryPut(env, receiver, key, val, true) }
        return none
    }
    if argc != 1 { return none }
    if index == SetAdd {
        return collections.TryPut(env, receiver, key, key, false)
    }
    if index == MapHas || index == MapGet || index == SetHas {
        return collections.TryRead(env, receiver, key, index != SetHas, index == MapGet)
    }
    if index == WeakSetHas || index == WeakMapHas {
        return collections.TryWeakHas(env, receiver, key, index == WeakMapHas)
    }
    return none
}
