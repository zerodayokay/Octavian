// Why: Root module of `Map`, `Set`, and collection iterators, defining shared cell layouts, receiver checks, property helpers, and interrupt polling.
// What: `Layer`, layout/tag constants (`OffTableRef`, `OffAux32`, `OffColTag`, `CollectionCellBytes`, `TagCollection`, `TagIterator`, `IterKindKeys`, `IterKindValues`, `IterKindEntries`, `PollMask`), `Poll`, `InternAtom`, `GetNamedProp`, `Truthy`, `IsCollectionOf`, `RequireMap`, `RequireSet`, `RequireIterator`.
// How: Represents `InstanceMap` and `InstanceSet` as 32-byte cells referencing their ordered hash table via `OffTableRef` (`ref32`) and tagging iterators via `OffColTag`, keeping heap values across calls in `runtime.Temps`.

import builtins
import oct_base.coll
import oct_base.hash
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.value
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + coll.Layer() + hash.Layer() + cage.Layer() + halo.Layer() + word.Layer() + bigint.Layer() + cell.Layer() + closure.Layer() + elements.Layer() + realm.Layer() + shape.Layer() + string.Layer() + symbol.Layer() + value.Layer() + runtime.Layer()
}

/// Byte offset of the backing table / iterator state `ref32` inside an `InstanceMap` or `InstanceSet` cell (word 2 low).
const OffTableRef: u64 = 16

/// Word 2 high is raw. Collections remember their live count at the last
/// clear here for reuse decisions. Iterators leave it zero.
const OffAux32: u64 = 20

/// Byte offset of the 64-bit discriminator tag inside an `InstanceMap` or `InstanceSet` cell (word 3 raw).
const OffColTag: u64 = 24

/// Fixed byte size of an `InstanceMap` or `InstanceSet` cell with 0 inline property slots (16 + 2 * 8 = 32).
const CollectionCellBytes: u64 = 32

/// Discriminator tag in `OffColTag`: a real `Map` or `Set` instance.
const TagCollection: u64 = 0

/// Discriminator tag low bits in `OffColTag`: a `MapIterator` or `SetIterator` instance.
const TagIterator: u64 = 1

/// Iteration kind: keys only (`0`).
const IterKindKeys: u64 = 0

/// Iteration kind: values only (`1`).
const IterKindValues: u64 = 1

/// Iteration kind: `[key, value]` entries (`2`).
const IterKindEntries: u64 = 2

/// Iterations between interrupt polls.
const PollMask: u64 = 4095

/// Polls the interrupt word every 4,096 loop iterations: `word.Term` on termination, else `word.Undefined`.
Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// Interns ASCII string `name` as an atom, or none with an internal error pending.
InternAtom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(atom)
}

/// Reads named property `name` from the object in temporary `obj_slot` of `t`: value or sentinel.
GetNamedProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str): word.Value {
    atom := InternAtom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), atom)
}

/// Converts `v` to a boolean per ECMA-262 7.1.2 ToBoolean.
Truthy(env: mut runtime.Env, v: word.Value): bool {
    return runtime.ToBoolean(env, v) == word.True
}

/// Checks that `v` is an object of `instance_type` (`InstanceMap` or `InstanceSet`) tagged `TagCollection`.
IsCollectionOf(env: mut runtime.Env, v: word.Value, instance_type: u16): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != instance_type {
        return false
    }
    return h.LoadU32(idx, CollectionCellBytes, OffColTag) == Trunc[u32](TagCollection)
}

/// Checks that `this` in frame `fp` is a `Map` (`InstanceMap`, `TagCollection`), throwing TypeError otherwise.
RequireMap(env: mut runtime.Env, fp: u64): ?u32 {
    if !IsCollectionOf(env, runtime.ThisArg(&*env, fp), cell.InstanceMap) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Map)")
        return none
    }
    return some(word.RefIndex(runtime.ThisArg(&*env, fp)))
}

/// Checks that `this` in frame `fp` is a `Set` (`InstanceSet`, `TagCollection`), throwing TypeError otherwise.
RequireSet(env: mut runtime.Env, fp: u64): ?u32 {
    if !IsCollectionOf(env, runtime.ThisArg(&*env, fp), cell.InstanceSet) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Set)")
        return none
    }
    return some(word.RefIndex(runtime.ThisArg(&*env, fp)))
}

/// Checks that `this` in frame `fp` is an iterator of `instance_type` (`TagIterator`), returning its kind or none.
RequireIterator(env: mut runtime.Env, fp: u64, instance_type: u16): ?u64 {
    this := runtime.ThisArg(&*env, fp)
    if !word.IsObject(this) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on incompatible receiver")
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != instance_type {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on incompatible receiver")
        return none
    }
    tag := h.LoadValue(idx, CollectionCellBytes, OffColTag)
    if (tag & 0xFF) != TagIterator {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on incompatible receiver")
        return none
    }
    return some(tag >> 8)
}
