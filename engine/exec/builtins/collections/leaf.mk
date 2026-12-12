// Why: Collection methods can finish before a native frame is pushed.
// What: Share the ordinary implementation's lookup, key and barrier rules.
// How: Check the internal slot on the actual receiver. Decline before the
// first mutation whenever a lookup or an insertion could collect.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import runtime

/// ECMA-262 Map.prototype.set and Set.prototype.add on an existing backing table.
export TryPut(env: mut runtime.Env, receiver: word.Value, key: word.Value, val: word.Value, is_map: bool): ?word.Value {
    if !IsCollectionOf(&*env, receiver, if is_map { cell.InstanceMap } else { cell.InstanceSet }) { return none }
    return WriteCollection(env, receiver, key, val, if is_map { StrideMap } else { StrideSet })
}

/// ECMA-262 Map.prototype.get, Map.prototype.has and Set.prototype.has.
export TryRead(env: mut runtime.Env, receiver: word.Value, key: word.Value, is_map: bool, get: bool): ?word.Value {
    if !IsCollectionOf(&*env, receiver, if is_map { cell.InstanceMap } else { cell.InstanceSet }) { return none }
    return ReadCollection(&*env, word.RefIndex(receiver), key, if is_map { StrideMap } else { StrideSet }, get)
}

/// ECMA-262 WeakMap.prototype.has and WeakSet.prototype.has. A lookup never
/// assigns a new identity hash or exposes the weakly held value.
export TryWeakHas(env: mut runtime.Env, receiver: word.Value, key: word.Value, is_map: bool): ?word.Value {
    if !word.IsObject(receiver) { return none }
    idx := word.RefIndex(receiver)
    kind := if is_map { cell.InstanceWeakMap } else { cell.InstanceWeakSet }
    if env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)).instance_type != kind { return none }
    found := WeakFind(&*env, idx, key, if is_map { WStrideMap } else { WStrideSet })
    return some(word.BoxBool(found.found))
}
