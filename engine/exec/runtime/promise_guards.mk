// Why: Promise resolution and chaining frequently consult the same two
// properties. Both can be replaced without changing their holder's shape.
// What: Prove the current constructor and species values before skipping Get.
// How: Match the prototype and descriptors, then reread the data or getter
// slot. Subclasses, proxies and user accessors follow the normal algorithm.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.prop
import oct_object.shape

// Cache locations only. A data field or a getter can be replaced without
// a shape transition. Neither the slots nor the cached shape ids hold
// references into the moving heap.
struct PromiseLocations {
    prototype: u32
    constructor_slot: u32
    then_slot: u32
    constructor: u32
    species_slot: u32
}

const NoPromiseLocations: PromiseLocations = PromiseLocations(prototype: 0, constructor_slot: 0, then_slot: 0, constructor: 0, species_slot: 0)

PromiseLocationsFor(env: &Env): PromiseLocations {
    proto := PromiseProtoObject(env)
    ctor := PromiseConstructorOf(env)
    if !word.IsObject(proto) || !word.IsObject(ctor) || env.names.species == 0 || env.names.promise_then == 0 { return NoPromiseLocations }
    p := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes)
    c := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(ctor), cage.ObjectHeaderBytes)
    pr := env.ss.GetShape(p)
    cr := env.ss.GetShape(c)
    if p == 0 || c == 0 || !IsPlainRayIcShape(&pr) || !IsPlainRayIcShape(&cr) || pr.realm_subspace != env.realm.Subspace() {
        return NoPromiseLocations
    }
    key := match prop.AtomPropertyKey(env.s.Cells(), env.names.constructor) {
        .Named(k) { k }
        .Index(i: _) { return NoPromiseLocations }
    }
    then_key := match prop.AtomPropertyKey(env.s.Cells(), env.names.promise_then) {
        .Named(k) { k }
        .Index(i: _) { return NoPromiseLocations }
    }
    data := env.ss.LookupOwn(p, &pr, key.Index(), key.hash).found else { return NoPromiseLocations }
    then_data := env.ss.LookupOwn(p, &pr, then_key.Index(), then_key.hash).found else { return NoPromiseLocations }
    sym := prop.SymbolPropertyKey(env.s.Cells(), env.names.species)
    getter := env.ss.LookupOwn(c, &cr, sym.Index(), sym.hash).found else { return NoPromiseLocations }
    if (data.attrs & shape.AttrAccessor) != 0 || (then_data.attrs & shape.AttrAccessor) != 0 || (getter.attrs & shape.AttrAccessor) == 0 {
        return NoPromiseLocations
    }
    return PromiseLocations(prototype: p, constructor_slot: data.slot, then_slot: then_data.slot, constructor: c, species_slot: getter.slot)
}

PromiseLocationsValid(env: &Env): bool {
    return env.jobs.builtin_shapes.promise != 0 && BuiltinShapesValid(env)
}

// A data slot and its descriptor belong to the same checked holder.
// The property can still change in place, so reread it on every hit.
GuardedPromiseProperty(env: &Env, holder: word.Value, sid: u32, slot: u32): ?word.Value {
    if sid == 0 || !word.IsObject(holder) { return none }
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(holder), cage.ObjectHeaderBytes) else { return none }
    if header.U32(cage.OffShapeId) != sid { return none }
    rec := env.ss.Table().Ref(sid).Header()
    if !IsPlainRayIcType(rec.instance_type, rec.flags) || slot >= u32(rec.prop_count) { return none }
    return ReadSlotFromHeader(env.s.Cells(), &header, rec.internal_words, rec.inline_cap, slot)
}

IntrinsicPromiseBitsFrom(env: &Env, header: &trusted.CellReader): ?u32 {
    if !PromiseLocationsValid(env) ||
        header.U32(cage.OffShapeId) != env.jobs.builtin_shapes.promise { return none }
    guard := env.jobs.builtin_shapes.promise_locations
    ctor := GuardedPromiseProperty(env, PromiseProtoObject(env), guard.prototype, guard.constructor_slot) else { return none }
    if !word.IsObject(ctor) || ctor != PromiseConstructorOf(env) { return none }
    promise := header.Resize(PromiseCellBytes()) else { return none }
    return some(promise.U32(OffPromiseState))
}

IntrinsicPromiseBits(env: &Env, value: word.Value): ?u32 {
    if !word.IsObject(value) { return none }
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(value), cage.ObjectHeaderBytes) else { return none }
    return IntrinsicPromiseBitsFrom(env, &header)
}

HasIntrinsicPromiseConstructor(env: &Env, value: word.Value): bool {
    return IntrinsicPromiseBits(env, value).IsSome()
}

HasPromiseSpeciesGetter(env: &Env): bool {
    if !PromiseLocationsValid(env) { return false }
    expected := env.jobs.promise_species_getter else { return false }
    guard := env.jobs.builtin_shapes.promise_locations
    pair := GuardedPromiseProperty(env, PromiseConstructorOf(env), guard.constructor, guard.species_slot) else { return false }
    getter := AccessorHeader(env.s.Cells(), pair, false) else { return false }
    return MatchesGetterHeader(env.ss, &getter, expected)
}

MatchesIntrinsicFn(env: &Env, fn_val: word.Value, expected: u32): bool {
    if !word.IsObject(fn_val) { return false }
    r := env.s.bt.ReadCell(env.s.c, word.RefIndex(fn_val), cage.ObjectHeaderBytes) else { return false }
    return MatchesGetterHeader(env.ss, &r, expected)
}

HasIntrinsicPromiseThen(env: &Env): bool {
    if !PromiseLocationsValid(env) { return false }
    expected := env.jobs.promise_then_fn else { return false }
    guard := env.jobs.builtin_shapes.promise_locations
    then_val := GuardedPromiseProperty(env, PromiseProtoObject(env), guard.prototype, guard.then_slot) else { return false }
    return MatchesIntrinsicFn(env, then_val, expected)
}

IsIntrinsicPromiseResolve(env: &Env, fn_val: word.Value): bool {
    expected := env.jobs.promise_resolve_fn else { return false }
    return MatchesIntrinsicFn(env, fn_val, expected)
}
