// Why: Promise resolution and chaining frequently consult the same two
// properties. Both can be replaced without changing their holder's shape.
// What: Prove the current constructor and species values before skipping Get.
// How: Match the prototype and descriptors, then reread the data or getter
// slot. Subclasses, proxies and user accessors follow the normal algorithm.

import oct_heap.cage
import oct_heap.word
import oct_object.prop
import oct_object.shape

// Cache locations only. A data field or a getter can be replaced without
// a shape transition. Neither the slots nor the cached shape ids hold
// references into the moving heap.
struct PromiseLocations {
    prototype: u32
    constructor_slot: u32
    constructor: u32
    species_slot: u32
}

const NoPromiseLocations: PromiseLocations = PromiseLocations(prototype: 0, constructor_slot: 0, constructor: 0, species_slot: 0)

PromiseLocationsFor(env: &Env): PromiseLocations {
    proto := PromiseProtoObject(env)
    ctor := PromiseConstructorOf(env)
    if !word.IsObject(proto) || !word.IsObject(ctor) || env.names.species == 0 { return NoPromiseLocations }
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
    data := env.ss.LookupOwn(p, &pr, key.Index(), key.hash).found else { return NoPromiseLocations }
    sym := prop.SymbolPropertyKey(env.s.Cells(), env.names.species)
    getter := env.ss.LookupOwn(c, &cr, sym.Index(), sym.hash).found else { return NoPromiseLocations }
    if (data.attrs & shape.AttrAccessor) != 0 || (getter.attrs & shape.AttrAccessor) == 0 { return NoPromiseLocations }
    return PromiseLocations(prototype: p, constructor_slot: data.slot, constructor: c, species_slot: getter.slot)
}

PromiseLocationsValid(env: &Env): bool {
    shapes := &env.jobs.builtin_shapes
    return shapes.promise != 0 && shapes.epoch == env.cycle.PublicShapeEpoch() &&
        shapes.realm_id == env.realm.Id() && shapes.subspace == env.realm.Subspace()
}

HasIntrinsicPromiseConstructor(env: &Env, value: word.Value): bool {
    if !word.IsObject(value) || !PromiseLocationsValid(env) { return false }
    shape_id := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(value), cage.ObjectHeaderBytes)
    if shape_id != env.jobs.builtin_shapes.promise { return false }
    proto := PromiseProtoObject(env)
    if !word.IsObject(proto) { return false }
    idx := word.RefIndex(proto)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    guard := env.jobs.builtin_shapes.promise_locations
    if sid == 0 || sid != guard.prototype { return false }
    rec := env.ss.GetShape(sid)
    if !IsPlainRayIcShape(&rec) { return false }
    ctor := ReadNamedSlot(env.s.Cells(), idx, &rec, guard.constructor_slot) else { return false }
    return word.IsObject(ctor) && ctor == PromiseConstructorOf(env)
}

HasPromiseSpeciesGetter(env: &Env): bool {
    if !PromiseLocationsValid(env) { return false }
    expected := env.jobs.promise_species_getter else { return false }
    ctor := PromiseConstructorOf(env)
    if !word.IsObject(ctor) { return false }
    idx := word.RefIndex(ctor)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    guard := env.jobs.builtin_shapes.promise_locations
    if sid == 0 || sid != guard.constructor { return false }
    rec := env.ss.GetShape(sid)
    return IsPlainRayIcShape(&rec) && MatchesIntrinsicGetter(env.s.Cells(), env.ss, idx, &rec, guard.species_slot, expected)
}
