// Why: Promise resolution and chaining frequently consult the same two
// properties. Both can be replaced without changing their holder's shape.
// What: Prove the current constructor and species values before skipping Get.
// How: Match the prototype and descriptors, then reread the data or getter
// slot. Subclasses, proxies and user accessors follow the normal algorithm.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape

HasIntrinsicPromiseConstructor(env: &Env, value: word.Value): bool {
    if !word.IsObject(value) { return false }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(value), cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstancePromise || rec.prop_count != 0 || !IsPlainRayIcShape(&rec) ||
        rec.realm_subspace != env.realm.Subspace() || rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.PromiseProto) {
        return false
    }
    proto := PromiseProtoObject(env)
    if !word.IsObject(proto) { return false }
    idx := word.RefIndex(proto)
    psid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    pr := env.ss.GetShape(psid)
    if !IsPlainRayIcShape(&pr) || pr.realm_subspace != env.realm.Subspace() { return false }
    key := match prop.AtomPropertyKey(env.s.Cells(), env.names.constructor) {
        .Named(k) { k }
        .Index(i: _) { return false }
    }
    field := env.ss.LookupOwn(psid, &pr, key.Index(), key.hash).found else { return false }
    if (field.attrs & shape.AttrAccessor) != 0 { return false }
    ctor := ReadNamedSlot(env.s.Cells(), idx, &pr, field.slot) else { return false }
    return word.IsObject(ctor) && ctor == PromiseConstructorOf(env)
}

HasPromiseSpeciesGetter(env: &Env): bool {
    if env.names.species == 0 { return false }
    expected := env.jobs.promise_species_getter else { return false }
    ctor := PromiseConstructorOf(env)
    if !word.IsObject(ctor) { return false }
    idx := word.RefIndex(ctor)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if !IsPlainRayIcShape(&rec) { return false }
    key := prop.SymbolPropertyKey(env.s.Cells(), env.names.species)
    field := env.ss.LookupOwn(sid, &rec, key.Index(), key.hash).found else { return false }
    return (field.attrs & shape.AttrAccessor) != 0 &&
        MatchesIntrinsicGetter(env.s.Cells(), env.ss, idx, &rec, field.slot, expected)
}
