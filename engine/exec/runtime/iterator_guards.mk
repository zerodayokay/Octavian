// A builtin iterator often opens itself. Only ordinary data properties
// can be inspected without running script. On any other path perform
// the complete protocol, including accessors, calls and abrupt returns.

import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape
import tuning

DirectIteratorNext(env: &Env, input: word.Value, self_ordinal: u32): ?word.Value {
    if !word.IsObject(input) || env.names.iterator == 0 || env.names.iter_next == 0 ||
        env.natives.iterator_step.IsNone() || env.realm.SecondaryRealmCount() != 0 { return none }

    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(input), cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    proto_id := if rec.instance_type == cell.InstanceMapIterator {
        realm.IntrinsicId.MapIteratorProto
    } else if rec.instance_type == cell.InstanceSetIterator {
        realm.IntrinsicId.SetIteratorProto
    } else if rec.instance_type == cell.InstanceGenerator {
        realm.IntrinsicId.ArrayIteratorProto
    } else { return none }
    if rec.prop_count != 0 || !IsPlainRayIcShape(&rec) || rec.realm_subspace != env.realm.Subspace() ||
        rec.prototype != realm.EncodeIntrinsicProto(proto_id) { return none }
    c := &*env.s.agent_cx
    if HeapLost(env) || env.pk.Has(InterruptStepBit) || TermPending(env) || c.js_depth >= c.js_depth_limit ||
        Room(c, c.vm_sp) < stack.LumenFrameBytes(0, 0, 0) || !NativeRoom(c.stack_limit, tuning.RecursionReserveBytes) {
        return none
    }

    proto := env.realm.GetIntrinsic(proto_id)
    root := env.realm.GetIntrinsic(realm.IntrinsicId.IteratorProto)
    if !word.IsObject(proto) || !word.IsObject(root) { return none }
    p := env.s.bt.ReadCell(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes) else { return none }
    r := env.s.bt.ReadCell(env.s.c, word.RefIndex(root), cage.ObjectHeaderBytes) else { return none }
    ps := p.U32(cage.OffShapeId)
    rs := r.U32(cage.OffShapeId)
    pr := env.ss.GetShape(ps)
    rr := env.ss.GetShape(rs)
    if pr.instance_type != cell.InstanceOrdinary || rr.instance_type != cell.InstanceOrdinary ||
        !IsPlainRayIcShape(&pr) || !IsPlainRayIcShape(&rr) ||
        pr.realm_subspace != rec.realm_subspace || rr.realm_subspace != rec.realm_subspace ||
        pr.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.IteratorProto) { return none }

    // The receiver has no named properties. Its immediate prototype
    // must inherit Symbol.iterator and directly hold a data property next.
    sym := prop.SymbolPropertyKey(env.s.Cells(), env.names.iterator)
    if env.ss.LookupOwn(ps, &pr, sym.Index(), sym.hash).found.IsSome() { return none }
    method := env.ss.LookupOwn(rs, &rr, sym.Index(), sym.hash).found else { return none }
    if (method.attrs & shape.AttrAccessor) != 0 { return none }
    f := ReadSlotFromHeader(env.s.Cells(), &r, rr.internal_words, rr.inline_cap, method.slot) else { return none }
    match Classify(env, f, false) {
        Kind.Native(fn_index) {
            if fn_index >= env.natives.ScopeIndex() || fn_index != env.natives.Index(self_ordinal) { return none }
        }
        _ { return none }
    }

    // A script may have replaced next without changing the shape.
    // Capture its current value once, even if the value is not callable.
    key := match prop.AtomPropertyKey(env.s.Cells(), env.names.iter_next) {
        .Named(k) { k }
        .Index(i: _) { return none }
    }
    next := env.ss.LookupOwn(ps, &pr, key.Index(), key.hash).found else { return none }
    if (next.attrs & shape.AttrAccessor) != 0 { return none }
    value := ReadSlotFromHeader(env.s.Cells(), &p, pr.internal_words, pr.inline_cap, next.slot) else { return none }
    return if word.IsSentinel(value) { none } else { some(value) }
}
