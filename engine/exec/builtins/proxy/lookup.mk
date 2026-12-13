// An ordinary handler often has a single data property or no traps.
// Only answer from an inline data slot or a complete, ordinary chain.
// Other handlers still run [[Get]] with the original receiver.

import builtins.object
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

MethodKey(env: mut runtime.Env, name: str): ?prop.PropertyKey {
    atom := if name == "get" { env.names.proxy_get } else if name == "apply" { env.names.proxy_apply } else if name == "set" { env.names.proxy_set } else { u32(0) }
    if atom != 0 { return some(prop.AtomPropertyKey(env.s.Cells(), atom)) }
    return object.NamedKey(env, name)
}

SimpleTrap(env: &runtime.Env, handler: word.Value, input: prop.PropertyKey): ?word.Value {
    key := match input {
        .Named(k) { k }
        .Index { return none }
    }
    var cur := handler
    // Check the handler itself and its immediate prototype. A longer chain
    // goes to DispatchGet, including its usual depth and interrupt checks.
    for _ in 0..2 {
        if !word.IsObject(cur) { return none }
        r := env.s.bt.ReadCell(env.s.c, word.RefIndex(cur), cage.ObjectHeaderBytes) else { return none }
        sid := r.U32(cage.OffShapeId)
        rec := env.ss.GetShape(sid)
        if rec.instance_type != cell.InstanceOrdinary ||
            (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed | shape.ShapeFlagHasWatched)) != 0 {
            return none
        }
        if d := env.ss.LookupPropertyIn(sid, &rec, key.Index(), key.hash) {
            if (d.attrs & (shape.AttrAccessor | shape.AttrPrivate)) != 0 { return none }
            loc := shape.ResolveSlot(&rec, d.slot)
            if !loc.is_inline { return none }
            body := r.Resize(cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))) else { return none }
            v := body.Value(loc.inline_byte_offset)
            if v == word.Hole || word.IsSentinel(v) { return none }
            return some(v)
        }
        if rec.prototype == realm.ProtoNull { return some(word.Undefined) }
        cur = runtime.ResolveProtoParts(&*env.realm, &*env.jobs, &rec) else { return none }
    }
    return none
}
