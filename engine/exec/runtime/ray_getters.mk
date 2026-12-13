// An accessor pair can change without a shape change. Cache the slot
// where the pair lives and load its current getter for every read.
// Only the rooted miss path can invoke script.

import ic
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.shape

GetterArm(kind: u8): bool {
    return kind == ic.PropKindGetterInline || kind == ic.PropKindGetterOverflow
}

GetterEntry(sid: u32, holder: &trusted.ShapeRecord, slot: u32): ic.PropIcEntry {
    var ent := ic.EmptyPropIcEntry
    ent.shape_id = sid
    loc := shape.ResolveSlot(holder, slot)
    if loc.is_inline {
        ent.kind = ic.PropKindGetterInline
        ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(holder.internal_words), u32(holder.inline_cap)))
        ent.byte_off = Trunc[u32](loc.inline_byte_offset)
    } else {
        ent.kind = ic.PropKindGetterOverflow
        ent.overflow_idx = loc.overflow_slot_index
    }
    return ent
}

// Do not retain an IC borrow, cage reader or slot address across the call.
ReadGuardedGetter(env: &Env, fn_index: u32, pc: u32, obj: word.Value, atom: u32, computed: bool): ?word.Value {
    if !word.IsObject(obj) || atom == 0 || atom == NoAtom { return none }
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), if computed { atom } else { 0 })
    if slot < 0 { return none }
    site := &sites[slot]
    if site.megamorphic || site.key_atom != atom { return none }
    cells := env.s.Cells()
    for i in 0..Cast[int](site.count) {
        e := &site.entries[i]
        if !GetterArm(e.kind) { continue }
        var holder := cells.bt.ReadCell(cells.c, word.RefIndex(obj), cage.ObjectHeaderBytes) else { return none }
        if holder.U32(cage.OffShapeId) != e.shape_id { continue }
        if e.holder_hops != 0 {
            if e.proto_version != env.realm.ProtoVersion() { return none }
            proto := WalkGuardedProtos(env, e.shape_id, Cast[int](e.holder_hops), &e.proto_shapes) else { return none }
            holder = proto.reader
        }
        pair := if e.kind == ic.PropKindGetterInline {
            full := holder.Resize(u64(e.cell_size)) else { return none }
            full.Value(u64(e.byte_off))
        } else {
            ReadGuardedOverflow(cells, &holder, e.overflow_idx) else { return none }
        }
        if !word.IsObject(pair) { return none }
        read := cells.bt.ReadCell(cells.c, word.RefIndex(pair), prop.AccessorPairBytes) else { return none }
        if read.U32(cage.OffShapeId) != u32(cell.InstanceInternalAccessorPair) { return none }
        return some(read.Value(prop.OffGetter))
    }
    return none
}

// After entering the getter its result is final, including an exception
// or termination. Only a failed guard may resume ordinary lookup.
TryCallGetter(env: mut Env, fn_index: u32, pc: u32, obj: word.Value, atom: u32, computed: bool): ?word.Value {
    getter := ReadGuardedGetter(&*env, fn_index, pc, obj, atom, computed) else { return none }
    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
    if word.IsUndefined(getter) { return some(word.Undefined) }
    return some(CallFunction(env, getter, obj, &NoArgs))
}
