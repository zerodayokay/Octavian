// The fast shape records unforgeable private names by identity. The
// descriptor must still be private and the slot inline. A dictionary,
// overflow slot, missing brand or exotic receiver uses the general path.

import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.shape

struct PrivateSlot {
    obj: u32
    bytes: u64
    off: u64
    attrs: u8
    val: word.Value
}

PrivateSlot.StoreBrandedValue(&self, h: mut elements.ObjectHeap, v: word.Value): bool {
    return h.StoreValue(self.obj, self.bytes, self.off, v)
}

InlinePrivate(env: &Env, receiver: word.Value, key: word.Value): ?PrivateSlot {
    if !word.IsObject(receiver) || !word.IsSymbol(key) { return none }
    obj := word.RefIndex(receiver)
    header := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else { return none }
    sid := header.U32(cage.OffShapeId)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceOrdinary ||
        (rec.flags & (shape.ShapeFlagHasPrivate | shape.ShapeFlagDictionary)) != shape.ShapeFlagHasPrivate ||
        rec.prop_count > u16(rec.inline_cap) { return none }
    desc := rec.descriptors.FindNewest(u32(rec.prop_count), word.RefIndex(key)) else { return none }
    attrs := shape.DescriptorAttrs(desc)
    if (attrs & shape.AttrPrivate) == 0 { return none }
    slot := shape.ResolveSlot(&rec, shape.DescriptorSlot(desc))
    if !slot.is_inline { return none }
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    body := header.Resize(bytes) else { return none }
    v := body.Value(slot.inline_byte_offset)
    if word.IsSentinel(v) || word.IsInternalSpecial(v) { return none }
    return some(PrivateSlot(obj: obj, bytes: bytes, off: slot.inline_byte_offset, attrs: attrs, val: v))
}

// A transition only exists from a parent without this name. The child
// already describes the exact key and private-element kind. Installation
// keeps the same barrier and store-before-shape order as the slow path.
AddInlinePrivate(env: mut Env, t: &Temps, obj_slot: u64, key: u32, val_slot: u64, kind: shape.PrivateKind): ?word.Value {
    if env.agent.IsNone() { return none }
    obj := word.RefIndex(t.Load(&*env.vs, obj_slot))
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    child := env.ss.LookupTransition(env.agent, sid, shape.PrivateEdge(key, kind), true) else { return none }
    rec := env.ss.GetShape(child)
    if rec.instance_type != cell.InstanceOrdinary || (rec.flags & shape.ShapeFlagDictionary) != 0 ||
        rec.prop_count == 0 || rec.prop_count > u16(rec.inline_cap) { return none }
    slot := u32(rec.prop_count) -% 1
    desc := rec.descriptors.At(slot)
    if shape.DescriptorKey(desc) != key || shape.DescriptorAttrs(desc) != shape.PrivateAttrs(kind) ||
        shape.DescriptorSlot(desc) != slot { return none }
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    off := cell.InlineSlotOffset(u32(rec.internal_words), slot)
    var h := HeapOf(mut *env.s)
    current := word.RefIndex(t.Load(&*env.vs, obj_slot))
    if !h.StoreValue(current, bytes, off, t.Load(&*env.vs, val_slot)) || !h.SetShapeId(current, child) {
        return some(InternalIn(env))
    }
    return some(word.Undefined)
}

/// Private accesses carry their own receiver, brand and optional value.
/// Native callers can pass those operands directly. A getter or setter
/// takes its own call frame, and pending polls keep the normal exit path.
export TryPrivateOp(env: mut Env, op: ops.Op, pc: u32, args: []word.Value): ?word.Value {
    if RayEnvOps.NeedsSafepoint(&*env) { return none }
    old_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = pc
    defer { env.s.agent_cx.lumen_pc = old_pc }
    if op == ops.Op.GetPrivate && args.Len() == 2 { return some(ReadPrivate(env, args[0], args[1])) }
    if op == ops.Op.SetPrivate && args.Len() == 3 { return some(WritePrivate(env, args[0], args[1], args[2])) }
    return none
}
