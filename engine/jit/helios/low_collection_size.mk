// An accessor can change without a shape transition. Guard both shapes and
// the actual getter, then read the current table. A new collection has none.

import helios_ir
import layout
import oct_exec.builtins.collections
import oct_exec.builtins.table
import oct_exec.ic
import oct_front.lumen
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape

// Convert the cached logical accessor slot to a checked physical location
// on a private copy of the site. Never embed a movable prototype address.
PrepareCollectionSize(src: &LowClusterSource, e: mut ic.PropIcEntry): bool {
    if src.realm_id != 1 || e.holder_hops != 1 { return false }
    ss := src.shapes else { return false }
    rec := ss.GetShape(e.shape_id)
    holder := ss.GetShape(e.proto_shapes[0])
    if !rec.IsValid() || !holder.IsValid() || rec.realm_subspace != 0 || holder.realm_subspace != 0 ||
        ((rec.flags | holder.flags) & (shape.ShapeFlagDictionary | shape.ShapeFlagUnstable | shape.ShapeFlagExoticGet)) != 0 ||
        e.overflow_idx >= u32(holder.prop_count) || rec.internal_words != cell.CollectionWords {
        return false
    }
    proto := if rec.instance_type == cell.InstanceMap {
        realm.IntrinsicId.MapProto
    } else if rec.instance_type == cell.InstanceSet {
        realm.IntrinsicId.SetProto
    } else { return false }
    if rec.prototype != realm.EncodeIntrinsicProto(proto) { return false }
    loc := shape.ResolveSlot(&holder, e.overflow_idx)
    e.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(proto)) +% 1
    e.byte_off = if loc.is_inline { Trunc[u32](loc.inline_byte_offset) } else { 0 }
    e.overflow_idx = loc.overflow_slot_index
    return true
}

// ECMA-262 24.1.3.12 and 24.2.4.14.
LowEmitCollectionSize[V: ValidityCells](
    st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr,
    e: &ic.PropIcEntry, base: u32,
): layout.CompileError!bool {
    if e.proto_intrinsic == 0 || b.SiteHolds(helios_ir.CheckKind.Object) ||
        b.SiteHolds(helios_ir.CheckKind.Shape) || b.SiteHolds(helios_ir.CheckKind.Function) {
        return false
    }
    intr := u32(e.proto_intrinsic) -% 1
    is_map := intr == u32(realm.IntrinsicIndex(realm.IntrinsicId.MapProto))
    if !is_map && intr != u32(realm.IntrinsicIndex(realm.IntrinsicId.SetProto)) { return false }
    expected := LowFnIndexOf(base, if is_map { table.MapSizeOrdinal } else { table.SetSizeOrdinal })
    if expected == LowNoOrdinal || expected == 0 { return false }

    recv := try b.Reg(int(ins.operands[1].val))
    receiver := try LowUnwrapObjIndex(b, g, cells, recv)
    try LowGuardGetterShape(b, g, cells, receiver, e.shape_id)
    holder := try LowGuardGetterProto(b, g, cells, intr, e.proto_shapes[0])
    try LowGuardGetter(b, g, cells, holder, u64(e.byte_off), e.overflow_idx, expected)

    t := collections.OrderedLayout(is_map)
    blk := b.Block()
    data := try LowLoadField(g, blk, receiver, Trunc[u64](t.table), helios_ir.Rep.Index32)
    index := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[data])
    zero := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    absent := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[index, zero])
    empty := try g.AddBlock()
    present := try g.AddBlock()
    _ = try g.SetBranch(blk, absent, empty, present)
    st.preds.Clear()
    st.dest = Trunc[u32](ins.operands[0].val)
    try LowAddPred(st, empty, try LowWord(g, empty, word.BoxInt32(0)))
    b.SetBlock(present)
    try LowGuardGetterShape(b, g, cells, data, cell.InternalShapeOverflowStore)
    live := try LowLoadField(g, present, data, Trunc[u64](t.live), helios_ir.Rep.Int32)
    count := try g.Add(present, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[live])
    try LowAddPred(st, present, count)
    try LowJoin(st, b, g)
    return true
}
