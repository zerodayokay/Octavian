// A checked receiver shape names its own immediate prototype. Its current
// shape tells us whether the selected slot still holds a data property.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_heap.cage
import oct_object.cell

LowReadPrototypeSlot(g: mut helios_ir.Graph, blk: helios_ir.BlockId, holder: helios_ir.NodeId, ent: &ic.PropIcEntry): layout.CompileError!helios_ir.NodeId {
    if ent.kind == ic.PropKindProtoOverflow {
        ov := try LowLoadField(g, blk, holder, cage.OffOverflow, helios_ir.Rep.Index32)
        off := cell.OverflowSlotOffset(ent.overflow_idx)
        return try LowLoadField(g, blk, ov, off, helios_ir.Rep.Tagged)
    }
    return try LowLoadField(g, blk, holder, u64(ent.byte_off), helios_ir.Rep.Tagged)
}

/// A single shape guard on the holder can prove this slot, provided the
/// receiver is known to store its immediate prototype as an object word.
export IsImmediatePrototypeSlot(ent: &ic.PropIcEntry): bool {
    if ent.holder_hops != 1 || ent.proto_intrinsic != 0 || ent.shape_id == 0 || ent.proto_shapes[0] == 0 {
        return false
    }
    if ent.kind == ic.PropKindProtoInline {
        return u64(ent.byte_off) >= cage.ObjectHeaderBytes && u64(ent.byte_off) + 8 <= u64(ent.cell_size)
    }
    return ent.kind == ic.PropKindProtoOverflow
}

LowReadObjectPrototype[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, ent: &ic.PropIcEntry): layout.CompileError!bool {
    // Keep changing sites on the guarded multi-arm path. A function's
    // lazy prototype, dictionary or exotic access still needs the runtime.
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Shape) ||
        b.SiteHolds(helios_ir.CheckKind.IcMiss) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) ||
        !IsImmediatePrototypeSlot(ent) || src.Exotic(ent.shape_id) || src.Exotic(ent.proto_shapes[0]) ||
        src.ShapeKind(ent.shape_id) != LowShapeKind.Ordinary || src.ShapeKind(ent.proto_shapes[0]) != LowShapeKind.Ordinary {
        return false
    }
    recv := try b.Reg(int(ins.operands[1].val))
    obj := try LowUnwrapObjIndex(b, g, cells, recv)
    recv_shape := try g.AddExtra(&[ent.shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, recv_shape)
    // Shape IDs are stable. The object word lives in the trusted table
    // and is never copied into the compiled code.
    proto := try g.AddImm(b.Block(), helios_ir.Op.LoadShapePrototype, helios_ir.Rep.Tagged, u64(ent.shape_id), helios_ir.NoInputs)
    try g.SetLocs(proto, helios_ir.LocSet.Empty())
    holder := try LowUnwrapObjIndex(b, g, cells, proto)
    holder_shape := try g.AddExtra(&[ent.proto_shapes[0]])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, holder, holder_shape)
    val := try LowReadPrototypeSlot(g, b.Block(), holder, ent)
    try b.SetReg(int(ins.operands[0].val), val)
    return true
}
