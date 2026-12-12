// Why: A fixed view's loop bound should not need a call on every trip.
// What: Inline the standard TypedArray length accessor for its two-hop
// intrinsic prototype chain. All other accessors use ordinary GetNamed.
// How: Guard both shapes and the current getter. A shape alone cannot
// detect replacement of one getter by another with the same attributes.

import helios_ir
import layout
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_exec.ic
import oct_front.lumen
import oct_heap.cage
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape

/// Expected intrinsic path and receiver layout. Contains no heap pointers.
export struct LowViewLength {
    /// TypedArray instance shape, including its prototype.
    export receiver: u32
    /// ArrayBuffer shape. Shared buffers have a different metadata layout.
    export backing: u32
    /// Intrinsic index of the concrete prototype, e.g. Uint8Array.prototype.
    export concrete: u32
    /// Shape of that concrete prototype.
    export middle: u32
    /// Shape of %TypedArray.prototype%.
    export holder: u32
    /// AccessorPair slot on the holder.
    export slot: shape.SlotLocation
    /// Function index of the expected getter.
    export getter: u32
}

// As for ordinary intrinsic property loads, only the primary realm has
// the statically known prototype addresses required by LoadIntrinsic.
IntrinsicViewLength(src: &LowClusterSource, key_atom: u32, e: &ic.PropIcEntry): ?LowViewLength {
    if src.realm_id != 1 || key_atom == 0 || key_atom != src.length_atom || src.view_length_fn == 0 ||
        e.kind != ic.PropKindViewGetter || e.holder_hops != 2 || !src.IsArrayBufferShape(e.target_shape_id) {
        return none
    }
    ss := src.shapes else { return none }
    rec := ss.GetShape(e.shape_id)
    middle := ss.GetShape(e.proto_shapes[0])
    holder := ss.GetShape(e.proto_shapes[1])
    if !rec.IsValid() || !middle.IsValid() || !holder.IsValid() || !cell.IsTypedArrayType(rec.instance_type) ||
        rec.realm_subspace != 0 || middle.realm_subspace != 0 || holder.realm_subspace != 0 ||
        ((rec.flags | middle.flags | holder.flags) & (shape.ShapeFlagDictionary | shape.ShapeFlagUnstable)) != 0 ||
        ((middle.flags | holder.flags) & shape.ShapeFlagExoticGet) != 0 ||
        middle.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.TypedArrayProto) ||
        e.overflow_idx >= u32(holder.prop_count) {
        return none
    }
    concrete := realm.DecodeIntrinsicProto(rec.prototype) else { return none }
    return some(LowViewLength(
        receiver: e.shape_id, backing: e.target_shape_id, concrete: u32(realm.IntrinsicIndex(concrete)),
        middle: e.proto_shapes[0], holder: e.proto_shapes[1], slot: shape.ResolveSlot(&holder, e.overflow_idx),
        getter: src.view_length_fn,
    ))
}

LowGuardGetterShape[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, obj: helios_ir.NodeId, sid: u32): layout.CompileError!void {
    extra := try g.AddExtra(&[sid])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, extra)
}

LowGuardGetterProto[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, intr: u32, sid: u32): layout.CompileError!helios_ir.NodeId {
    val := try g.AddImm(b.Block(), helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, u64(intr), helios_ir.NoInputs)
    try g.SetLocs(val, helios_ir.LocSet.Empty())
    obj := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[val])
    try LowGuardGetterShape(b, g, cells, obj, sid)
    return obj
}

// Inspect the current accessor pair even when its holder kept the same shape.
// An inline byte offset of zero denotes an overflow slot.
LowGuardGetter[V: ValidityCells](
    b: mut Builder, g: mut helios_ir.Graph, cells: &V, holder: helios_ir.NodeId, inline_off: u64,
    overflow_index: u32, expected: u32,
): layout.CompileError!void {
    pair_word := if inline_off != 0 {
        try LowLoadField(g, b.Block(), holder, inline_off, helios_ir.Rep.Tagged)
    } else {
        ov := try LowLoadField(g, b.Block(), holder, cage.OffOverflow, helios_ir.Rep.Index32)
        try LowLoadField(g, b.Block(), ov, cell.OverflowSlotOffset(overflow_index), helios_ir.Rep.Tagged)
    }
    pair := try LowUnwrapObjIndex(b, g, cells, pair_word)
    try LowGuardGetterShape(b, g, cells, pair, u32(cell.InstanceInternalAccessorPair))
    getter := try LowLoadField(g, b.Block(), pair, prop.OffGetter, helios_ir.Rep.Tagged)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, getter, u64(expected))
}

// ECMA-262 23.2.3.21 get %TypedArray%.prototype.length (sec-get-%typedarray%.prototype.length)
LowEmitViewLength[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, info: &LowViewLength): layout.CompileError!bool {
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Shape) ||
        b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    recv := try b.Reg(int(ins.operands[1].val))
    receiver := try LowUnwrapObjIndex(b, g, cells, recv)
    try LowGuardGetterShape(b, g, cells, receiver, info.receiver)
    _ = try LowGuardGetterProto(b, g, cells, info.concrete, info.middle)
    base := u32(realm.IntrinsicIndex(realm.IntrinsicId.TypedArrayProto))
    holder := try LowGuardGetterProto(b, g, cells, base, info.holder)
    inline_off := if info.slot.is_inline { info.slot.inline_byte_offset } else { u64(0) }
    try LowGuardGetter(b, g, cells, holder, inline_off, info.slot.overflow_slot_index, info.getter)

    // Reject both detached and resizable buffers. A fixed-length view of
    // a resizable buffer can be out of bounds despite a nonzero length.
    buf_word := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, typedarray.OffTaBuffer, &[receiver])
    try g.SetLocs(buf_word, helios_ir.LocSet.BufferState())
    buf := try LowUnwrapObjIndex(b, g, cells, buf_word)
    try LowGuardGetterShape(b, g, cells, buf, info.backing)
    meta := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Word64, buffer.OffBufferMeta, &[buf])
    try g.SetLocs(meta, helios_ir.LocSet.BufferState())
    mask := try g.AddImm(b.Block(), helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, buffer.FlagBufferDetached | buffer.FlagBufferResizable, helios_ir.NoInputs)
    bits := try g.Add(b.Block(), helios_ir.Op.Word64And, helios_ir.Rep.Word64, &[meta, mask])
    zero := try g.AddImm(b.Block(), helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    fixed := try g.Add(b.Block(), helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[bits, zero])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, fixed, 0)
    length := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaArrayLength, &[receiver])
    try g.SetLocs(length, helios_ir.LocSet.BufferState())
    limit := try g.AddImm(b.Block(), helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, LowMaxU32Word, helios_ir.NoInputs)
    fits := try g.Add(b.Block(), helios_ir.Op.Word64Le, helios_ir.Rep.Bit, &[length, limit])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, fits, 0)
    lo := try g.Add(b.Block(), helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, &[length])
    n := try g.Add(b.Block(), helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[lo])
    result := try g.Add(b.Block(), helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, &[n])
    try b.SetReg(int(ins.operands[0].val), result)
    return true
}
