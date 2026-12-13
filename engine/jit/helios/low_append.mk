// Why: Writing the next packed element is common in loops which reuse
// an array. A full backing store only needs one ordinary growing write.
// What: Specialize packed keyed appends and one-argument Array.push.
// How: Recheck both prototype stores and both lengths. Keep growth and
// in-bounds overwrites on the full SetKeyed path, with a join afterwards.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_object.elements
import oct_object.realm

// Index additions need not change a prototype's shape. A nonzero store
// therefore ends this specialization, even if the shape still matches.
LowEmptyPrototype[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, id: realm.IntrinsicId, sid: u32): layout.CompileError!void {
    blk := b.Block()
    p := try g.AddImm(blk, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, u64(realm.IntrinsicIndex(id)), helios_ir.NoInputs)
    try g.SetLocs(p, helios_ir.LocSet.Empty())
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p])
    set := try g.AddExtra(&[sid])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, set)
    cur := b.Block()
    store := try LowLoadField(g, cur, obj, cage.OffElements, helios_ir.Rep.Index32)
    bits := try g.Add(cur, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[store])
    zero := try g.AddImm(cur, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    empty := try g.Add(cur, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[bits, zero])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, empty, 0)
}

// Before entry, shape and elements guards prove an extensible array
// with writable length and an existing packed store. All checks
// precede the first write. No script or collection between the stores.
LowPackedAppend[V: ValidityCells](
    st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr,
    hint: &ic.PackedPush, obj: helios_ir.NodeId, elems: helios_ir.NodeId,
    idx: helios_ir.NodeId, val: helios_ir.NodeId, len_i: helios_ir.NodeId,
): layout.CompileError!void {
    try LowEmptyPrototype(b, g, cells, realm.IntrinsicId.ArrayProto, hint.array_proto)
    try LowEmptyPrototype(b, g, cells, realm.IntrinsicId.ObjectProto, hint.object_proto)
    blk := b.Block()
    arr_len := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, elements.OffArrayLength, &[obj])
    try g.SetLocs(arr_len, helios_ir.LocSet.Lengths())
    key := try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[idx])
    same := try g.Add(blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[arr_len, key])
    end := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[len_i, idx])
    append := try g.Add(blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, &[same, end])
    start := try LowLoadField(g, blk, elems, elements.OffStoreStart, helios_ir.Rep.Int32)
    zero := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    aligned := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[start, zero])
    cap_i := try LowLoadField(g, blk, elems, elements.OffStoreCapacity, helios_ir.Rep.Int32)
    cap := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[cap_i])
    index := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[idx])
    room := try g.Add(blk, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, &[index, cap])
    fits := try g.Add(blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, &[room, aligned])
    hot := try g.Add(blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, &[fits, append])
    fast := try g.AddBlock()
    slow := try g.AddBlock()
    _ = try g.SetBranch(blk, hot, fast, slow)
    st.preds.Clear()
    push := ins.op == ops.Op.Call
    st.dest = if push { Trunc[u32](ins.operands[0].val) } else { helios_ir.NoReg }
    b.SetBlock(fast)
    cap_w := try g.Add(fast, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, &[cap])
    masked := try LowMaskElemIdx(&*b, g, fast, idx, cap_w)
    // The dense store capacity is bounded below the positive Int32 limit.
    one := try g.AddImm(fast, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    next := try g.Add(fast, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[idx, one])
    word_len := try g.Add(fast, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[next])
    slot := try g.AddImm(fast, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(hint.kind), &[elems, masked, val])
    try g.SetLocs(slot, helios_ir.LocSet.Elements(hint.kind))
    if g.RepOf(val).IsReference() {
        try g.SetFlags(slot, helios_ir.StoreBarrier)
    }
    tail := try g.AddImm(fast, helios_ir.Op.StoreField, helios_ir.Rep.None, elements.OffStoreLength, &[elems, next])
    try g.SetLocs(tail, helios_ir.LocSet.Lengths())
    update := try g.AddImm(fast, helios_ir.Op.StoreField, helios_ir.Rep.None, elements.OffArrayLength, &[obj, word_len])
    try g.SetLocs(update, helios_ir.LocSet.Lengths())
    try g.SetFlags(update, helios_ir.StoreBarrier)
    try LowAddPred(st, fast, if push { word_len } else { helios_ir.NoNode })
    b.SetBlock(slow)
    if push {
        st.args.Clear()
        st.args.Push(try b.Reg(int(ins.operands[1].val))) else { fail LowOom() }
        st.args.Push(try b.Reg(int(ins.operands[2].val))) else { fail LowOom() }
        st.args.Push(try b.Reg(int(ins.operands[3].val))) else { fail LowOom() }
        flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
        c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(LowHostBuiltinDirect), st.args.Items(), flags, st.dest)
        try LowAddPred(st, b.Block(), c)
    } else {
        try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)))
    }
    try LowJoin(st, b, g)
}

// Only installed native push, never a lookalike. Check that every guard
// can be emitted before adding a node or modifying the builder's block.
LowTryPush[S: LowSource, V: ValidityCells](
    st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr,
    callee: helios_ir.NodeId, target: u32,
): layout.CompileError!bool {
    hint := src.PackedPushSite() else { return false }
    if hint.sid == 0 || hint.array_proto == 0 || hint.object_proto == 0 ||
        (hint.kind != elements.KindPackedInt32 && hint.kind != elements.KindPackedRef32 && hint.kind != elements.KindPackedAny) ||
        src.ShapeKind(hint.sid) != LowShapeKind.Array || src.Exotic(hint.sid) ||
        b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.Shape) ||
        b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Int32) ||
        b.SiteHolds(helios_ir.CheckKind.ElementsKind) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) { return false }
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(target))
    return try LowEmitDenseArrayKeyed(st, b, g, cells, ins, &hint, true, true)
}
