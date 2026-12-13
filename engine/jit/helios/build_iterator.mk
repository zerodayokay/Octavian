// A Lumen iterator record is three ordinary registers. Represent them
// separately so OSR and deoptimization share the interpreter's layout.
// The call result is a private pair at open and a single value at step.
// A handler sees done=true as soon as next() or return() can throw.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.closure

const IteratorCallFlags: u8 = helios_ir.CallMayCollect | helios_ir.CallMayRunScript | helios_ir.CallMayThrow

BldIterCall(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, inputs: []helios_ir.NodeId, dest: u32): layout.CompileError!helios_ir.NodeId {
    return try b.Call(g, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)), inputs, IteratorCallFlags, dest)
}

BldIterConst(b: &Builder, g: mut helios_ir.Graph, v: word.Value): layout.CompileError!helios_ir.NodeId {
    return try g.AddImm(b.Block(), helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, v, helios_ir.NoInputs)
}

BldIterOpen(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!void {
    rec := int(ins.operands[0].val)
    src := try b.Reg(int(ins.operands[1].val))
    // Placeholders for the two implicit writes in the lazy frame state.
    // The native exit reconstructs both from the checked pair before Ray.
    undef := try BldIterConst(&*b, g, word.Undefined)
    f := try BldIterConst(&*b, g, word.False)
    if rec < 0 || rec + 2 >= b.regs.Len() {
        fail BldBad()
    }
    prev_next := b.regs[rec + 1]
    prev_done := b.regs[rec + 2]
    try b.InitReg(rec + 1, undef)
    try b.InitReg(rec + 2, f)
    _ = try b.LazyState(g, Trunc[u32](rec))
    // The exception path of GetIterator performs no register writes.
    try b.InitReg(rec + 1, prev_next)
    try b.InitReg(rec + 2, prev_done)
    pair := try BldIterCall(b, g, ins, &[src], Trunc[u32](rec))
    idx := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[pair])
    for i in 0..2 {
        off := closure.CaptureListBytes(Trunc[u32](i))
        value := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, &[idx])
        try g.SetLocs(value, helios_ir.LocSet.Empty())
        try b.SetReg(rec + i, value)
    }
    try b.SetReg(rec + 2, f)
}

BldIterStep(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!void {
    dst := int(ins.operands[0].val)
    rec := int(ins.operands[1].val)
    if dst >= rec && dst <= rec + 2 {
        fail BldUnsupported()
    }
    inputs := [try b.Reg(rec), try b.Reg(rec + 1), try b.Reg(rec + 2)]
    // Exceptional edges use the cursor before the buffered writes.
    t := try BldIterConst(&*b, g, word.True)
    try b.InitReg(rec + 2, t)
    v := try BldIterCall(b, g, ins, &inputs, Trunc[u32](dst))
    blk := b.Block()
    end := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Hole)), &[v])
    done := try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[end])
    undef := try BldIterConst(&*b, g, word.Undefined)
    value := try g.Add(blk, helios_ir.Op.Select, helios_ir.Rep.Tagged, &[end, undef, v])
    try b.SetReg(rec + 2, done)
    try b.SetReg(dst, value)
}

BldIterClose(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!void {
    rec := int(ins.operands[0].val)
    inputs := [try b.Reg(rec), try b.Reg(rec + 2)]
    t := try BldIterConst(&*b, g, word.True)
    try b.InitReg(rec + 2, t)
    _ = try BldIterCall(b, g, ins, &inputs, helios_ir.NoReg)
}

BldGetPending(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!void {
    kind := int(ins.operands[0].val)
    dst := int(ins.operands[1].val)
    if kind == dst {
        fail BldUnsupported()
    }
    // The completion kind is statically Throw. Only the value is a
    // dynamic result that a lazy post-call exit needs to reconstruct.
    k := try BldIterConst(&*b, g, word.BoxInt32(lumen.CompletionThrow))
    try b.InitReg(kind, k)
    v := try b.Call(g, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)), helios_ir.NoInputs,
        helios_ir.CallMayCollect | helios_ir.CallMayBreakAssumption, Trunc[u32](dst))
    try b.SetReg(dst, v)
}
