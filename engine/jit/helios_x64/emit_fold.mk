// Why: provides a self-contained diagnostic x86-64 code emitter for call-free constant
// fold outputs without exposing publishable runtime metadata or heap provenance.
// What: EmitWitness and EmitFoldWitness(f, al, index, a).
// How: validates the two-block constant-return shape and canonical scalar word via
// EmitFoldShape, emits a Helios prologue/tail witness, and returns raw bytes and labels.

import helios_ir
import layout
import oct_heap.word
import oct_platform.cpu
import masm
import masm_x64

/// Final code and label offsets for disassembly, not a publishable code object. This witness omits production
/// metadata and uses diagnostic, non-collecting limit/depth tails in place of the runtime paths.
export view struct EmitWitness {
    export bytes: []u8
    export entry_jump: int
    export body: int
    export return_jump: int
    export epilogue: int
}

/// Emits the call-free selected constant-return witness using matching `f` and `al` from selection.
/// Only scalar JS values without heap references are eligible for a literal return.
/// No code pointer, dependencies, relocation records, stack maps, or unwind data can leave through this API.
export EmitFoldWitness(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, index: u32, a: &Arena): layout.CompileError!EmitWitness from a {
    (ret, bits: _) := try EmitFoldShape(f, al)
    var code := masm.HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var frame := masm.Frame.New(layout.FrameKindHelios)
    // Two fixed homes plus a padding word below the descriptor, so the body has 16-byte-aligned rsp.
    frame_size := layout.FrameDescriptor - layout.HeliosClosure + layout.FrameWordBytes
    frame.Prologue(mut code, index, frame_size)
    EmitFoldHomes(mut code.enc)

    entry_jump := code.enc.NewLabel()
    body := code.enc.NewLabel()
    return_jump := code.enc.NewLabel()
    exit := frame.Exit()
    code.enc.Bind(entry_jump)
    code.enc.JmpRelax(body)
    code.enc.Bind(body)
    try EmitFoldReturn(mut code.enc, f, al, ret)
    code.enc.Bind(return_jump)
    code.enc.JmpRelax(exit)
    frame.TailWitness(mut code)
    try code.enc.Finish()
    rs := code.enc.Relocs()
    if rs.Len() != 1 || rs[0].kind != masm_x64.RelocKind.Imm32CodeObject || rs[0].arg != index {
        fail layout.CompileError.Internal()
    }
    var bytes := a.Slice[u8](code.enc.CodeLen()) else { fail helios_ir.LimitError() }
    (mut bytes[..]).CopyFrom(code.enc.Bytes()[0..code.enc.CodeLen()])
    return EmitWitness(
        bytes: bytes[..],
        entry_jump: code.enc.LabelOffset(entry_jump) else { fail layout.CompileError.Internal() },
        body: code.enc.LabelOffset(body) else { fail layout.CompileError.Internal() },
        return_jump: code.enc.LabelOffset(return_jump) else { fail layout.CompileError.Internal() },
        epilogue: code.enc.LabelOffset(exit) else { fail layout.CompileError.Internal() },
    )
}

// Emit the selected definition or allocation move after EmitFoldShape has certified it.
EmitFoldReturn(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ret: u32): layout.CompileError!void {
    if ret == 2 {
        try IselEncode(e, f, 1)
    } else {
        try IselEncMove(e, f, al.MovesAt(helios_ir.PointBefore(ret))[0])
    }
}

// Leave the caller's args-only Lumen frame unchanged. This witness reads no `this` or args.
EmitFoldHomes(e: mut masm_x64.Enc) {
    rax := masm_x64.Gpr.Rax
    rbx := masm_x64.Gpr.Rbx
    rbp := masm_x64.Gpr.Rbp
    w := masm_x64.Width.W64
    e.MovRR(w, rax, rbx)
    e.AluRM(masm_x64.AluOp.Sub, w, rax, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxVmBase)))
    e.MovMR(w, masm_x64.Mem.Plus(rbp, Trunc[i32](layout.HeliosLumenOffset)), rax)
    e.MovRM(w, rax, masm_x64.Mem.Plus(rbx, Trunc[i32](layout.LumenCallee)))
    e.MovMR(w, masm_x64.Mem.Plus(rbp, Trunc[i32](layout.HeliosClosure)), rax)
}

// OCT: allow only one tagged result from a selected mov or a rematerializing move until full call-macro
// ABI and frame verification is wired here.
EmitFoldShape(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc): layout.CompileError!(ret: u32, bits: u64) {
    bad := layout.CompileError.Internal()
    if !f.IsFinished() || f.BlockCount() != 2 || f.EdgeCount() != 1 || !al.MatchesDimensions(f) {
        fail bad
    }
    if al.ExitCount() != 0 || al.RematCount() != 0 || al.FrameSlots() != 0 {
        fail bad
    }
    ent := f.BlockAt(0)
    body := f.BlockAt(1)
    edge := f.EdgeAt(0)
    if ent.nparams != 0 || body.nparams != 0 || ent.ninsts != 1 || body.ninsts < 1 || body.ninsts > 2 || edge.from != 0 || edge.to != 1 || al.EdgeMoves(0).Len() != 0 {
        fail bad
    }
    ret := body.insts_at + body.ninsts - 1
    for i in 0..(ret + 1) {
        ins := f.InstAt(i)
        flags := if i == 0 || i == ret { helios_ir.InstTerminator } else { 0 }
        if ins.flags != flags || !ins.clobbers.IsEmpty() || ins.state != helios_ir.NoFrameState || al.HasStackMap(i) || al.MovesAt(helios_ir.PointAfter(i)).Len() != 0 {
            fail bad
        }
        if (i != ret || ret == 2) && al.MovesAt(helios_ir.PointBefore(i)).Len() != 0 {
            fail bad
        }
    }
    jump := f.InstAt(0)
    end := f.InstAt(ret)
    if jump.op != u16(MopX64.Jmp) || jump.imm != 0 || jump.nops != 0 || end.op != u16(MopX64.Return) || end.imm != 0 || end.nops != 1 {
        fail bad
    }
    use := f.Operands(ret)[0]
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    if use.kind != helios_ir.OperandKind.Use || use.pos != helios_ir.OperandPos.Early || use.aux != 0 || use.constraint != helios_ir.Constraint.Fixed || !use.loc.Same(rax) || !al.OperandLoc(f, ret, 0).Same(rax) {
        fail bad
    }
    v := f.VregAt(use.vreg)
    if v.rep != helios_ir.Rep.Tagged || int(v.konst) >= f.ConstCount() {
        fail bad
    }
    constant := f.ConstAt(v.konst)
    // A representation is not proof of the value itself. No reference, internal special or sentinel may
    // appear as a hot return, and a referenced value would need provenance the witness does not carry.
    w := constant.bits
    if constant.rep != v.rep || !(word.IsInt32(w) || word.IsValidBoxedDouble(w) || word.IsUndefinedOrNull(w) || word.IsBoolean(w)) {
        fail bad
    }
    if ret == 2 {
        mov := f.InstAt(1)
        if mov.op != u16(MopX64.Mov64I) || mov.nops != 1 || mov.imm != constant.bits {
            fail bad
        }
        def := f.Operands(1)[0]
        if def.kind != helios_ir.OperandKind.Def || def.vreg != use.vreg || def.pos != helios_ir.OperandPos.Late || def.aux != 0 || def.constraint != helios_ir.Constraint.Fixed || !def.loc.Same(rax) || !al.OperandLoc(f, 1, 0).Same(rax) {
            fail bad
        }
    } else {
        ms := al.MovesAt(helios_ir.PointBefore(ret))
        if ms.Len() != 1 || !ms[0].src.Same(helios_ir.Location.OfConst(v.konst)) || !ms[0].dst.Same(rax) || ms[0].rep != helios_ir.Rep.Tagged {
            fail bad
        }
    }
    return (ret: ret, bits: w)
}
