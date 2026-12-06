// Why: Verifies generated Glint singleton emitters and full Spectrum opcode dispatch coverage.
// What: Unit test asserting byte-exact emission, disassembly, emulated execution for `LdUndef`/`LdNull`/`LdFalse`/`LdTrue`/`LdHole`, and `OpCount - 9` coverage.
// How: Emits each singleton load inside a minimal Glint frame, checks the 14-byte instruction pair and disassembly, executes via `masm.DrvCheckGlintExecution`, and counts non-driver ops in `LookupGlintEmitter`.

import layout
import oct_front.spectrum.ops
import oct_heap.word
import masm
import masm_x64

test "Glint generated singleton emitters load fixed words and write the decoded destination" (sys: &System) {
    a := sys.arena
    all := [ops.Op.LdUndef, ops.Op.LdNull, ops.Op.LdFalse, ops.Op.LdTrue, ops.Op.LdHole]
    words := [word.Undefined, word.Null, word.False, word.True, word.Hole]
    for i in 0..all.Len() {
        emit := LookupGlintEmitter(all[i]).Must()
        var g := masm.Glint.New(a)
        g.RecordGlintScriptConstants()
        frame_size := masm.GlintFrameSize(0)
        g.Prologue(3, frame_size)
        paths := g.EmitGlintPrologueBody(5, 2, 1, 1)
        var operands := masm.Operands.New(0, g.NewLabel())
        operands.cell[0] = Trunc[i32](layout.LumenArgs)
        start := g.Offset()
        emit(mut g, operands)
        end := g.Offset()
        g.ReturnGlintCell(operands.cell[0])
        g.Bind(operands.sentinel)
        g.EmitGlintPrologueSlow(&paths, 1, 1)
        g.Tail()
        try g.Finish()
        Assert(g.GlintScriptConstants().Len() == 0)

        // movabs rax, imm64 (10 bytes) and mov [rbx + disp8], rax (4 bytes).
        body := g.Bytes()[start..end]
        Assert(body.Len() == 14)
        listing := try masm_x64.Disassemble(sys, body, false)
        Assert(listing.found || !masm_x64.ObjdumpRequired(sys))
        if listing.found {
            lines := try masm_x64.Instructions(a, listing.text)
            Assert(lines.Len() == 2)
            Assert(lines.Items()[0].StartsWith("movabs\trax,"))
            Assert(lines.Items()[1] == "mov\tqword ptr [rbx + 0x40], rax")
        }
        try masm.DrvCheckGlintExecution(a, g.Bytes(), g.Relocs(), frame_size, 1, 1, 1, 1, words[i])
    }
    var supported := 0
    for op in ops.AllOps {
        if LookupGlintEmitter(op).IsSome() {
            supported += 1
        }
    }
    // Every Spectrum op except the 9 driver-owned control/call opcodes has a generated emitter.
    Assert(supported == ops.OpCount - 9)
}
