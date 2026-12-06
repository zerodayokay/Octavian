// Why: Tests `Asm.NewGuardedFrame` enforcement against reserved-register writes while preserving `rbx` and privileged frame-setup forms.
// What: Unit tests verifying guarded frame register refusal across all forms, allowed `rbx`/call/memory ops, refused `Switch` clean rollback, and stub-mode isolation of frame helpers.
// How: Sweeps `tests_forms.mk` tables over `rsp`, `rbp`, `r14`, and `r15` inside guarded assemblers and asserts sticky `Fault.PinnedWrite` with zero emitted bytes on violations.

import oct_platform.cpu

test "masm_x64 L-420 R3: guarded bodies refuse explicit reserved register writes at every width" (sys: &System) {
    a := sys.arena
    fs := try AllForms(a)
    features := cpu.FeatureSet.V3
    for reg in [Gpr.Rsp, Gpr.Rbp, Gpr.R14, Gpr.R15] {
        m := Mem.At(reg)
        for w in AllWidths {
            for f in fs.rr.Items() {
                if f.WidthOk(w) {
                    var code := Asm.NewGuardedFrame(a, features)
                    f.Emit(mut code.enc, w, reg, Gpr.Rax)
                    Assert(Obeys(&code.enc, f.WritesFirst()))
                    code = Asm.NewGuardedFrame(a, features)
                    f.Emit(mut code.enc, w, Gpr.Rax, reg)
                    Assert(Obeys(&code.enc, f.WritesSecond()))
                }
            }
            for f in fs.rm.Items() {
                if f.WidthOk(w) {
                    var code := Asm.NewGuardedFrame(a, features)
                    f.Emit(mut code.enc, w, reg, m)
                    Assert(Obeys(&code.enc, f.Writes()))
                }
            }
            for f in fs.mr.Items() {
                if f.WidthOk(w) {
                    var code := Asm.NewGuardedFrame(a, features)
                    f.Emit(mut code.enc, w, m, reg)
                    Assert(Obeys(&code.enc, f.Writes()))
                }
            }
            for f in fs.imm.Items() {
                if f.WidthOk(w) {
                    var code := Asm.NewGuardedFrame(a, features)
                    f.EmitR(mut code.enc, w, reg, StubImm)
                    Assert(Obeys(&code.enc, f.WritesReg()))
                }
            }
            for f in fs.one.Items() {
                if f.WidthOk(w, false) {
                    var code := Asm.NewGuardedFrame(a, features)
                    f.EmitR(mut code, w, reg)
                    Assert(Obeys(&code.enc, f.WritesReg()))
                }
            }
        }
        var code := Asm.NewGuardedFrame(a, features)
        code.enc.PopR(reg)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.BtrRI(Width.W64, reg, 1)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.MovImm32(RelocKind.Imm32CodeObject, reg, 1)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.MovImm64(reg, 0x1_0000_0000)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.MovdRX(Width.W64, reg, Xmm.X0)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.VmovdRX(Width.W64, reg, Xmm.X0)
        Assert(Obeys(&code.enc, true))
        code = Asm.NewGuardedFrame(a, features)
        code.enc.AndnRRR(Width.W64, reg, Gpr.Rax, Gpr.Rcx)
        Assert(Obeys(&code.enc, true))
    }
}

test "masm_x64 L-420 R3: Helios keeps rbx, addressing through pinned bases and calls" (sys: &System) {
    var code := Asm.NewGuardedFrame(sys.arena, cpu.FeatureSet.Baseline)
    code.enc.MovRR(Width.W64, Gpr.Rbx, Gpr.Rsp)
    code.enc.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.Rbp))
    code.enc.MovMR(Width.W64, Mem.At(Gpr.R14), Gpr.R15)
    code.CallR(Gpr.Rax)
    code.CallM(Mem.At(Gpr.R15))
    Assert(Emitted(&code.enc, b"\x48\x89\xE3\x48\x8B\x45\x00\x4D\x89\x3E\xFF\xD0\x41\xFF\x17"))
    at := code.enc.Offset()
    code.enc.MovRI(Width.W8, Gpr.Rsp, 42)
    code.enc.FrameRestoreSp()
    code.CallR(Gpr.Rax)
    code.enc.Finish() else {}
    Assert(code.enc.Failure() == Fault.PinnedWrite && code.enc.Offset() == at && code.enc.Bytes().Len() == 0)
}

test "masm_x64 L-420 R3: a refused switch emits no bounds check or jump table" (sys: &System) {
    a := sys.arena
    for reg in [Gpr.Rsp, Gpr.Rbp, Gpr.R14, Gpr.R15] {
        var code := Asm.NewGuardedFrame(a, cpu.FeatureSet.Baseline)
        target := code.enc.NewLabel()
        _ = code.enc.Switch(Gpr.Rax, reg, Gpr.Rdx, [target][..], target)
        Assert(Obeys(&code.enc, true) && code.enc.sites.tables.Len() == 0)
        code = Asm.NewGuardedFrame(a, cpu.FeatureSet.Baseline)
        fallback := code.enc.NewLabel()
        _ = code.enc.Switch(Gpr.Rax, Gpr.Rcx, reg, [fallback][..], fallback)
        Assert(Obeys(&code.enc, true) && code.enc.sites.tables.Len() == 0)
    }
}

test "masm_x64 L-420 R3: privileged frame forms cannot bypass IC stub mode" (sys: &System) {
    a := sys.arena
    var e := Enc.NewStub(a)
    e.FrameSetBase(true)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.FrameAdjustSp(true, 8)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.FrameRestoreSp()
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.FramePopBase()
    Assert(Obeys(&e, true))
}
