// Why: Restricts writes to reserved frame registers (`rsp`, `rbp`, `r14`, `r15`) in guarded Helios/frame bodies while permitting fixed frame-setup sequences.
// What: `Asm.NewGuardedFrame`, `Enc.FrameSetBase`, `Enc.FrameAdjustSp`, `Enc.FrameRestoreSp`, and `Enc.FramePopBase`.
// How: Tracks `HrdEncoderMode` (`General`, `Stub`, `FrameGuard`) so `FrameGuard` blocks arbitrary reserved-register writes while still allowing `Asm` calls and explicit prologue/epilogue helpers (and denying frame helpers to stub mode).

import layout
import oct_platform.cpu

enum HrdEncoderMode: u8 {
    General
    Stub
    FrameGuard
}

HrdFrameRegister(r: Gpr): bool {
    return r == Gpr.Rsp || r == Gpr.Rbp || r == Gpr.R14 || r == Gpr.R15
}

/// The assembler for a Helios frame and its body. There is no operation to clear the guard.
export Asm.NewGuardedFrame(a: &Arena, features: cpu.FeatureSet): Asm {
    var code := Asm.NewFor(a, features)
    code.enc.mode = HrdEncoderMode.FrameGuard
    return code
}

// frame-forms lint limits these fixed shapes to the macro layer. IC templates cannot use them.
Enc.HrdFrameFormOk(mut self): bool {
    if self.IsStub() {
        self.Fail(Fault.PinnedWrite)
        return false
    }
    return true
}

/// `mov rbp, rsp` in Frame's prologue. A Helios prologue also enables the one-way guard on a generic assembler.
export Enc.FrameSetBase(mut self, helios: bool) {
    if self.HrdFrameFormOk() {
        if helios {
            self.mode = HrdEncoderMode.FrameGuard
        }
        self.RR(Width.W64, 0x89, u8(Gpr.Rsp), u8(Gpr.Rbp), false, 0, 0)
    }
}

/// `sub rsp, bytes` or `add rsp, bytes` after Frame's stack-depth checks.
export Enc.FrameAdjustSp(mut self, lower: bool, bytes: i32) {
    if !self.HrdFrameFormOk() {
        return
    }
    op := if lower { AluOp.Sub } else { AluOp.Add }
    if FitsI8(bytes) {
        self.RR(Width.W64, 0x83, u8(op), u8(Gpr.Rsp), false, i64(bytes), 1)
    } else {
        self.RR(Width.W64, 0x81, u8(op), u8(Gpr.Rsp), false, i64(bytes), 4)
    }
}

/// `lea rsp, [rbp + FrameCallerRbp]` in Frame's teardown.
export Enc.FrameRestoreSp(mut self) {
    if self.HrdFrameFormOk() {
        m := Mem.Plus(Gpr.Rbp, Trunc[i32](layout.FrameCallerRbp))
        self.RM(Width.W64, 0x8D, u8(Gpr.Rsp), &m, false, 0, 0)
    }
}

/// `pop rbp` in Frame's teardown.
export Enc.FramePopBase(mut self) {
    if self.HrdFrameFormOk() {
        self.OpReg(Width.W32, 0x58, Gpr.Rbp, false, 0, 0)
    }
}
