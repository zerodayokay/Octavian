// Why: Generated code calls fixed runtime shims through the code region's shim table while enforcing Win64 stack alignment, exit-record publication, and sentinel propagation.
// What: `Frame.CallShim`, `Frame.SentinelTest`, `Glint.CallShim`, and `Glint.SentinelTest`.
// How: Checks 16-byte static stack alignment and ABI shadow space below fixed frame slots, stores `exit_fp`/`exit_pc` (and `lumen_fp` for Glint) before safepoint/throwing shims, calls `[rip + ShimSlot(id)]`, and tests `rax >= -2` when the shim may throw.

import layout
import oct_heap.word
import masm_x64

// Shim call sequence (`Frame.CallShim` and `Glint.CallShim`):
//     mov   [r15 + exit_fp], rbp            ; the exit record, only before a call that may collect or run script
//     lea   rax, [rip + ret]                ;   two stores and one lea
//     mov   [r15 + exit_pc], rax
//     mov   rax, [rbp - 16]                 ; Glint's body only: its Lumen frame offset to cx.lumen_fp
//     mov   [r15 + lumen_fp], rax
//     mov   rcx, r15                        ; argument 0, cx (Win64; arguments 1 to 3 loaded by caller)
//     call  [rip + ShimSlot(id)]            ; filled at install
//   ret:
//     cmp   rax, -2                         ; only after a call that may throw: EXC or TERM
//     jae   sentinel
// Alignment: the call is emitted only where the static stack depth is 0 mod 16, so rsp is 16-aligned at
// the `call`; the 32 bytes at rsp are the callee's shadow space, kept free at the bottom of the frame.
// The body check keeps those bytes clear of fixed slots; the tier keeps them clear of additional spills
// and saved registers. The depth is never adjusted by push/pop pairs around a call.

/// Emits a call of shim `id` at the frame's static depth, with the exit record, the stores and the sentinel test
/// its declared effects require: `sentinel` is where an `EXC` or `TERM` answer jumps, given exactly when the shim
/// may throw. Refused (`BadForm`), with nothing emitted, before the prologue, at an unaligned static depth or one
/// without room for shadow space below the fixed slots, or when `sentinel` disagrees with the effects.
/// Returns the label bound at the return address, the pc a
/// stack map is keyed on. Clobbers rax, rcx, the caller-saved registers (Win64) and the flags. O(1).
export Frame.CallShim(&self, code: mut masm_x64.Asm, id: ShimId, sentinel: ?Label): Label {
    return self.CallShimWith(code, id, id.Effects(), sentinel)
}

// Frame.CallShimWith is CallShim with explicit effects rather than reading the table (used for planted test shims).
Frame.CallShimWith(&self, code: mut masm_x64.Asm, id: ShimId, eff: ShimEffects, sentinel: ?Label): Label {
    if !self.CallBodyReady(self.sp_off) || eff.may_throw != sentinel.IsSome() {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    lumen := if self.kind == layout.FrameKindGlint { some(Trunc[i32](layout.GlintLumenOffset)) } else { none }
    return CallShimSeq(code, self.sp_off, id, eff, lumen, sentinel)
}

// CallShimSeq emits the shim call at static depth `depth` (rbp - rsp), refusing a depth that is not 0 mod 16.
// `lumen` is the rbp displacement of the frame's Lumen offset slot when the call stores it to cx.lumen_fp (Glint's
// body). Helios and the prologue slow paths keep the caller's cx.lumen_fp from the frame push.
// A missing `sentinel` omits the test. The public macros check it against the effects, and a prologue slow path
// may return the shim's answer directly to its caller.
CallShimSeq(code: mut masm_x64.Asm, depth: int, id: ShimId, eff: ShimEffects, lumen: ?i32, sentinel: ?Label): Label {
    ret := code.enc.NewLabel()
    if depth % CallAlign != 0 {
        code.enc.Refuse(Fault.BadForm)
        return ret
    }
    if eff.NeedsExitRecord() {
        CallExitRecord(mut code.enc, ret, lumen)
    }
    code.enc.MovRR(Width.W64, Gpr.Rcx, Gpr.R15)
    code.CallShim(id.Slot())
    code.enc.Bind(ret)
    if s := sentinel {
        CallSentinelJump(mut code.enc, s)
    }
    return ret
}

// The stack alignment at every call from generated code.
const CallAlign: int = 16

// The fixed slots every body of this kind has. Entry-specific or allocator-owned slots also stay above shadow
// space, as part of the caller's frame layout.
Frame.CallFixedBottom(&self): int {
    if self.kind == layout.FrameKindGlint {
        return layout.GlintStubR7
    }
    if self.kind == layout.FrameKindHelios {
        return layout.HeliosClosure
    }
    return layout.FrameDescriptor
}

// The static stack at a body call can hold the ABI shadow space below the fixed slots, with aligned rsp.
Frame.CallBodyReady(&self, depth: int): bool {
    return self.frame_size != 0 && depth % CallAlign == 0 && depth >= ShimShadowBytes - self.CallFixedBottom()
}

// CallExitRecord stores the exit record, rbp to cx.exit_fp and the return pc to cx.exit_pc, and, with a slot,
// the frame's Lumen offset to cx.lumen_fp. Clobbers rax.
CallExitRecord(e: mut masm_x64.Enc, ret: Label, lumen: ?i32) {
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxExitFp)), Gpr.Rbp)
    e.Lea(Width.W64, Gpr.Rax, Mem.Rip(ret))
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxExitPc)), Gpr.Rax)
    if slot := lumen {
        e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbp, slot))
        e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)), Gpr.Rax)
    }
}

// The sentinel test's immediate: EXC, -2 sign-extended, below TERM, -1, so `jae` takes both.
const CallSentinelImm: i32 = Trunc[i32](word.Exc)

// CallSentinelJump tests the result word: `cmp rax, -2; jae s`.
CallSentinelJump(e: mut masm_x64.Enc, s: Label) {
    e.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, CallSentinelImm)
    e.Jcc(Cond.Ae, s)
}

/// Sentinel test of the result word in rax, for a call sequence a tier emits itself (such as a fast host
/// call): `cmp rax, -2; jae sentinel`, one compare and a branch not taken on a value. Clobbers the flags. O(1).
export Frame.SentinelTest(&self, code: mut masm_x64.Asm, sentinel: Label) {
    CallSentinelJump(mut code.enc, sentinel)
}

/// `Frame.CallShim` for Glint's body: the exit record also stores `[rbp - 16]`, the Lumen frame's offset, to
/// `cx.lumen_fp`. The caller has written every live value word back to its cell and loaded arguments 1 to 3
/// into `ShimArg(1)` to `ShimArg(3)`. O(1).
export Glint.CallShim(mut self, id: ShimId, sentinel: ?Label): Label {
    return self.frame.CallShim(mut self.code, id, sentinel)
}

/// `Frame.SentinelTest` for Glint. O(1).
export Glint.SentinelTest(mut self, sentinel: Label) {
    self.frame.SentinelTest(mut self.code, sentinel)
}
