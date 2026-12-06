// Why: IEEE 754 doubles held in XMM registers can carry arbitrary NaN payloads that would collide with NaN-boxed pointer/value tags unless canonicalized before boxing.
// What: `Xmm`, `Frame.BoxUnsafeDoubleXmm`, and `Glint.BoxUnsafeDoubleXmm`.
// How: Moves the 64-bit XMM lane to `dst`, checks for NaN with `ucomisd` (`PF` set), and conditionally selects `word.CanonicalNaN` from the constant pool via `cmovp`.

import oct_heap.word
import oct_platform.cpu
import masm_x64

/// XMM source register for the value forms exposed by the macro layer.
export type Xmm = masm_x64.Xmm

/// Boxes an unsafe double already in an XMM register. The unordered comparison sets PF for
/// every NaN under the agent's MXCSR. The only memory read is the code object's canonical NaN pool word.
/// Clobbers dst and flags. O(1).
export Frame.BoxUnsafeDoubleXmm(&self, code: mut masm_x64.Asm, dst: Gpr, src: Xmm) {
    if self.Free(code, dst) {
        k := code.enc.Const64(word.CanonicalNaN)
        if code.enc.Features() == cpu.FeatureSet.V3 {
            code.enc.VmovdRX(Width.W64, dst, src)
            code.enc.VexUnRR(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, src, src)
        } else {
            code.enc.MovdRX(Width.W64, dst, src)
            code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, src, src)
        }
        code.enc.CmovRM(Cond.P, Width.W64, dst, Mem.Rip(k))
    }
}

/// XMM-source boxing for Glint. The GPR-source form is BoxUnsafeDouble.
export Glint.BoxUnsafeDoubleXmm(mut self, dst: Gpr, src: Xmm) {
    self.frame.BoxUnsafeDoubleXmm(mut self.code, dst, src)
}
