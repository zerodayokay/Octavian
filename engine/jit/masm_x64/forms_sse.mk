// The legacy SSE forms of 12-jit.md 3.4 (Intel SDM vol. 2): SSE2's scalar and packed operations, moves, shuffles,
// shifts, compares and conversions, always available (the x86-64 baseline), and SSE4.1's `roundsd`, `pblendvb`,
// `pminsd` and `pmaxsd`, which assert `v2`'s SSE4.1 (J9, L-303 (4)). A code object whose set has `v3` should use the VEX
// forms of forms_vex.mk instead, so that no legacy form runs with dirty YMM upper halves (the selector's rule for
// M03 and Helios; whether the encoder enforces it is status L3-PF1's Q2).
//
// The scalar forms that write only the low lane (`sqrtsd`, `cvtsd2ss`, `cvtss2sd`, `cvtsi2sd`, `roundsd`) keep the
// destination's other bits, so they depend on its old value: the macro layer breaks that dependency (`xorps dst,
// dst` first) where the destination's old value is not wanted.

import oct_platform.cpu

// Enc.SseFeature asserts the legacy extension required by flags (SSE3, SSSE3, SSE4.1 or SSE4.2), or true for SSE2.
Enc.SseFeature(mut self, flags: u8): bool {
    if (flags & FSse3) != 0 {
        return self.Needs(cpu.Feature.Sse3)
    }
    if (flags & FSsse3) != 0 {
        return self.Needs(cpu.Feature.Ssse3)
    }
    if (flags & FSse41) != 0 {
        return self.Needs(cpu.Feature.Sse41)
    }
    if (flags & FSse42) != 0 {
        return self.Needs(cpu.Feature.Sse42)
    }
    return true
}

/// `op dst, src`: dst = dst op src (or, for the scalar converts and square roots, the low lane of dst = op src).
export Enc.SseRR(mut self, op: VecOp, dst: Xmm, src: Xmm) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyRegs(info.code, Width.W32, X(dst), X(src), 0, 0)
    }
}

/// `op dst, [m]`; a packed form needs m 16-byte aligned (Intel SDM vol. 1 4.1.1), a scalar one does not.
export Enc.SseRM(mut self, op: VecOp, dst: Xmm, m: Mem) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyMem(info.code, Width.W32, X(dst), &m, 0, 0)
    }
}

/// `op dst, src` for a one-source operation (`ucomisd`, `ucomiss` and `ptest` set the flags only).
export Enc.SseUnRR(mut self, op: VecUn, dst: Xmm, src: Xmm) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyRegs(info.code, Width.W32, X(dst), X(src), 0, 0)
    }
}

/// `op dst, [m]` for a one-source operation.
export Enc.SseUnRM(mut self, op: VecUn, dst: Xmm, m: Mem) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyMem(info.code, Width.W32, X(dst), &m, 0, 0)
    }
}

/// `op dst, [m]`, a load.
export Enc.SseLoad(mut self, op: VecMove, dst: Xmm, m: Mem) {
    self.LegacyMem(op.Load(), Width.W32, X(dst), &m, 0, 0)
}

/// `op [m], src`, a store.
export Enc.SseStore(mut self, op: VecMove, m: Mem, src: Xmm) {
    self.LegacyMem(op.Store(), Width.W32, X(src), &m, 0, 0)
}

/// `op dst, src`, a register copy by a whole-vector move; a scalar move is `BadForm` (VecMove).
export Enc.SseMov(mut self, op: VecMove, dst: Xmm, src: Xmm) {
    if op.Scalar() {
        self.Fail(Fault.BadForm)
        return
    }
    self.LegacyRegs(op.Load(), Width.W32, X(dst), X(src), 0, 0)
}

/// `op dst, src, imm`.
export Enc.SseShufRR(mut self, op: VecShuf, dst: Xmm, src: Xmm, imm: u8) {
    self.LegacyRegs(op.Info().code, Width.W32, X(dst), X(src), imm, 1)
}

/// `op dst, [m], imm`.
export Enc.SseShufRM(mut self, op: VecShuf, dst: Xmm, m: Mem, imm: u8) {
    self.LegacyMem(op.Info().code, Width.W32, X(dst), &m, imm, 1)
}

/// `op x, count`: every lane of x shifted by count (bytes for `psrldq` / `pslldq`); a count past the lane's width
/// gives zero, or the sign for `psra*`.
export Enc.SseShiftI(mut self, op: VecShiftImm, x: Xmm, count: u8) {
    info := op.Info()
    self.LegacyRegs(info.code, Width.W32, info.digit, X(x), count, 1)
}

/// `cmp<pred><pd|ps|sd> dst, src`: each lane of dst = all ones when `dst pred src`, else zero.
export Enc.SseCmpRR(mut self, op: VecCmp, pred: CmpPred, dst: Xmm, src: Xmm) {
    self.LegacyRegs(op.Info().code, Width.W32, X(dst), X(src), u8(pred), 1)
}

/// `cmp<pred><pd|ps|sd> dst, [m]`.
export Enc.SseCmpRM(mut self, op: VecCmp, pred: CmpPred, dst: Xmm, m: Mem) {
    self.LegacyMem(op.Info().code, Width.W32, X(dst), &m, u8(pred), 1)
}

// The opcodes of `roundsd` and `pblendvb` (SSE4.1).
const RoundsdCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x0B)
const PblendvbCode: Code = Code(pp: Pp66, map: Map0F38, op: 0x10)

/// `roundsd dst, src, mode`: the low double of dst = src rounded by mode (SSE4.1; 13 BI6).
export Enc.Roundsd(mut self, mode: RoundMode, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(RoundsdCode, Width.W32, X(dst), X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `roundsd dst, [m], mode`.
export Enc.RoundsdRM(mut self, mode: RoundMode, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(RoundsdCode, Width.W32, X(dst), &m, u8(mode) | RoundInexact, 1)
    }
}

/// `pblendvb dst, src, xmm0`: each byte of dst = src's where xmm0's byte has its top bit set (SSE4.1; the mask is
/// always xmm0).
export Enc.Pblendvb(mut self, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(PblendvbCode, Width.W32, X(dst), X(src), 0, 0)
    }
}

/// `pblendvb dst, [m], xmm0`.
export Enc.PblendvbRM(mut self, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PblendvbCode, Width.W32, X(dst), &m, 0, 0)
    }
}

// Enc.Dword refuses a width other than W32 and W64 for a form between general and vector registers.
Enc.Dword(mut self, w: Width): bool {
    if w != Width.W32 && w != Width.W64 {
        self.Fail(Fault.BadForm)
        return false
    }
    return true
}

// The opcodes between general and vector registers.
const MovdToX: Code = Code(pp: Pp66, map: Map0F, op: 0x6E)
const MovdToR: Code = Code(pp: Pp66, map: Map0F, op: 0x7E)
const Cvtsi2sdCode: Code = Code(pp: PpF2, map: Map0F, op: 0x2A)
const Cvttsd2siCode: Code = Code(pp: PpF2, map: Map0F, op: 0x2C)

/// `movd dst, src` (W32) or `movq dst, src` (W64): the low lane of dst = src, the rest zeroed.
export Enc.MovdXR(mut self, w: Width, dst: Xmm, src: Gpr) {
    if self.Dword(w) {
        self.LegacyRegs(MovdToX, w, X(dst), u8(src), 0, 0)
    }
}

/// `movd dst, src` (W32) or `movq dst, src` (W64): dst = the low lane of src.
export Enc.MovdRX(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Writes(dst) {
        self.LegacyRegs(MovdToR, w, X(src), u8(dst), 0, 0)
    }
}

/// `cvtsi2sd dst, src`: the low double of dst = the signed integer src at width w (W32 or W64).
export Enc.Cvtsi2sdXR(mut self, w: Width, dst: Xmm, src: Gpr) {
    if self.Dword(w) {
        self.LegacyRegs(Cvtsi2sdCode, w, X(dst), u8(src), 0, 0)
    }
}

/// `cvtsi2sd dst, [m]` at width w.
export Enc.Cvtsi2sdXM(mut self, w: Width, dst: Xmm, m: Mem) {
    if self.Dword(w) {
        self.LegacyMem(Cvtsi2sdCode, w, X(dst), &m, 0, 0)
    }
}

/// `cvttsd2si dst, src`: dst = src's low double truncated to a signed integer at width w; out of range or NaN gives
/// the integer indefinite (the width's minimum), which the caller tests.
export Enc.Cvttsd2siRX(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Writes(dst) {
        self.LegacyRegs(Cvttsd2siCode, w, u8(dst), X(src), 0, 0)
    }
}

/// `cvttsd2si dst, [m]` at width w.
export Enc.Cvttsd2siRM(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Dword(w) && self.Writes(dst) {
        self.LegacyMem(Cvttsd2siCode, w, u8(dst), &m, 0, 0)
    }
}

/// `op dst, src`: dst (32 bits) = the sign bits of src's lanes.
export Enc.MovmskRX(mut self, op: VecMask, dst: Gpr, src: Xmm) {
    if self.Writes(dst) {
        self.LegacyRegs(op.Info().code, Width.W32, u8(dst), X(src), 0, 0)
    }
}
