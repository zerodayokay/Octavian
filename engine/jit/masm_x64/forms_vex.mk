// The VEX forms of 12-jit.md 3.4 (Intel SDM vol. 2 2.3): AVX's 128-bit forms of every vector operation and its
// 256-bit float forms, AVX2's 256-bit integer forms, the extracts and broadcasts, and `vzeroupper`. Every form asserts
// AVX, or AVX2 for a 256-bit integer form, against the code object's set (J9); a 256-bit form of a scalar operation
// is `BadForm`. The two-operand legacy forms become three-operand ones: `vop dst, a, b` with a in VEX.vvvv.
//
// AVX-SSE transitions: only a VEX.256 form leaves the YMM upper halves dirty; a legacy SSE form after it, before a
// `vzeroupper`, costs a state transition (or a false dependency on newer cores). A `v3` code object therefore uses
// these forms for every vector operation, and `vzeroupper` after 256-bit code before any call, return or exit is the
// caller's duty (12-jit.md 6.10; the macro layer and Helios's backend, status L3-PF1).

import oct_platform.cpu

// Enc.VexOk asserts what an operation's VEX form of length l needs, refusing a 256-bit form of a scalar operation.
Enc.VexOk(mut self, info: &OpInfo, l: VecLen): bool {
    if l == VecLen.L256 && info.Has(FScalar) {
        self.Fail(Fault.BadForm)
        return false
    }
    return self.NeedsVex(l, info.Has(FInt))
}

/// `vop dst, a, b`: dst = a op b (a scalar form takes dst's upper lanes from a). For a commutative packed operation
/// (FComm) whose b alone needs REX.B, the sources are swapped so the two-byte VEX prefix encodes it, as LLVM's
/// assembler does. The bitwise rows give the same bits either way; `addp*` and `mulp*` return the first source's NaN
/// when both lanes are NaN (Intel SDM vol. 1 4.8.3.5), so the swap changes only that payload, which no program
/// observes: every NaN is canonicalized before it is boxed or stored to a typed array (12-jit.md J6; status L3-PF1 Q4).
export Enc.VexRRR(mut self, op: VecOp, l: VecLen, dst: Xmm, a: Xmm, b: Xmm) {
    info := op.Info()
    if !self.VexOk(&info, l) {
        return
    }
    if info.Has(FComm) && X(b) >= 8 && X(a) < 8 {
        self.VexRegs(info.code, false, l, X(dst), X(b), X(a), 0, 0)
        return
    }
    self.VexRegs(info.code, false, l, X(dst), X(a), X(b), 0, 0)
}

/// `vop dst, a, [m]`. For a shift by a vector count (FCount), m is the 128-bit count at either length.
export Enc.VexRRM(mut self, op: VecOp, l: VecLen, dst: Xmm, a: Xmm, m: Mem) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexMem(info.code, false, l, X(dst), X(a), &m, 0, 0)
    }
}

// Enc.VexUnOk asserts what a one-source operation's VEX form of length l needs: AVX, or AVX2 for a 256-bit integer
// form; scalar compares (`vucomisd`, `vucomiss`) have no 256-bit form.
Enc.VexUnOk(mut self, info: &UnInfo, l: VecLen): bool {
    if l == VecLen.L256 && (info.shape == ShapeScalar64 || info.shape == ShapeScalar32) {
        self.Fail(Fault.BadForm)
        return false
    }
    return self.NeedsVex(l, (info.flags & FInt) != 0)
}

/// `vop dst, src` for a one-source operation; at L256 a half-width side is an XMM register (`vcvtpd2ps xmm, ymm`,
/// `vpmovsxbw ymm, xmm`).
export Enc.VexUnRR(mut self, op: VecUn, l: VecLen, dst: Xmm, src: Xmm) {
    info := op.Info()
    if self.VexUnOk(&info, l) {
        self.VexRegs(info.code, false, l, X(dst), NoVvvv, X(src), 0, 0)
    }
}

/// `vop dst, [m]` for a one-source operation.
export Enc.VexUnRM(mut self, op: VecUn, l: VecLen, dst: Xmm, m: Mem) {
    info := op.Info()
    if self.VexUnOk(&info, l) {
        self.VexMem(info.code, false, l, X(dst), NoVvvv, &m, 0, 0)
    }
}

// Enc.VexMoveOk asserts AVX for a move of length l, refusing a 256-bit scalar move.
Enc.VexMoveOk(mut self, op: VecMove, l: VecLen): bool {
    if l == VecLen.L256 && op.Scalar() {
        self.Fail(Fault.BadForm)
        return false
    }
    return self.Needs(cpu.Feature.Avx)
}

/// `vop dst, [m]`, a load.
export Enc.VexLoad(mut self, op: VecMove, l: VecLen, dst: Xmm, m: Mem) {
    if self.VexMoveOk(op, l) {
        self.VexMem(op.Load(), false, l, X(dst), NoVvvv, &m, 0, 0)
    }
}

/// `vop [m], src`, a store.
export Enc.VexStore(mut self, op: VecMove, l: VecLen, m: Mem, src: Xmm) {
    if self.VexMoveOk(op, l) {
        self.VexMem(op.Store(), false, l, X(src), NoVvvv, &m, 0, 0)
    }
}

/// `vop dst, src`, a register copy by a whole-vector move; a scalar move is `BadForm`. When only src needs REX, the
/// store opcode with src in ModRM.reg (REX.R) reaches the two-byte VEX prefix, as LLVM's assembler does.
export Enc.VexMov(mut self, op: VecMove, l: VecLen, dst: Xmm, src: Xmm) {
    if op.Scalar() {
        self.Fail(Fault.BadForm)
        return
    }
    if !self.Needs(cpu.Feature.Avx) {
        return
    }
    if X(src) >= 8 && X(dst) < 8 {
        self.VexRegs(op.Store(), false, l, X(src), NoVvvv, X(dst), 0, 0)
        return
    }
    self.VexRegs(op.Load(), false, l, X(dst), NoVvvv, X(src), 0, 0)
}

/// `vop dst, src, imm`.
export Enc.VexShufRR(mut self, op: VecShuf, l: VecLen, dst: Xmm, src: Xmm, imm: u8) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexRegs(info.code, false, l, X(dst), NoVvvv, X(src), imm, 1)
    }
}

/// `vop dst, [m], imm`.
export Enc.VexShufRM(mut self, op: VecShuf, l: VecLen, dst: Xmm, m: Mem, imm: u8) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexMem(info.code, false, l, X(dst), NoVvvv, &m, imm, 1)
    }
}

/// `vop dst, src, count`: dst = every lane of src shifted by count. The destination is VEX.vvvv and the source
/// ModRM.rm, with the operation's digit in ModRM.reg (Intel SDM vol. 2 PSLLW, VEX.NDD).
export Enc.VexShiftI(mut self, op: VecShiftImm, l: VecLen, dst: Xmm, src: Xmm, count: u8) {
    if self.NeedsVex(l, true) {
        info := op.Info()
        self.VexRegs(info.code, false, l, info.digit, X(dst), X(src), count, 1)
    }
}

// CmpSwaps is true when `vcmp` with pred of a packed operation takes its sources swapped: the predicate is symmetric
// (eq, unord, neq, ord) and only b needs REX.B, so the swap reaches the two-byte VEX prefix, as LLVM's assembler does.
CmpSwaps(info: &OpInfo, pred: CmpPred, a: Xmm, b: Xmm): bool {
    symmetric := pred == CmpPred.Eq || pred == CmpPred.Unord || pred == CmpPred.Neq || pred == CmpPred.Ord
    return symmetric && !info.Has(FScalar) && X(b) >= 8 && X(a) < 8
}

/// `vcmp<pred><pd|ps|sd> dst, a, b`.
export Enc.VexCmpRRR(mut self, op: VecCmp, pred: CmpPred, l: VecLen, dst: Xmm, a: Xmm, b: Xmm) {
    info := op.Info()
    if !self.VexOk(&info, l) {
        return
    }
    if CmpSwaps(&info, pred, a, b) {
        self.VexRegs(info.code, false, l, X(dst), X(b), X(a), u8(pred), 1)
        return
    }
    self.VexRegs(info.code, false, l, X(dst), X(a), X(b), u8(pred), 1)
}

/// `vcmp<pred><pd|ps|sd> dst, a, [m]`.
export Enc.VexCmpRRM(mut self, op: VecCmp, pred: CmpPred, l: VecLen, dst: Xmm, a: Xmm, m: Mem) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexMem(info.code, false, l, X(dst), X(a), &m, u8(pred), 1)
    }
}

/// `vroundsd dst, a, b, mode`: the low double of dst = b rounded by mode, the high one a's (AVX).
export Enc.Vroundsd(mut self, mode: RoundMode, dst: Xmm, a: Xmm, b: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(RoundsdCode, false, VecLen.L128, X(dst), X(a), X(b), u8(mode) | RoundInexact, 1)
    }
}

/// `vroundsd dst, a, [m], mode`.
export Enc.VroundsdRRM(mut self, mode: RoundMode, dst: Xmm, a: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(RoundsdCode, false, VecLen.L128, X(dst), X(a), &m, u8(mode) | RoundInexact, 1)
    }
}

// The opcode of `vpblendvb` (VEX.66.0F3A.W0 4C /r is4).
const VpblendvbCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x4C)

/// `vpblendvb dst, a, b, mask`: each byte of dst = b's where mask's byte has its top bit set, else a's. The mask
/// register goes in imm8[7:4] (Intel SDM vol. 2 2.3.6.1, is4). AVX, AVX2 at L256.
export Enc.Vpblendvb(mut self, l: VecLen, dst: Xmm, a: Xmm, b: Xmm, mask: Xmm) {
    if self.NeedsVex(l, true) {
        self.VexRegs(VpblendvbCode, false, l, X(dst), X(a), X(b), X(mask) << 4, 1)
    }
}

/// `vpblendvb dst, a, [m], mask`.
export Enc.VpblendvbRRM(mut self, l: VecLen, dst: Xmm, a: Xmm, m: Mem, mask: Xmm) {
    if self.NeedsVex(l, true) {
        self.VexMem(VpblendvbCode, false, l, X(dst), X(a), &m, X(mask) << 4, 1)
    }
}

/// `vmovd dst, src` (W32) or `vmovq dst, src` (W64): the low lane of dst = src, the rest zeroed (AVX).
export Enc.VmovdXR(mut self, w: Width, dst: Xmm, src: Gpr) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) {
        self.VexRegs(MovdToX, w == Width.W64, VecLen.L128, X(dst), NoVvvv, u8(src), 0, 0)
    }
}

/// `vmovd dst, src` (W32) or `vmovq dst, src` (W64): dst = the low lane of src (AVX).
export Enc.VmovdRX(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(MovdToR, w == Width.W64, VecLen.L128, X(src), NoVvvv, u8(dst), 0, 0)
    }
}

/// `vcvtsi2sd dst, a, src`: the low double of dst = the signed integer src at width w, the high one a's (AVX).
export Enc.Vcvtsi2sdXR(mut self, w: Width, dst: Xmm, a: Xmm, src: Gpr) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) {
        self.VexRegs(Cvtsi2sdCode, w == Width.W64, VecLen.L128, X(dst), X(a), u8(src), 0, 0)
    }
}

/// `vcvtsi2sd dst, a, [m]` at width w.
export Enc.Vcvtsi2sdXM(mut self, w: Width, dst: Xmm, a: Xmm, m: Mem) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) {
        self.VexMem(Cvtsi2sdCode, w == Width.W64, VecLen.L128, X(dst), X(a), &m, 0, 0)
    }
}

/// `vcvttsd2si dst, src`: as `Cvttsd2siRX` (AVX).
export Enc.Vcvttsd2siRX(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(Cvttsd2siCode, w == Width.W64, VecLen.L128, u8(dst), NoVvvv, X(src), 0, 0)
    }
}

/// `vcvttsd2si dst, [m]` at width w.
export Enc.Vcvttsd2siRM(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexMem(Cvttsd2siCode, w == Width.W64, VecLen.L128, u8(dst), NoVvvv, &m, 0, 0)
    }
}

/// `vop dst, src`: dst (32 bits) = the sign bits of src's lanes; `vpmovmskb` of a YMM register is AVX2's.
export Enc.VmovmskRX(mut self, op: VecMask, l: VecLen, dst: Gpr, src: Xmm) {
    info := op.Info()
    if self.VexOk(&info, l) && self.Writes(dst) {
        self.VexRegs(info.code, false, l, u8(dst), NoVvvv, X(src), 0, 0)
    }
}

/// `vop dst, src, high`: dst = src's high (`high`) or low 128 bits; src is a YMM register.
export Enc.VextractRR(mut self, op: VecExtract, dst: Xmm, src: Xmm, high: bool) {
    info := op.Info()
    if self.NeedsVex(VecLen.L256, info.Has(FInt)) {
        self.VexRegs(info.code, false, VecLen.L256, X(src), NoVvvv, X(dst), if high { 1 } else { 0 }, 1)
    }
}

/// `vop [m], src, high`, a 128-bit store.
export Enc.VextractMR(mut self, op: VecExtract, m: Mem, src: Xmm, high: bool) {
    info := op.Info()
    if self.NeedsVex(VecLen.L256, info.Has(FInt)) {
        self.VexMem(info.code, false, VecLen.L256, X(src), NoVvvv, &m, if high { 1 } else { 0 }, 1)
    }
}

// Enc.BcastOk asserts what a broadcast of length l needs, from a register (`reg`) or memory: `vbroadcastsd` has no
// 128-bit form and needs AVX from memory, AVX2 from a register; `vbroadcastss` needs AVX from memory, AVX2 from a
// register; the integer broadcasts are AVX2's.
Enc.BcastOk(mut self, op: VecBcast, l: VecLen, reg: bool): bool {
    if op == VecBcast.Vbroadcastsd {
        if l == VecLen.L128 {
            self.Fail(Fault.BadForm)
            return false
        }
        return self.Needs(if reg { cpu.Feature.Avx2 } else { cpu.Feature.Avx })
    }
    if op == VecBcast.Vbroadcastss {
        return self.Needs(if reg { cpu.Feature.Avx2 } else { cpu.Feature.Avx })
    }
    return self.Needs(cpu.Feature.Avx2)
}

/// `vop dst, src`: every lane of dst = src's low element.
export Enc.VbroadcastRR(mut self, op: VecBcast, l: VecLen, dst: Xmm, src: Xmm) {
    if self.BcastOk(op, l, true) {
        self.VexRegs(op.Code(), false, l, X(dst), NoVvvv, X(src), 0, 0)
    }
}

/// `vop dst, [m]`: every lane of dst = the element at m.
export Enc.VbroadcastRM(mut self, op: VecBcast, l: VecLen, dst: Xmm, m: Mem) {
    if self.BcastOk(op, l, false) {
        self.VexMem(op.Code(), false, l, X(dst), NoVvvv, &m, 0, 0)
    }
}

/// `vzeroupper` (VEX.128.0F.WIG 77): zeroes the YMM upper halves, so legacy SSE code after it pays no transition
/// (AVX). Owed after 256-bit code before any call, return or exit (12-jit.md 6.10).
export Enc.Vzeroupper(mut self) {
    if self.Needs(cpu.Feature.Avx) {
        self.Raw(b"\xC5\xF8\x77")
    }
}
