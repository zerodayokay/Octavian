// The scalar f32, 32/64-bit XMM move, packed rounding, vector test, binary-immediate shuffle/blend/align,
// half-vector move, and lane extract/insert forms required by WebAssembly Core 2.0 + SIMD128 (plan/W1.md, L-677;
// Intel SDM vol. 2). Every legacy SSE3/SSSE3/SSE4.1/SSE4.2 form and every VEX AVX/AVX2 form asserts its CPU feature
// against the code object's set (J9, Enc.Needs), and every form writing a general register checks stub-mode pinning
// (J21, Enc.Writes).

import oct_platform.cpu

// Scalar f32 and packed rounding opcodes.
const RoundssCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x0A)
const RoundpsCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x08)
const RoundpdCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x09)
const Cvtsi2ssCode: Code = Code(pp: PpF3, map: Map0F, op: 0x2A)
const Cvttss2siCode: Code = Code(pp: PpF3, map: Map0F, op: 0x2C)

// 64-bit XMM memory move and scalar reg-reg merge opcodes.
const MovqLoadCode: Code = Code(pp: PpF3, map: Map0F, op: 0x7E)
const MovqStoreCode: Code = Code(pp: Pp66, map: Map0F, op: 0xD6)
const MovssLoadCode: Code = Code(pp: PpF3, map: Map0F, op: 0x10)
const MovssStoreCode: Code = Code(pp: PpF3, map: Map0F, op: 0x11)
const MovsdLoadCode: Code = Code(pp: PpF2, map: Map0F, op: 0x10)
const MovsdStoreCode: Code = Code(pp: PpF2, map: Map0F, op: 0x11)

// Half-vector reg-reg move and AVX2 blend opcodes.
const MovhlpsCode: Code = Code(pp: PpNone, map: Map0F, op: 0x12)
const MovlhpsCode: Code = Code(pp: PpNone, map: Map0F, op: 0x16)
const VpblenddCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x02)

// Lane extract and insert opcodes (SSE2 and SSE4.1 / AVX).
const PextrwRegCode: Code = Code(pp: Pp66, map: Map0F, op: 0xC5)
const PinsrwCode: Code = Code(pp: Pp66, map: Map0F, op: 0xC4)
const PextrbCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x14)
const PextrwMemCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x15)
const PextrdqCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x16)
const ExtractpsCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x17)
const PinsrbCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x20)
const InsertpsCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x21)
const PinsrdqCode: Code = Code(pp: Pp66, map: Map0F3A, op: 0x22)

// --- Scalar f32 compare, round and integer conversion forms ---

/// `ucomiss a, b`: unordered compare of the low f32 lanes, setting flags only (SSE2).
export Enc.Ucomiss(mut self, a: Xmm, b: Xmm) {
    self.SseUnRR(VecUn.Ucomiss, a, b)
}

/// `ucomiss a, dword ptr [m]`: unordered compare of a's low f32 against memory (SSE2).
export Enc.UcomissM(mut self, a: Xmm, m: Mem) {
    self.SseUnRM(VecUn.Ucomiss, a, m)
}

/// `vucomiss a, b`: unordered compare of the low f32 lanes, setting flags only (AVX).
export Enc.Vucomiss(mut self, a: Xmm, b: Xmm) {
    self.VexUnRR(VecUn.Ucomiss, VecLen.L128, a, b)
}

/// `vucomiss a, dword ptr [m]`: unordered compare of a's low f32 against memory (AVX).
export Enc.VucomissM(mut self, a: Xmm, m: Mem) {
    self.VexUnRM(VecUn.Ucomiss, VecLen.L128, a, m)
}

/// `cmp<pred>ss dst, src`: the low f32 lane of dst becomes all ones or zero according to pred (SSE2).
export Enc.Cmpss(mut self, pred: CmpPred, dst: Xmm, src: Xmm) {
    self.SseCmpRR(VecCmp.Cmpss, pred, dst, src)
}

/// `cmp<pred>ss dst, dword ptr [m]` (SSE2).
export Enc.CmpssM(mut self, pred: CmpPred, dst: Xmm, m: Mem) {
    self.SseCmpRM(VecCmp.Cmpss, pred, dst, m)
}

/// `vcmp<pred>ss dst, a, b`: the low f32 lane of dst compares a and b; upper lanes come from a (AVX).
export Enc.Vcmpss(mut self, pred: CmpPred, dst: Xmm, a: Xmm, b: Xmm) {
    self.VexCmpRRR(VecCmp.Cmpss, pred, VecLen.L128, dst, a, b)
}

/// `vcmp<pred>ss dst, a, dword ptr [m]` (AVX).
export Enc.VcmpssM(mut self, pred: CmpPred, dst: Xmm, a: Xmm, m: Mem) {
    self.VexCmpRRM(VecCmp.Cmpss, pred, VecLen.L128, dst, a, m)
}

/// `roundss dst, src, mode`: the low f32 of dst = src rounded by mode, suppressing precision exceptions (SSE4.1).
export Enc.Roundss(mut self, mode: RoundMode, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(RoundssCode, Width.W32, X(dst), X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `roundss dst, dword ptr [m], mode` (SSE4.1).
export Enc.RoundssM(mut self, mode: RoundMode, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(RoundssCode, Width.W32, X(dst), &m, u8(mode) | RoundInexact, 1)
    }
}

/// `vroundss dst, a, b, mode`: the low f32 of dst = b rounded by mode, upper lanes from a (AVX).
export Enc.Vroundss(mut self, mode: RoundMode, dst: Xmm, a: Xmm, b: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(RoundssCode, false, VecLen.L128, X(dst), X(a), X(b), u8(mode) | RoundInexact, 1)
    }
}

/// `vroundss dst, a, dword ptr [m], mode` (AVX).
export Enc.VroundssM(mut self, mode: RoundMode, dst: Xmm, a: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(RoundssCode, false, VecLen.L128, X(dst), X(a), &m, u8(mode) | RoundInexact, 1)
    }
}

/// `cvtsi2ss dst, src`: the low f32 of dst = the signed integer src at width w (W32 or W64; SSE2).
export Enc.Cvtsi2ss(mut self, w: Width, dst: Xmm, src: Gpr) {
    if self.Dword(w) {
        self.LegacyRegs(Cvtsi2ssCode, w, X(dst), u8(src), 0, 0)
    }
}

/// `cvtsi2ss dst, [m]` at width w (W32 or W64; SSE2).
export Enc.Cvtsi2ssM(mut self, w: Width, dst: Xmm, m: Mem) {
    if self.Dword(w) {
        self.LegacyMem(Cvtsi2ssCode, w, X(dst), &m, 0, 0)
    }
}

/// `vcvtsi2ss dst, a, src`: the low f32 of dst = the signed integer src at width w, upper lanes from a (AVX).
export Enc.Vcvtsi2ss(mut self, w: Width, dst: Xmm, a: Xmm, src: Gpr) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) {
        self.VexRegs(Cvtsi2ssCode, w == Width.W64, VecLen.L128, X(dst), X(a), u8(src), 0, 0)
    }
}

/// `vcvtsi2ss dst, a, [m]` at width w (W32 or W64; AVX).
export Enc.Vcvtsi2ssM(mut self, w: Width, dst: Xmm, a: Xmm, m: Mem) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) {
        self.VexMem(Cvtsi2ssCode, w == Width.W64, VecLen.L128, X(dst), X(a), &m, 0, 0)
    }
}

/// `cvttss2si dst, src`: dst = src's low f32 truncated to a signed integer at width w (W32 or W64; SSE2).
export Enc.Cvttss2si(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Writes(dst) {
        self.LegacyRegs(Cvttss2siCode, w, u8(dst), X(src), 0, 0)
    }
}

/// `cvttss2si dst, dword ptr [m]` at width w (W32 or W64; SSE2).
export Enc.Cvttss2siM(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Dword(w) && self.Writes(dst) {
        self.LegacyMem(Cvttss2siCode, w, u8(dst), &m, 0, 0)
    }
}

/// `vcvttss2si dst, src`: as `Cvttss2si` (AVX).
export Enc.Vcvttss2si(mut self, w: Width, dst: Gpr, src: Xmm) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(Cvttss2siCode, w == Width.W64, VecLen.L128, u8(dst), NoVvvv, X(src), 0, 0)
    }
}

/// `vcvttss2si dst, dword ptr [m]` at width w (W32 or W64; AVX).
export Enc.Vcvttss2siM(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Dword(w) && self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexMem(Cvttss2siCode, w == Width.W64, VecLen.L128, u8(dst), NoVvvv, &m, 0, 0)
    }
}

// --- 32/64-bit XMM memory moves and scalar register lane merges ---

/// `movd dst, dword ptr [m]`: loads 32 bits into the low dword of dst and zeroes bits 127:32 (SSE2).
export Enc.MovdXM(mut self, dst: Xmm, m: Mem) {
    self.LegacyMem(MovdToX, Width.W32, X(dst), &m, 0, 0)
}

/// `movd dword ptr [m], src`: stores the low 32 bits of src to memory (SSE2).
export Enc.MovdMX(mut self, m: Mem, src: Xmm) {
    self.LegacyMem(MovdToR, Width.W32, X(src), &m, 0, 0)
}

/// `vmovd dst, dword ptr [m]`: loads 32 bits into the low dword of dst and zeroes bits 255:32 (AVX).
export Enc.VmovdXM(mut self, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(MovdToX, false, VecLen.L128, X(dst), NoVvvv, &m, 0, 0)
    }
}

/// `vmovd dword ptr [m], src`: stores the low 32 bits of src to memory (AVX).
export Enc.VmovdMX(mut self, m: Mem, src: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(MovdToR, false, VecLen.L128, X(src), NoVvvv, &m, 0, 0)
    }
}

/// `movq dst, qword ptr [m]`: loads 64 bits into the low qword of dst and zeroes bits 127:64 (SSE2).
export Enc.MovqXM(mut self, dst: Xmm, m: Mem) {
    self.LegacyMem(MovqLoadCode, Width.W32, X(dst), &m, 0, 0)
}

/// `movq qword ptr [m], src`: stores the low 64 bits of src to memory (SSE2).
export Enc.MovqMX(mut self, m: Mem, src: Xmm) {
    self.LegacyMem(MovqStoreCode, Width.W32, X(src), &m, 0, 0)
}

/// `vmovq dst, qword ptr [m]`: loads 64 bits into the low qword of dst and zeroes bits 255:64 (AVX).
export Enc.VmovqXM(mut self, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(MovqLoadCode, false, VecLen.L128, X(dst), NoVvvv, &m, 0, 0)
    }
}

/// `vmovq qword ptr [m], src`: stores the low 64 bits of src to memory (AVX).
export Enc.VmovqMX(mut self, m: Mem, src: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(MovqStoreCode, false, VecLen.L128, X(src), NoVvvv, &m, 0, 0)
    }
}

/// `movss dst, src`: copies the low 32 bits of src into dst, preserving dst's upper 96 bits (SSE2).
export Enc.MovssXX(mut self, dst: Xmm, src: Xmm) {
    self.LegacyRegs(MovssLoadCode, Width.W32, X(dst), X(src), 0, 0)
}

/// `movsd dst, src`: copies the low 64 bits of src into dst, preserving dst's upper 64 bits (SSE2).
export Enc.MovsdXX(mut self, dst: Xmm, src: Xmm) {
    self.LegacyRegs(MovsdLoadCode, Width.W32, X(dst), X(src), 0, 0)
}

/// `vmovss dst, a, b`: merges the low 32 bits of b with bits 127:32 of a into dst (AVX). Uses the MVR store opcode
/// when only b needs REX to reach the two-byte VEX prefix, as LLVM's assembler does.
export Enc.Vmovss(mut self, dst: Xmm, a: Xmm, b: Xmm) {
    if !self.Needs(cpu.Feature.Avx) {
        return
    }
    if X(b) >= 8 && X(dst) < 8 {
        self.VexRegs(MovssStoreCode, false, VecLen.L128, X(b), X(a), X(dst), 0, 0)
        return
    }
    self.VexRegs(MovssLoadCode, false, VecLen.L128, X(dst), X(a), X(b), 0, 0)
}

/// `vmovsd dst, a, b`: merges the low 64 bits of b with bits 127:64 of a into dst (AVX). Uses the MVR store opcode
/// when only b needs REX to reach the two-byte VEX prefix, as LLVM's assembler does.
export Enc.Vmovsd(mut self, dst: Xmm, a: Xmm, b: Xmm) {
    if !self.Needs(cpu.Feature.Avx) {
        return
    }
    if X(b) >= 8 && X(dst) < 8 {
        self.VexRegs(MovsdStoreCode, false, VecLen.L128, X(b), X(a), X(dst), 0, 0)
        return
    }
    self.VexRegs(MovsdLoadCode, false, VecLen.L128, X(dst), X(a), X(b), 0, 0)
}

// --- Binary-immediate shuffles, align, blends and half-vector moves ---

/// `op dst, src, imm`: two-source shuffle, align or blend with an 8-bit immediate (SSE2/SSSE3/SSE4.1).
export Enc.SseBinImmRR(mut self, op: VecBinImm, dst: Xmm, src: Xmm, imm: u8) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyRegs(info.code, Width.W32, X(dst), X(src), imm, 1)
    }
}

/// `op dst, [m], imm`: memory-source form of `SseBinImmRR`.
export Enc.SseBinImmRM(mut self, op: VecBinImm, dst: Xmm, m: Mem, imm: u8) {
    info := op.Info()
    if self.SseFeature(info.flags) {
        self.LegacyMem(info.code, Width.W32, X(dst), &m, imm, 1)
    }
}

/// `vop dst, a, b, imm`: VEX two-source shuffle, align or blend with an 8-bit immediate (AVX; AVX2 for 256-bit int).
export Enc.VexBinImmRRR(mut self, op: VecBinImm, l: VecLen, dst: Xmm, a: Xmm, b: Xmm, imm: u8) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexRegs(info.code, false, l, X(dst), X(a), X(b), imm, 1)
    }
}

/// `vop dst, a, [m], imm`: memory-source form of `VexBinImmRRR`.
export Enc.VexBinImmRRM(mut self, op: VecBinImm, l: VecLen, dst: Xmm, a: Xmm, m: Mem, imm: u8) {
    info := op.Info()
    if self.VexOk(&info, l) {
        self.VexMem(info.code, false, l, X(dst), X(a), &m, imm, 1)
    }
}

/// `vpblendd dst, a, b, imm`: blends 32-bit lanes from a and b according to imm8 (AVX2 at both L128 and L256).
export Enc.Vpblendd(mut self, l: VecLen, dst: Xmm, a: Xmm, b: Xmm, imm: u8) {
    if self.Needs(cpu.Feature.Avx2) {
        self.VexRegs(VpblenddCode, false, l, X(dst), X(a), X(b), imm, 1)
    }
}

/// `vpblendd dst, a, [m], imm` (AVX2 at both L128 and L256).
export Enc.VpblenddM(mut self, l: VecLen, dst: Xmm, a: Xmm, m: Mem, imm: u8) {
    if self.Needs(cpu.Feature.Avx2) {
        self.VexMem(VpblenddCode, false, l, X(dst), X(a), &m, imm, 1)
    }
}

/// `movhlps dst, src`: moves high 64 bits of src into low 64 bits of dst, keeping dst's high 64 bits (SSE2).
export Enc.Movhlps(mut self, dst: Xmm, src: Xmm) {
    self.LegacyRegs(MovhlpsCode, Width.W32, X(dst), X(src), 0, 0)
}

/// `movlhps dst, src`: moves low 64 bits of src into high 64 bits of dst, keeping dst's low 64 bits (SSE2).
export Enc.Movlhps(mut self, dst: Xmm, src: Xmm) {
    self.LegacyRegs(MovlhpsCode, Width.W32, X(dst), X(src), 0, 0)
}

/// `vmovhlps dst, a, b`: dst[63:0] = b[127:64], dst[127:64] = a[127:64] (AVX, 128-bit reg-reg only).
export Enc.Vmovhlps(mut self, dst: Xmm, a: Xmm, b: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(MovhlpsCode, false, VecLen.L128, X(dst), X(a), X(b), 0, 0)
    }
}

/// `vmovlhps dst, a, b`: dst[63:0] = a[63:0], dst[127:64] = b[63:0] (AVX, 128-bit reg-reg only).
export Enc.Vmovlhps(mut self, dst: Xmm, a: Xmm, b: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(MovlhpsCode, false, VecLen.L128, X(dst), X(a), X(b), 0, 0)
    }
}

// --- Vector test and packed FP rounding ---

/// `ptest a, b`: sets ZF = ((a & b) == 0) and CF = ((~a & b) == 0) (SSE4.1).
export Enc.Ptest(mut self, a: Xmm, b: Xmm) {
    self.SseUnRR(VecUn.Ptest, a, b)
}

/// `ptest a, xmmword ptr [m]` (SSE4.1).
export Enc.PtestM(mut self, a: Xmm, m: Mem) {
    self.SseUnRM(VecUn.Ptest, a, m)
}

/// `vptest a, b`: VEX vector bit-test at length l (AVX at both L128 and L256).
export Enc.Vptest(mut self, l: VecLen, a: Xmm, b: Xmm) {
    self.VexUnRR(VecUn.Ptest, l, a, b)
}

/// `vptest a, [m]` at length l (AVX at both L128 and L256).
export Enc.VptestM(mut self, l: VecLen, a: Xmm, m: Mem) {
    self.VexUnRM(VecUn.Ptest, l, a, m)
}

/// `roundps dst, src, mode`: rounds four packed f32 lanes by mode, suppressing precision exceptions (SSE4.1).
export Enc.Roundps(mut self, mode: RoundMode, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(RoundpsCode, Width.W32, X(dst), X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `roundps dst, xmmword ptr [m], mode` (SSE4.1).
export Enc.RoundpsM(mut self, mode: RoundMode, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(RoundpsCode, Width.W32, X(dst), &m, u8(mode) | RoundInexact, 1)
    }
}

/// `roundpd dst, src, mode`: rounds two packed f64 lanes by mode, suppressing precision exceptions (SSE4.1).
export Enc.Roundpd(mut self, mode: RoundMode, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(RoundpdCode, Width.W32, X(dst), X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `roundpd dst, xmmword ptr [m], mode` (SSE4.1).
export Enc.RoundpdM(mut self, mode: RoundMode, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(RoundpdCode, Width.W32, X(dst), &m, u8(mode) | RoundInexact, 1)
    }
}

/// `vroundps dst, src, mode`: rounds packed f32 lanes at length l (AVX).
export Enc.Vroundps(mut self, mode: RoundMode, l: VecLen, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(RoundpsCode, false, l, X(dst), NoVvvv, X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `vroundps dst, [m], mode` at length l (AVX).
export Enc.VroundpsM(mut self, mode: RoundMode, l: VecLen, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(RoundpsCode, false, l, X(dst), NoVvvv, &m, u8(mode) | RoundInexact, 1)
    }
}

/// `vroundpd dst, src, mode`: rounds packed f64 lanes at length l (AVX).
export Enc.Vroundpd(mut self, mode: RoundMode, l: VecLen, dst: Xmm, src: Xmm) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(RoundpdCode, false, l, X(dst), NoVvvv, X(src), u8(mode) | RoundInexact, 1)
    }
}

/// `vroundpd dst, [m], mode` at length l (AVX).
export Enc.VroundpdM(mut self, mode: RoundMode, l: VecLen, dst: Xmm, m: Mem) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(RoundpdCode, false, l, X(dst), NoVvvv, &m, u8(mode) | RoundInexact, 1)
    }
}

// --- Lane extract and insert (SSE2, SSE4.1 and AVX) ---

/// `pextrw dst, src, lane`: extracts 16-bit lane from src, zero-extended into r32/r64 dst (SSE2, `66 0F C5`).
export Enc.Pextrw(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Writes(dst) {
        self.LegacyRegs(PextrwRegCode, Width.W32, u8(dst), X(src), lane, 1)
    }
}

/// `vpextrw dst, src, lane`: VEX 16-bit lane extract into r32/r64 dst (AVX, `VEX.128.66.0F.W0 C5`).
export Enc.Vpextrw(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(PextrwRegCode, false, VecLen.L128, u8(dst), NoVvvv, X(src), lane, 1)
    }
}

/// `pextrw word ptr [m], src, lane`: stores 16-bit lane of src to memory (SSE4.1, `66 0F 3A 15`).
export Enc.PextrwM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PextrwMemCode, Width.W32, X(src), &m, lane, 1)
    }
}

/// `vpextrw word ptr [m], src, lane`: stores 16-bit lane of src to memory (AVX, `VEX.128.66.0F3A.W0 15`).
export Enc.VpextrwM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PextrwMemCode, false, VecLen.L128, X(src), NoVvvv, &m, lane, 1)
    }
}

/// `pinsrw dst, src, lane`: inserts the low 16 bits of r32 src into 16-bit lane of dst (SSE2).
export Enc.Pinsrw(mut self, dst: Xmm, src: Gpr, lane: u8) {
    self.LegacyRegs(PinsrwCode, Width.W32, X(dst), u8(src), lane, 1)
}

/// `pinsrw dst, word ptr [m], lane`: inserts 16 bits from memory into lane of dst (SSE2).
export Enc.PinsrwM(mut self, dst: Xmm, m: Mem, lane: u8) {
    self.LegacyMem(PinsrwCode, Width.W32, X(dst), &m, lane, 1)
}

/// `vpinsrw dst, a, src, lane`: inserts the low 16 bits of r32 src into lane of a, writing dst (AVX).
export Enc.Vpinsrw(mut self, dst: Xmm, a: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(PinsrwCode, false, VecLen.L128, X(dst), X(a), u8(src), lane, 1)
    }
}

/// `vpinsrw dst, a, word ptr [m], lane` (AVX).
export Enc.VpinsrwM(mut self, dst: Xmm, a: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PinsrwCode, false, VecLen.L128, X(dst), X(a), &m, lane, 1)
    }
}

/// `pextrb dst, src, lane`: extracts byte lane from src, zero-extended into r32/r64 dst (SSE4.1).
export Enc.Pextrb(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) && self.Writes(dst) {
        self.LegacyRegs(PextrbCode, Width.W32, X(src), u8(dst), lane, 1)
    }
}

/// `pextrb byte ptr [m], src, lane`: stores byte lane of src to memory (SSE4.1).
export Enc.PextrbM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PextrbCode, Width.W32, X(src), &m, lane, 1)
    }
}

/// `vpextrb dst, src, lane` (AVX).
export Enc.Vpextrb(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(PextrbCode, false, VecLen.L128, X(src), NoVvvv, u8(dst), lane, 1)
    }
}

/// `vpextrb byte ptr [m], src, lane` (AVX).
export Enc.VpextrbM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PextrbCode, false, VecLen.L128, X(src), NoVvvv, &m, lane, 1)
    }
}

/// `pextrd dst, src, lane`: extracts 32-bit lane from src into r32/r64 dst (SSE4.1).
export Enc.Pextrd(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) && self.Writes(dst) {
        self.LegacyRegs(PextrdqCode, Width.W32, X(src), u8(dst), lane, 1)
    }
}

/// `pextrd dword ptr [m], src, lane`: stores 32-bit lane of src to memory (SSE4.1).
export Enc.PextrdM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PextrdqCode, Width.W32, X(src), &m, lane, 1)
    }
}

/// `vpextrd dst, src, lane` (AVX).
export Enc.Vpextrd(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(PextrdqCode, false, VecLen.L128, X(src), NoVvvv, u8(dst), lane, 1)
    }
}

/// `vpextrd dword ptr [m], src, lane` (AVX).
export Enc.VpextrdM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PextrdqCode, false, VecLen.L128, X(src), NoVvvv, &m, lane, 1)
    }
}

/// `pextrq dst, src, lane`: extracts 64-bit lane from src into r64 dst (SSE4.1).
export Enc.Pextrq(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) && self.Writes(dst) {
        self.LegacyRegs(PextrdqCode, Width.W64, X(src), u8(dst), lane, 1)
    }
}

/// `pextrq qword ptr [m], src, lane`: stores 64-bit lane of src to memory (SSE4.1).
export Enc.PextrqM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PextrdqCode, Width.W64, X(src), &m, lane, 1)
    }
}

/// `vpextrq dst, src, lane` (AVX).
export Enc.Vpextrq(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(PextrdqCode, true, VecLen.L128, X(src), NoVvvv, u8(dst), lane, 1)
    }
}

/// `vpextrq qword ptr [m], src, lane` (AVX).
export Enc.VpextrqM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PextrdqCode, true, VecLen.L128, X(src), NoVvvv, &m, lane, 1)
    }
}

/// `extractps dst, src, lane`: extracts 32-bit float lane from src into r32/r64 dst (SSE4.1).
export Enc.Extractps(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) && self.Writes(dst) {
        self.LegacyRegs(ExtractpsCode, Width.W32, X(src), u8(dst), lane, 1)
    }
}

/// `extractps dword ptr [m], src, lane`: stores 32-bit float lane of src to memory (SSE4.1).
export Enc.ExtractpsM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(ExtractpsCode, Width.W32, X(src), &m, lane, 1)
    }
}

/// `vextractps dst, src, lane` (AVX).
export Enc.Vextractps(mut self, dst: Gpr, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) && self.Writes(dst) {
        self.VexRegs(ExtractpsCode, false, VecLen.L128, X(src), NoVvvv, u8(dst), lane, 1)
    }
}

/// `vextractps dword ptr [m], src, lane` (AVX).
export Enc.VextractpsM(mut self, m: Mem, src: Xmm, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(ExtractpsCode, false, VecLen.L128, X(src), NoVvvv, &m, lane, 1)
    }
}

/// `pinsrb dst, src, lane`: inserts the low 8 bits of r32 src into byte lane of dst (SSE4.1).
export Enc.Pinsrb(mut self, dst: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(PinsrbCode, Width.W32, X(dst), u8(src), lane, 1)
    }
}

/// `pinsrb dst, byte ptr [m], lane`: inserts 8 bits from memory into byte lane of dst (SSE4.1).
export Enc.PinsrbM(mut self, dst: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PinsrbCode, Width.W32, X(dst), &m, lane, 1)
    }
}

/// `vpinsrb dst, a, src, lane` (AVX).
export Enc.Vpinsrb(mut self, dst: Xmm, a: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(PinsrbCode, false, VecLen.L128, X(dst), X(a), u8(src), lane, 1)
    }
}

/// `vpinsrb dst, a, byte ptr [m], lane` (AVX).
export Enc.VpinsrbM(mut self, dst: Xmm, a: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PinsrbCode, false, VecLen.L128, X(dst), X(a), &m, lane, 1)
    }
}

/// `pinsrd dst, src, lane`: inserts 32-bit r32 src into dword lane of dst (SSE4.1).
export Enc.Pinsrd(mut self, dst: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(PinsrdqCode, Width.W32, X(dst), u8(src), lane, 1)
    }
}

/// `pinsrd dst, dword ptr [m], lane`: inserts 32 bits from memory into dword lane of dst (SSE4.1).
export Enc.PinsrdM(mut self, dst: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PinsrdqCode, Width.W32, X(dst), &m, lane, 1)
    }
}

/// `vpinsrd dst, a, src, lane` (AVX).
export Enc.Vpinsrd(mut self, dst: Xmm, a: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(PinsrdqCode, false, VecLen.L128, X(dst), X(a), u8(src), lane, 1)
    }
}

/// `vpinsrd dst, a, dword ptr [m], lane` (AVX).
export Enc.VpinsrdM(mut self, dst: Xmm, a: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PinsrdqCode, false, VecLen.L128, X(dst), X(a), &m, lane, 1)
    }
}

/// `pinsrq dst, src, lane`: inserts 64-bit r64 src into qword lane of dst (SSE4.1).
export Enc.Pinsrq(mut self, dst: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(PinsrdqCode, Width.W64, X(dst), u8(src), lane, 1)
    }
}

/// `pinsrq dst, qword ptr [m], lane`: inserts 64 bits from memory into qword lane of dst (SSE4.1).
export Enc.PinsrqM(mut self, dst: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(PinsrdqCode, Width.W64, X(dst), &m, lane, 1)
    }
}

/// `vpinsrq dst, a, src, lane` (AVX).
export Enc.Vpinsrq(mut self, dst: Xmm, a: Xmm, src: Gpr, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(PinsrdqCode, true, VecLen.L128, X(dst), X(a), u8(src), lane, 1)
    }
}

/// `vpinsrq dst, a, qword ptr [m], lane` (AVX).
export Enc.VpinsrqM(mut self, dst: Xmm, a: Xmm, m: Mem, lane: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(PinsrdqCode, true, VecLen.L128, X(dst), X(a), &m, lane, 1)
    }
}

/// `insertps dst, src, imm`: inserts a selected f32 lane of src into a selected lane of dst and zeroes lanes per
/// imm8[3:0] (SSE4.1).
export Enc.Insertps(mut self, dst: Xmm, src: Xmm, imm: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyRegs(InsertpsCode, Width.W32, X(dst), X(src), imm, 1)
    }
}

/// `insertps dst, dword ptr [m], imm` (SSE4.1).
export Enc.InsertpsM(mut self, dst: Xmm, m: Mem, imm: u8) {
    if self.Needs(cpu.Feature.Sse41) {
        self.LegacyMem(InsertpsCode, Width.W32, X(dst), &m, imm, 1)
    }
}

/// `vinsertps dst, a, b, imm` (AVX).
export Enc.Vinsertps(mut self, dst: Xmm, a: Xmm, b: Xmm, imm: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexRegs(InsertpsCode, false, VecLen.L128, X(dst), X(a), X(b), imm, 1)
    }
}

/// `vinsertps dst, a, dword ptr [m], imm` (AVX).
export Enc.VinsertpsM(mut self, dst: Xmm, a: Xmm, m: Mem, imm: u8) {
    if self.Needs(cpu.Feature.Avx) {
        self.VexMem(InsertpsCode, false, VecLen.L128, X(dst), X(a), &m, imm, 1)
    }
}
