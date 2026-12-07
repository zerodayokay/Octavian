// The vector operations of 12-jit.md 3.4 and 6.10 (Intel SDM vol. 2), by operand shape, each with its opcode and
// what its encoding depends on. One table serves the legacy SSE forms (forms_sse.mk) and the VEX forms
// (forms_vex.mk). No FMA operation exists (J9, L-130), and no AVX-512 one.

// What an operation's encoding and feature depend on (OpInfo.flags / UnInfo.flags).
const FScalar: u8 = 1
const FInt: u8 = 2
const FComm: u8 = 4
const FSse41: u8 = 8
const FCount: u8 = 16
const FSse3: u8 = 32
const FSsse3: u8 = 64
const FSse42: u8 = 128

// The legacy-feature gate bits (SSE3, SSSE3, SSE4.1, SSE4.2); zero means SSE2 baseline.
const FLegacyGate: u8 = FSse3 | FSsse3 | FSse41 | FSse42

// An operation's opcode and flags: FScalar (a scalar form: VEX.LIG, no 256-bit form), FInt (an integer form: its
// 256-bit form is AVX2's), FComm (packed, commutative and in map 0F: the VEX form may swap its sources to reach the
// two-byte prefix, which says map 0F only; the commutative 0F 38 rows gain nothing and do not carry it),
// FSse3/FSsse3/FSse41/FSse42 (the legacy form needs that extension), FCount (the second source is a shift count,
// always an XMM register or 128-bit memory).
struct OpInfo {
    code: Code
    flags: u8
}

// I builds an OpInfo.
I(pp: u8, map: u8, op: u8, flags: u8): OpInfo {
    return OpInfo(code: C(pp, map, op), flags: flags)
}

// OpInfo.Has is true when the info has every flag of f.
OpInfo.Has(&self, f: u8): bool {
    return (self.flags & f) == f
}

/// A two-source operation: `op dst, src` in the legacy form (dst is also the first source), `vop dst, a, b` in the
/// VEX form. Scalar forms keep the destination's upper bits (legacy) or take them from `a` (VEX).
export enum VecOp: u8 {
    Addsd
    Subsd
    Mulsd
    Divsd
    Minsd
    Maxsd
    Sqrtsd
    Cvtsd2ss
    Addss
    Subss
    Mulss
    Divss
    Minss
    Maxss
    Sqrtss
    Cvtss2sd
    Addpd
    Subpd
    Mulpd
    Divpd
    Minpd
    Maxpd
    Andpd
    Andnpd
    Orpd
    Xorpd
    Unpcklpd
    Unpckhpd
    Addps
    Subps
    Mulps
    Divps
    Minps
    Maxps
    Andps
    Andnps
    Orps
    Xorps
    Paddb
    Paddw
    Paddd
    Paddq
    Psubb
    Psubw
    Psubd
    Psubq
    Pmuludq
    Pand
    Pandn
    Por
    Pxor
    Pcmpeqb
    Pcmpeqw
    Pcmpeqd
    Pcmpgtb
    Pcmpgtw
    Pcmpgtd
    Packsswb
    Packssdw
    Packuswb
    Punpcklbw
    Punpcklwd
    Punpckldq
    Punpcklqdq
    Punpckhbw
    Punpckhwd
    Punpckhdq
    Punpckhqdq
    Psllw
    Pslld
    Psllq
    Psrlw
    Psrld
    Psrlq
    Psraw
    Psrad
    Pminsd
    Pmaxsd
    Pmulld
    Packusdw
    Pminub
    Pmaxub
    Pcmpeqq
    Paddsb
    Paddsw
    Paddusb
    Paddusw
    Psubsb
    Psubsw
    Psubusb
    Psubusw
    Pavgb
    Pavgw
    Pmullw
    Pmulhw
    Pmulhuw
    Pmaddwd
    Pmulhrsw
    Pmaddubsw
    Pmuldq
    Pminsw
    Pmaxsw
    Pminsb
    Pmaxsb
    Pminuw
    Pmaxuw
    Pminud
    Pmaxud
    Pcmpgtq
    Unpcklps
    Unpckhps
    Pshufb
}

// Sd and Ss are the info of a 64-bit and a 32-bit scalar float operation.
Sd(op: u8): OpInfo {
    return I(PpF2, Map0F, op, FScalar)
}

Ss(op: u8): OpInfo {
    return I(PpF3, Map0F, op, FScalar)
}

// VecOp.Info is op's opcode and flags (Intel SDM vol. 2 appendix A.3).
VecOp.Info(self): OpInfo {
    return match self {
        .Addsd { Sd(0x58) }
        .Subsd { Sd(0x5C) }
        .Mulsd { Sd(0x59) }
        .Divsd { Sd(0x5E) }
        .Minsd { Sd(0x5D) }
        .Maxsd { Sd(0x5F) }
        .Sqrtsd { Sd(0x51) }
        .Cvtsd2ss { Sd(0x5A) }
        .Addss { Ss(0x58) }
        .Subss { Ss(0x5C) }
        .Mulss { Ss(0x59) }
        .Divss { Ss(0x5E) }
        .Minss { Ss(0x5D) }
        .Maxss { Ss(0x5F) }
        .Sqrtss { Ss(0x51) }
        .Cvtss2sd { Ss(0x5A) }
        .Addpd { I(Pp66, Map0F, 0x58, FComm) }
        .Subpd { I(Pp66, Map0F, 0x5C, 0) }
        .Mulpd { I(Pp66, Map0F, 0x59, FComm) }
        .Divpd { I(Pp66, Map0F, 0x5E, 0) }
        .Minpd { I(Pp66, Map0F, 0x5D, 0) }
        .Maxpd { I(Pp66, Map0F, 0x5F, 0) }
        .Andpd { I(Pp66, Map0F, 0x54, FComm) }
        .Andnpd { I(Pp66, Map0F, 0x55, 0) }
        .Orpd { I(Pp66, Map0F, 0x56, FComm) }
        .Xorpd { I(Pp66, Map0F, 0x57, FComm) }
        .Unpcklpd { I(Pp66, Map0F, 0x14, 0) }
        .Unpckhpd { I(Pp66, Map0F, 0x15, 0) }
        .Addps { I(PpNone, Map0F, 0x58, FComm) }
        .Subps { I(PpNone, Map0F, 0x5C, 0) }
        .Mulps { I(PpNone, Map0F, 0x59, FComm) }
        .Divps { I(PpNone, Map0F, 0x5E, 0) }
        .Minps { I(PpNone, Map0F, 0x5D, 0) }
        .Maxps { I(PpNone, Map0F, 0x5F, 0) }
        .Andps { I(PpNone, Map0F, 0x54, FComm) }
        .Andnps { I(PpNone, Map0F, 0x55, 0) }
        .Orps { I(PpNone, Map0F, 0x56, FComm) }
        .Xorps { I(PpNone, Map0F, 0x57, FComm) }
        .Paddb { I(Pp66, Map0F, 0xFC, FInt | FComm) }
        .Paddw { I(Pp66, Map0F, 0xFD, FInt | FComm) }
        .Paddd { I(Pp66, Map0F, 0xFE, FInt | FComm) }
        .Paddq { I(Pp66, Map0F, 0xD4, FInt | FComm) }
        .Psubb { I(Pp66, Map0F, 0xF8, FInt) }
        .Psubw { I(Pp66, Map0F, 0xF9, FInt) }
        .Psubd { I(Pp66, Map0F, 0xFA, FInt) }
        .Psubq { I(Pp66, Map0F, 0xFB, FInt) }
        .Pmuludq { I(Pp66, Map0F, 0xF4, FInt | FComm) }
        .Pand { I(Pp66, Map0F, 0xDB, FInt | FComm) }
        .Pandn { I(Pp66, Map0F, 0xDF, FInt) }
        .Por { I(Pp66, Map0F, 0xEB, FInt | FComm) }
        .Pxor { I(Pp66, Map0F, 0xEF, FInt | FComm) }
        .Pcmpeqb { I(Pp66, Map0F, 0x74, FInt | FComm) }
        .Pcmpeqw { I(Pp66, Map0F, 0x75, FInt | FComm) }
        .Pcmpeqd { I(Pp66, Map0F, 0x76, FInt | FComm) }
        .Pcmpgtb { I(Pp66, Map0F, 0x64, FInt) }
        .Pcmpgtw { I(Pp66, Map0F, 0x65, FInt) }
        .Pcmpgtd { I(Pp66, Map0F, 0x66, FInt) }
        .Packsswb { I(Pp66, Map0F, 0x63, FInt) }
        .Packssdw { I(Pp66, Map0F, 0x6B, FInt) }
        .Packuswb { I(Pp66, Map0F, 0x67, FInt) }
        .Punpcklbw { I(Pp66, Map0F, 0x60, FInt) }
        .Punpcklwd { I(Pp66, Map0F, 0x61, FInt) }
        .Punpckldq { I(Pp66, Map0F, 0x62, FInt) }
        .Punpcklqdq { I(Pp66, Map0F, 0x6C, FInt) }
        .Punpckhbw { I(Pp66, Map0F, 0x68, FInt) }
        .Punpckhwd { I(Pp66, Map0F, 0x69, FInt) }
        .Punpckhdq { I(Pp66, Map0F, 0x6A, FInt) }
        .Punpckhqdq { I(Pp66, Map0F, 0x6D, FInt) }
        .Psllw { I(Pp66, Map0F, 0xF1, FInt | FCount) }
        .Pslld { I(Pp66, Map0F, 0xF2, FInt | FCount) }
        .Psllq { I(Pp66, Map0F, 0xF3, FInt | FCount) }
        .Psrlw { I(Pp66, Map0F, 0xD1, FInt | FCount) }
        .Psrld { I(Pp66, Map0F, 0xD2, FInt | FCount) }
        .Psrlq { I(Pp66, Map0F, 0xD3, FInt | FCount) }
        .Psraw { I(Pp66, Map0F, 0xE1, FInt | FCount) }
        .Psrad { I(Pp66, Map0F, 0xE2, FInt | FCount) }
        .Pminsd { I(Pp66, Map0F38, 0x39, FInt | FSse41) }
        .Pmaxsd { I(Pp66, Map0F38, 0x3D, FInt | FSse41) }
        .Pmulld { I(Pp66, Map0F38, 0x40, FInt | FSse41) }
        .Packusdw { I(Pp66, Map0F38, 0x2B, FInt | FSse41) }
        .Pminub { I(Pp66, Map0F, 0xDA, FInt | FComm) }
        .Pmaxub { I(Pp66, Map0F, 0xDE, FInt | FComm) }
        .Pcmpeqq { I(Pp66, Map0F38, 0x29, FInt | FSse41) }
        .Paddsb { I(Pp66, Map0F, 0xEC, FInt | FComm) }
        .Paddsw { I(Pp66, Map0F, 0xED, FInt | FComm) }
        .Paddusb { I(Pp66, Map0F, 0xDC, FInt | FComm) }
        .Paddusw { I(Pp66, Map0F, 0xDD, FInt | FComm) }
        .Psubsb { I(Pp66, Map0F, 0xE8, FInt) }
        .Psubsw { I(Pp66, Map0F, 0xE9, FInt) }
        .Psubusb { I(Pp66, Map0F, 0xD8, FInt) }
        .Psubusw { I(Pp66, Map0F, 0xD9, FInt) }
        .Pavgb { I(Pp66, Map0F, 0xE0, FInt | FComm) }
        .Pavgw { I(Pp66, Map0F, 0xE3, FInt | FComm) }
        .Pmullw { I(Pp66, Map0F, 0xD5, FInt | FComm) }
        .Pmulhw { I(Pp66, Map0F, 0xE5, FInt | FComm) }
        .Pmulhuw { I(Pp66, Map0F, 0xE4, FInt | FComm) }
        .Pmaddwd { I(Pp66, Map0F, 0xF5, FInt | FComm) }
        .Pmulhrsw { I(Pp66, Map0F38, 0x0B, FInt | FSsse3) }
        .Pmaddubsw { I(Pp66, Map0F38, 0x04, FInt | FSsse3) }
        .Pmuldq { I(Pp66, Map0F38, 0x28, FInt | FSse41) }
        .Pminsw { I(Pp66, Map0F, 0xEA, FInt | FComm) }
        .Pmaxsw { I(Pp66, Map0F, 0xEE, FInt | FComm) }
        .Pminsb { I(Pp66, Map0F38, 0x38, FInt | FSse41) }
        .Pmaxsb { I(Pp66, Map0F38, 0x3C, FInt | FSse41) }
        .Pminuw { I(Pp66, Map0F38, 0x3A, FInt | FSse41) }
        .Pmaxuw { I(Pp66, Map0F38, 0x3E, FInt | FSse41) }
        .Pminud { I(Pp66, Map0F38, 0x3B, FInt | FSse41) }
        .Pmaxud { I(Pp66, Map0F38, 0x3F, FInt | FSse41) }
        .Pcmpgtq { I(Pp66, Map0F38, 0x37, FInt | FSse42) }
        .Unpcklps { I(PpNone, Map0F, 0x14, 0) }
        .Unpckhps { I(PpNone, Map0F, 0x15, 0) }
        .Pshufb { I(Pp66, Map0F38, 0x00, FInt | FSsse3) }
    }
}

/// A one-source operation: `op dst, src` in both encodings (VEX.vvvv unused). The converts and widening moves change
/// the lane count, so one side is half as wide: `cvtps2pd`, `cvtdq2pd` and `pmovsx*`/`pmovzx*` read half a vector,
/// `cvtpd2ps`, `cvtpd2dq` and `cvttpd2dq` write half of one. `ucomisd`, `ucomiss` and `ptest` write the flags only.
export enum VecUn: u8 {
    Sqrtpd
    Sqrtps
    Cvtps2pd
    Cvtpd2ps
    Cvtdq2pd
    Cvtpd2dq
    Cvttpd2dq
    Cvtdq2ps
    Cvtps2dq
    Cvttps2dq
    Ucomisd
    Ucomiss
    Pabsb
    Pabsw
    Pabsd
    Movddup
    Pmovsxbw
    Pmovsxwd
    Pmovsxdq
    Pmovzxbw
    Pmovzxwd
    Pmovzxdq
    Ptest
}

// A VecUn's lane shape (UnInfo.shape).
const ShapeSame: u8 = 0
const ShapeHalfSrc: u8 = 1
const ShapeHalfDst: u8 = 2
const ShapeScalar64: u8 = 3
const ShapeScalar32: u8 = 4
const ShapeDup64: u8 = 5

// A VecUn's opcode, shape and feature flags.
struct UnInfo {
    code: Code
    shape: u8
    flags: u8
}

// U builds an UnInfo.
U(pp: u8, map: u8, op: u8, shape: u8, flags: u8): UnInfo {
    return UnInfo(code: C(pp, map, op), shape: shape, flags: flags)
}

// VecUn.Info is op's opcode, shape and flags.
VecUn.Info(self): UnInfo {
    return match self {
        .Sqrtpd { U(Pp66, Map0F, 0x51, ShapeSame, 0) }
        .Sqrtps { U(PpNone, Map0F, 0x51, ShapeSame, 0) }
        .Cvtps2pd { U(PpNone, Map0F, 0x5A, ShapeHalfSrc, 0) }
        .Cvtpd2ps { U(Pp66, Map0F, 0x5A, ShapeHalfDst, 0) }
        .Cvtdq2pd { U(PpF3, Map0F, 0xE6, ShapeHalfSrc, 0) }
        .Cvtpd2dq { U(PpF2, Map0F, 0xE6, ShapeHalfDst, 0) }
        .Cvttpd2dq { U(Pp66, Map0F, 0xE6, ShapeHalfDst, 0) }
        .Cvtdq2ps { U(PpNone, Map0F, 0x5B, ShapeSame, 0) }
        .Cvtps2dq { U(Pp66, Map0F, 0x5B, ShapeSame, 0) }
        .Cvttps2dq { U(PpF3, Map0F, 0x5B, ShapeSame, 0) }
        .Ucomisd { U(Pp66, Map0F, 0x2E, ShapeScalar64, 0) }
        .Ucomiss { U(PpNone, Map0F, 0x2E, ShapeScalar32, 0) }
        .Pabsb { U(Pp66, Map0F38, 0x1C, ShapeSame, FInt | FSsse3) }
        .Pabsw { U(Pp66, Map0F38, 0x1D, ShapeSame, FInt | FSsse3) }
        .Pabsd { U(Pp66, Map0F38, 0x1E, ShapeSame, FInt | FSsse3) }
        .Movddup { U(PpF2, Map0F, 0x12, ShapeDup64, FSse3) }
        .Pmovsxbw { U(Pp66, Map0F38, 0x20, ShapeHalfSrc, FInt | FSse41) }
        .Pmovsxwd { U(Pp66, Map0F38, 0x23, ShapeHalfSrc, FInt | FSse41) }
        .Pmovsxdq { U(Pp66, Map0F38, 0x25, ShapeHalfSrc, FInt | FSse41) }
        .Pmovzxbw { U(Pp66, Map0F38, 0x30, ShapeHalfSrc, FInt | FSse41) }
        .Pmovzxwd { U(Pp66, Map0F38, 0x33, ShapeHalfSrc, FInt | FSse41) }
        .Pmovzxdq { U(Pp66, Map0F38, 0x35, ShapeHalfSrc, FInt | FSse41) }
        .Ptest { U(Pp66, Map0F38, 0x17, ShapeSame, FSse41) }
    }
}

/// A move between vector registers and memory. `Movsd` and `Movss` move one scalar and have only memory forms here
/// (a register copy is `Movapd` / `Movaps`, which has no dependency on the destination's old value); the rest move a
/// whole vector, `Movap*` and `Movdqa` needing an aligned address.
export enum VecMove: u8 {
    Movsd
    Movss
    Movapd
    Movupd
    Movaps
    Movups
    Movdqa
    Movdqu
}

// VecMove.Load is op's load opcode (`op x, x/m`); its store (`op x/m, x`) is the next opcode for the 10 and 28 rows and
// 7F for the 6F row.
VecMove.Load(self): Code {
    return match self {
        .Movsd { C(PpF2, Map0F, 0x10) }
        .Movss { C(PpF3, Map0F, 0x10) }
        .Movapd { C(Pp66, Map0F, 0x28) }
        .Movupd { C(Pp66, Map0F, 0x10) }
        .Movaps { C(PpNone, Map0F, 0x28) }
        .Movups { C(PpNone, Map0F, 0x10) }
        .Movdqa { C(Pp66, Map0F, 0x6F) }
        .Movdqu { C(PpF3, Map0F, 0x6F) }
    }
}

// VecMove.Store is op's store opcode.
VecMove.Store(self): Code {
    c := self.Load()
    return C(c.pp, c.map, if c.op == 0x6F { 0x7F } else { c.op + 1 })
}

// VecMove.Scalar is true for the scalar moves.
VecMove.Scalar(self): bool {
    return self == VecMove.Movsd || self == VecMove.Movss
}

/// A shuffle of one source by an 8-bit control: of the dwords (`pshufd`), or of the low or high four words.
export enum VecShuf: u8 {
    Pshufd
    Pshuflw
    Pshufhw
}

// VecShuf.Info is op's opcode.
VecShuf.Info(self): OpInfo {
    return match self {
        .Pshufd { I(Pp66, Map0F, 0x70, FInt) }
        .Pshuflw { I(PpF2, Map0F, 0x70, FInt) }
        .Pshufhw { I(PpF3, Map0F, 0x70, FInt) }
    }
}

/// A shift of every lane by an immediate count; the tag orders them as `VecShiftImm.Info` lists them. `Psrldq` and
/// `Pslldq` shift whole 128-bit lanes by bytes.
export enum VecShiftImm: u8 {
    Psllw
    Pslld
    Psllq
    Psrlw
    Psrld
    Psrlq
    Psraw
    Psrad
    Psrldq
    Pslldq
}

// An immediate shift's opcode (66 0F 71, 72 or 73) and its ModRM.reg digit (Intel SDM vol. 2 PSLLW, `/6 ib`).
struct ShiftInfo {
    code: Code
    digit: u8
}

// Sh builds a ShiftInfo of opcode 66 0F op with digit.
Sh(op: u8, digit: u8): ShiftInfo {
    return ShiftInfo(code: C(Pp66, Map0F, op), digit: digit)
}

// VecShiftImm.Info is op's opcode and digit.
VecShiftImm.Info(self): ShiftInfo {
    return match self {
        .Psllw { Sh(0x71, 6) }
        .Pslld { Sh(0x72, 6) }
        .Psllq { Sh(0x73, 6) }
        .Psrlw { Sh(0x71, 2) }
        .Psrld { Sh(0x72, 2) }
        .Psrlq { Sh(0x73, 2) }
        .Psraw { Sh(0x71, 4) }
        .Psrad { Sh(0x72, 4) }
        .Psrldq { Sh(0x73, 3) }
        .Pslldq { Sh(0x73, 7) }
    }
}

/// A packed or scalar float compare with a predicate (`cmppd`, `cmpps`, `cmpsd`, `cmpss`): each lane becomes all
/// ones or zero.
export enum VecCmp: u8 {
    Cmppd
    Cmpps
    Cmpsd
    Cmpss
}

// VecCmp.Info is op's opcode, with FScalar for `cmpsd` and `cmpss`.
VecCmp.Info(self): OpInfo {
    return match self {
        .Cmppd { I(Pp66, Map0F, 0xC2, 0) }
        .Cmpps { I(PpNone, Map0F, 0xC2, 0) }
        .Cmpsd { I(PpF2, Map0F, 0xC2, FScalar) }
        .Cmpss { I(PpF3, Map0F, 0xC2, FScalar) }
    }
}

/// A compare predicate, the imm8 of `cmp*` (Intel SDM vol. 2 CMPPD table 3-1): the eight the legacy forms have, which
/// the VEX forms keep. `Unord` and `Ord` test for NaN.
export enum CmpPred: u8 {
    Eq
    Lt
    Le
    Unord
    Neq
    Nlt
    Nle
    Ord
}

/// A rounding mode of `roundsd` (13 BI6's `floor`, `ceil` and `trunc`); the encoder sets imm8 bit 3 too, so the
/// rounding raises no precision exception (Intel SDM vol. 2 ROUNDSD).
export enum RoundMode: u8 {
    /// To nearest, ties to even.
    Nearest
    /// Toward negative infinity: `Math.floor`.
    Floor
    /// Toward positive infinity: `Math.ceil`.
    Ceil
    /// Toward zero: `Math.trunc`.
    Trunc
}

// The imm8 bit that suppresses the precision exception.
const RoundInexact: u8 = 8

/// A move of a vector's sign bits into a general register (`movmskpd`, `movmskps`, `pmovmskb`).
export enum VecMask: u8 {
    Movmskpd
    Movmskps
    Pmovmskb
}

// VecMask.Info is op's opcode, with FInt for `pmovmskb`, whose 256-bit form is AVX2's.
VecMask.Info(self): OpInfo {
    return match self {
        .Movmskpd { I(Pp66, Map0F, 0x50, 0) }
        .Movmskps { I(PpNone, Map0F, 0x50, 0) }
        .Pmovmskb { I(Pp66, Map0F, 0xD7, FInt) }
    }
}

/// A VEX-only extract of a 256-bit register's low or high 128 bits: of floats (AVX) or integers (AVX2).
export enum VecExtract: u8 {
    Vextractf128
    Vextracti128
}

// VecExtract.Info is op's opcode, with FInt for the AVX2 form.
VecExtract.Info(self): OpInfo {
    return match self {
        .Vextractf128 { I(Pp66, Map0F3A, 0x19, 0) }
        .Vextracti128 { I(Pp66, Map0F3A, 0x39, FInt) }
    }
}

/// A VEX-only broadcast of one element to every lane: a double (`vbroadcastsd`, 256-bit only; from memory AVX, from a
/// register AVX2), a float (`vbroadcastss`; from memory AVX, from a register AVX2), or a byte, word, dword, or qword
/// (`vpbroadcastb`, `vpbroadcastw`, `vpbroadcastd`, `vpbroadcastq`, AVX2).
export enum VecBcast: u8 {
    Vbroadcastsd
    Vpbroadcastd
    Vpbroadcastq
    Vbroadcastss
    Vpbroadcastb
    Vpbroadcastw
}

// VecBcast.Code is op's opcode; Enc.BcastOk decides its feature.
VecBcast.Code(self): Code {
    return match self {
        .Vbroadcastsd { C(Pp66, Map0F38, 0x19) }
        .Vpbroadcastd { C(Pp66, Map0F38, 0x58) }
        .Vpbroadcastq { C(Pp66, Map0F38, 0x59) }
        .Vbroadcastss { C(Pp66, Map0F38, 0x18) }
        .Vpbroadcastb { C(Pp66, Map0F38, 0x78) }
        .Vpbroadcastw { C(Pp66, Map0F38, 0x79) }
    }
}

/// A two-source vector operation with an 8-bit immediate control (`shufps`, `shufpd`, `palignr`, `pblendw`, `blendps`,
/// `blendpd`): `op dst, src, imm8` in the legacy form, `vop dst, a, b, imm8` in the VEX form.
export enum VecBinImm: u8 {
    Shufps
    Shufpd
    Palignr
    Pblendw
    Blendps
    Blendpd
}

// VecBinImm.Info is op's opcode and feature flags.
VecBinImm.Info(self): OpInfo {
    return match self {
        .Shufps { I(PpNone, Map0F, 0xC6, 0) }
        .Shufpd { I(Pp66, Map0F, 0xC6, 0) }
        .Palignr { I(Pp66, Map0F3A, 0x0F, FInt | FSsse3) }
        .Pblendw { I(Pp66, Map0F3A, 0x0E, FInt | FSse41) }
        .Blendps { I(Pp66, Map0F3A, 0x0C, FSse41) }
        .Blendpd { I(Pp66, Map0F3A, 0x0D, FSse41) }
    }
}
