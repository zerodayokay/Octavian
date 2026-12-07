// The vector forms' expected text for the 12-jit.md 3.12 harness (tests_vec_disasm.mk), in llvm-objdump's Intel
// syntax as probed on llvm-objdump 21.1.8 (status L3-PF1): a VEX form's mnemonic takes a `v`; a 256-bit register
// is `ymm`; a memory operand's keyword is its access size (`qword ptr` for a double, `xmmword ptr` for 128 bits,
// `ymmword ptr` for 256); vector immediates print unsigned; `cmp*` prints its predicate in the mnemonic; legacy
// `pblendvb` prints its implicit `xmm0`; shuffles carry a `# ...` comment, which StripComments drops.

const VecOpNames: [112]str = [
    "addsd", "subsd", "mulsd", "divsd", "minsd", "maxsd", "sqrtsd", "cvtsd2ss",
    "addss", "subss", "mulss", "divss", "minss", "maxss", "sqrtss", "cvtss2sd",
    "addpd", "subpd", "mulpd", "divpd", "minpd", "maxpd", "andpd", "andnpd", "orpd", "xorpd", "unpcklpd", "unpckhpd",
    "addps", "subps", "mulps", "divps", "minps", "maxps", "andps", "andnps", "orps", "xorps",
    "paddb", "paddw", "paddd", "paddq", "psubb", "psubw", "psubd", "psubq", "pmuludq", "pand", "pandn", "por", "pxor",
    "pcmpeqb", "pcmpeqw", "pcmpeqd", "pcmpgtb", "pcmpgtw", "pcmpgtd", "packsswb", "packssdw", "packuswb",
    "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq", "punpckhbw", "punpckhwd", "punpckhdq", "punpckhqdq",
    "psllw", "pslld", "psllq", "psrlw", "psrld", "psrlq", "psraw", "psrad", "pminsd", "pmaxsd",
    "pmulld", "packusdw", "pminub", "pmaxub", "pcmpeqq",
    "paddsb", "paddsw", "paddusb", "paddusw", "psubsb", "psubsw", "psubusb", "psubusw",
    "pavgb", "pavgw", "pmullw", "pmulhw", "pmulhuw", "pmaddwd", "pmulhrsw", "pmaddubsw", "pmuldq",
    "pminsw", "pmaxsw", "pminsb", "pmaxsb", "pminuw", "pmaxuw", "pminud", "pmaxud",
    "pcmpgtq", "unpcklps", "unpckhps", "pshufb",
]
const VecUnNames: [23]str = [
    "sqrtpd", "sqrtps", "cvtps2pd", "cvtpd2ps", "cvtdq2pd", "cvtpd2dq", "cvttpd2dq",
    "cvtdq2ps", "cvtps2dq", "cvttps2dq", "ucomisd", "ucomiss",
    "pabsb", "pabsw", "pabsd", "movddup",
    "pmovsxbw", "pmovsxwd", "pmovsxdq", "pmovzxbw", "pmovzxwd", "pmovzxdq", "ptest",
]
const VecMoveNames: [8]str = ["movsd", "movss", "movapd", "movupd", "movaps", "movups", "movdqa", "movdqu"]
const VecShufNames: [3]str = ["pshufd", "pshuflw", "pshufhw"]
const VecShiftNames: [10]str = ["psllw", "pslld", "psllq", "psrlw", "psrld", "psrlq", "psraw", "psrad", "psrldq", "pslldq"]
const VecCmpSuffixes: [4]str = ["pd", "ps", "sd", "ss"]
const CmpPredNames: [8]str = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"]
const VecMaskNames: [3]str = ["movmskpd", "movmskps", "pmovmskb"]
const VecExtractNames: [2]str = ["vextractf128", "vextracti128"]
const VecBcastNames: [6]str = ["vbroadcastsd", "vpbroadcastd", "vpbroadcastq", "vbroadcastss", "vpbroadcastb", "vpbroadcastw"]
const VecBinImmNames: [6]str = ["shufps", "shufpd", "palignr", "pblendw", "blendps", "blendpd"]
const ShiftXNames: [4]str = ["", "shlx", "sarx", "shrx"]

// The counts of each operation enum, to sweep them by tag.
const VecOpCount: int = 112
const VecUnCount: int = 23
const VecMoveCount: int = 8
const VecShiftCount: int = 10
const VecCmpCount: int = 4
const VecBcastCount: int = 6
const VecBinImmCount: int = 6

// The keyword of a memory operand by access size.
const BytePtr: str = "byte ptr "
const WordPtr: str = "word ptr "
const DwordPtr: str = "dword ptr "
const QwordPtr: str = "qword ptr "
const XmmwordPtr: str = "xmmword ptr "
const YmmwordPtr: str = "ymmword ptr "

// Commutes is true when op's two sources commute: bitwise, or IEEE arithmetic up to which NaN payload a lane returns
// when both are NaN, which no program observes (12-jit.md J6). Written from each instruction's operation in the
// Intel SDM, apart from the encoder's FComm flags, so that the expected text checks them (Harness.VexOp).
Commutes(op: VecOp): bool {
    return match op {
        .Addpd | .Mulpd | .Andpd | .Orpd | .Xorpd | .Addps | .Mulps | .Andps | .Orps | .Xorps { true }
        .Paddb | .Paddw | .Paddd | .Paddq | .Pmuludq | .Pand | .Por | .Pxor | .Pcmpeqb | .Pcmpeqw | .Pcmpeqd { true }
        .Pminsd | .Pmaxsd | .Pmulld | .Pminub | .Pmaxub | .Pcmpeqq { true }
        .Paddsb | .Paddsw | .Paddusb | .Paddusw | .Pavgb | .Pavgw { true }
        .Pmullw | .Pmulhw | .Pmulhuw | .Pmaddwd | .Pmulhrsw | .Pmuldq { true }
        .Pminsw | .Pmaxsw | .Pminsb | .Pmaxsb | .Pminuw | .Pmaxuw | .Pminud | .Pmaxud { true }
        _ { false }
    }
}

// Symmetric is true when compare predicate p gives the same lanes with its sources swapped (Intel SDM CMPPD
// table 3-1), apart from the encoder's CmpSwaps (Harness.Compares).
Symmetric(p: CmpPred): bool {
    return match p {
        .Eq | .Unord | .Neq | .Ord { true }
        _ { false }
    }
}

// ShortSwap is true when a VEX form whose sources may be swapped takes them swapped: only b needs REX.B, and the
// two-byte prefix, which can say REX.R and a high VEX.vvvv but no REX.B, then encodes it (Intel SDM vol. 2 2.3.5).
ShortSwap(a: Xmm, b: Xmm): bool {
    return u8(b) >= 8 && u8(a) < 8
}

// XAt is the XMM register with hardware number i (0..15).
XAt(i: int): Xmm {
    return Cast[Xmm](Trunc[u8](i % 16))
}

// VecOpAt, VecUnAt and VecMoveAt are the operations with tag i.
VecOpAt(i: int): VecOp {
    return Cast[VecOp](Trunc[u8](i))
}

VecUnAt(i: int): VecUn {
    return Cast[VecUn](Trunc[u8](i))
}

VecMoveAt(i: int): VecMove {
    return Cast[VecMove](Trunc[u8](i))
}

// VecPtr is the keyword of a whole vector of length l.
VecPtr(l: VecLen): str {
    return if l == VecLen.L256 { YmmwordPtr } else { XmmwordPtr }
}

// HalfPtr is the keyword of half a vector of length l.
HalfPtr(l: VecLen): str {
    return if l == VecLen.L256 { XmmwordPtr } else { QwordPtr }
}

// Listing.VMn starts a line with mnemonic name, with a `v` for a VEX form.
Listing.VMn(mut self, vex: bool, name: str): OutOfMemory!void {
    if vex {
        try self.Str("v")
    }
    try self.Mn(name)
}

// Listing.X appends vector register x at length l.
Listing.X(mut self, l: VecLen, x: Xmm): OutOfMemory!void {
    try self.Sep()
    try self.Str(if l == VecLen.L256 { "ymm" } else { "xmm" })
    n := u8(x)
    if n >= 10 {
        try self.Str("1")
    }
    try self.Str(HexDigits[Cast[int](n % 10)..Cast[int](n % 10) + 1])
}

// Listing.VMem appends memory operand m with keyword ptr.
Listing.VMem(mut self, ptr: str, m: &Mem): OutOfMemory!void {
    try self.Sep()
    try self.Str(ptr)
    try self.Addr(m)
}

// VecOpPtr is the keyword of a VecOp's memory source at length l: its scalar's size (F3 is the `ss` prefix, F2 the
// `sd` one), or 128 bits for a shift count.
VecOpPtr(info: &OpInfo, l: VecLen): str {
    if info.Has(FScalar) {
        return if info.code.pp == PpF3 { DwordPtr } else { QwordPtr }
    }
    return if info.Has(FCount) { XmmwordPtr } else { VecPtr(l) }
}

// VecUnLens is the length of a VecUn's destination and source at length l, by its shape.
VecUnLens(op: VecUn, l: VecLen): (d: VecLen, s: VecLen) {
    return match op.Info().shape {
        ShapeHalfSrc { (d: l, s: VecLen.L128) }
        ShapeHalfDst { (d: VecLen.L128, s: l) }
        _ { (d: l, s: l) }
    }
}

// VecUnPtr is the keyword of a VecUn's memory source at length l.
VecUnPtr(op: VecUn, l: VecLen): str {
    return match op.Info().shape {
        ShapeHalfSrc { HalfPtr(l) }
        ShapeScalar64 { QwordPtr }
        ShapeScalar32 { DwordPtr }
        ShapeDup64 { if l == VecLen.L256 { YmmwordPtr } else { QwordPtr } }
        _ { VecPtr(l) }
    }
}

// MovePtr is the keyword of a move's memory operand at length l.
MovePtr(op: VecMove, l: VecLen): str {
    return match op {
        .Movsd { QwordPtr }
        .Movss { DwordPtr }
        _ { VecPtr(l) }
    }
}

// GprPtr is the keyword of a general-register-sized memory operand at width w (W32 or W64).
GprPtr(w: Width): str {
    return if w == Width.W64 { QwordPtr } else { DwordPtr }
}

// Stripped is line without llvm-objdump's trailing `# ...` comment and the spaces before it.
Stripped(line: str): str {
    k := line.Find("#") else {
        return line
    }
    var end := k
    for end > 0 && (line.AsBytes()[end - 1] == 32 || line.AsBytes()[end - 1] == 9) {
        end -= 1
    }
    return line[0..end]
}
// VecInstructions is Instructions(a, out) with each line Stripped.
VecInstructions(a: &Arena, out: str into a): OutOfMemory!List[str] from a {
    lines := try Instructions(a, out)
    var clean := List[str].New(a)
    for line in lines.Items() {
        try clean.Push(Stripped(line))
    }
    return clean
}
