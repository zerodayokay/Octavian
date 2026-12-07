// Tests of the L4-19 forms' rules: J9's feature assertion (a form outside the code object's set is refused with
// `NoFeature`, never emitted, and the refusal is sticky), stub mode on the forms that write a general register
// (J21), the forms with no encoding, and byte-exact checks of the prefix choices (12-jit.md 3.3, 3.4).

import oct_platform.cpu

// Each feature-gated exported form once, emitted into e: index i picks the form, and FeatureOf(i) is what it needs.
const GatedForms: int = 47

EmitGated(e: mut Enc, i: int) {
    m := Mem.Plus(Gpr.Rax, DispWord)
    match i {
        0 { e.SseRR(VecOp.Pminsd, Xmm.X0, Xmm.X1) }
        1 { e.SseRM(VecOp.Pmaxsd, Xmm.X0, m) }
        2 { e.Roundsd(RoundMode.Floor, Xmm.X0, Xmm.X1) }
        3 { e.RoundsdRM(RoundMode.Ceil, Xmm.X0, m) }
        4 { e.Pblendvb(Xmm.X1, Xmm.X2) }
        5 { e.PblendvbRM(Xmm.X1, m) }
        6 { e.BitCountRR(BitCount.Popcnt, Width.W32, Gpr.Rax, Gpr.Rcx) }
        7 { e.BitCountRM(BitCount.Popcnt, Width.W64, Gpr.Rax, m) }
        8 { e.BitCountRR(BitCount.Lzcnt, Width.W64, Gpr.Rax, Gpr.Rcx) }
        9 { e.BitCountRM(BitCount.Lzcnt, Width.W32, Gpr.Rax, m) }
        10 { e.BitCountRR(BitCount.Tzcnt, Width.W16, Gpr.Rax, Gpr.Rcx) }
        11 { e.BitCountRM(BitCount.Tzcnt, Width.W32, Gpr.Rax, m) }
        12 { e.AndnRRR(Width.W32, Gpr.Rax, Gpr.Rcx, Gpr.Rdx) }
        13 { e.AndnRRM(Width.W64, Gpr.Rax, Gpr.Rcx, m) }
        14 { e.ShiftXRRR(ShiftX.Shlx, Width.W64, Gpr.Rax, Gpr.Rcx, Gpr.Rdx) }
        15 { e.ShiftXRMR(ShiftX.Sarx, Width.W32, Gpr.Rax, m, Gpr.Rdx) }
        16 { e.VexRRR(VecOp.Addpd, VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2) }
        17 { e.VexRRM(VecOp.Mulsd, VecLen.L128, Xmm.X0, Xmm.X1, m) }
        18 { e.VexUnRR(VecUn.Sqrtpd, VecLen.L256, Xmm.X0, Xmm.X1) }
        19 { e.VexUnRM(VecUn.Ucomisd, VecLen.L128, Xmm.X0, m) }
        20 { e.VexLoad(VecMove.Movdqu, VecLen.L256, Xmm.X0, m) }
        21 { e.VexStore(VecMove.Movsd, VecLen.L128, m, Xmm.X0) }
        22 { e.VexMov(VecMove.Movaps, VecLen.L256, Xmm.X0, Xmm.X9) }
        23 { e.VexShufRR(VecShuf.Pshufd, VecLen.L128, Xmm.X0, Xmm.X1, 0x1B) }
        24 { e.VexShufRM(VecShuf.Pshuflw, VecLen.L128, Xmm.X0, m, 0x1B) }
        25 { e.VexShiftI(VecShiftImm.Psrad, VecLen.L128, Xmm.X0, Xmm.X1, 3) }
        26 { e.VexCmpRRR(VecCmp.Cmppd, CmpPred.Lt, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2) }
        27 { e.VexCmpRRM(VecCmp.Cmpsd, CmpPred.Eq, VecLen.L128, Xmm.X0, Xmm.X1, m) }
        28 { e.Vroundsd(RoundMode.Trunc, Xmm.X0, Xmm.X1, Xmm.X2) }
        29 { e.VroundsdRRM(RoundMode.Floor, Xmm.X0, Xmm.X1, m) }
        30 { e.Vpblendvb(VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2, Xmm.X3) }
        31 { e.VmovdXR(Width.W64, Xmm.X0, Gpr.Rax) }
        32 { e.VmovdRX(Width.W32, Gpr.Rax, Xmm.X0) }
        33 { e.Vcvtsi2sdXR(Width.W64, Xmm.X0, Xmm.X1, Gpr.Rax) }
        34 { e.Vcvtsi2sdXM(Width.W32, Xmm.X0, Xmm.X1, m) }
        35 { e.Vcvttsd2siRX(Width.W64, Gpr.Rax, Xmm.X0) }
        36 { e.Vcvttsd2siRM(Width.W32, Gpr.Rax, m) }
        37 { e.VmovmskRX(VecMask.Movmskpd, VecLen.L128, Gpr.Rax, Xmm.X0) }
        38 { e.Vzeroupper() }
        39 { e.VextractRR(VecExtract.Vextractf128, Xmm.X0, Xmm.X1, true) }
        // From here each form needs AVX2.
        40 { e.VextractMR(VecExtract.Vextracti128, m, Xmm.X1, false) }
        41 { e.VexRRR(VecOp.Paddd, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2) }
        42 { e.VbroadcastRR(VecBcast.Vpbroadcastd, VecLen.L256, Xmm.X0, Xmm.X1) }
        43 { e.VbroadcastRR(VecBcast.Vbroadcastsd, VecLen.L256, Xmm.X0, Xmm.X1) }
        44 { e.VpblendvbRRM(VecLen.L256, Xmm.X0, Xmm.X1, m, Xmm.X3) }
        45 { e.VmovmskRX(VecMask.Pmovmskb, VecLen.L256, Gpr.Rax, Xmm.X0) }
        _ { e.VbroadcastRM(VecBcast.Vbroadcastsd, VecLen.L256, Xmm.X0, m) }
    }
}

// FeatureOf is the feature form i of EmitGated needs.
FeatureOf(i: int): cpu.Feature {
    if i <= 5 {
        return cpu.Feature.Sse41
    }
    if i <= 7 {
        return cpu.Feature.Popcnt
    }
    if i <= 9 {
        return cpu.Feature.Lzcnt
    }
    if i <= 13 {
        return cpu.Feature.Bmi1
    }
    if i <= 15 {
        return cpu.Feature.Bmi2
    }
    if i >= 40 && i <= 45 {
        return cpu.Feature.Avx2
    }
    // 16..39, and 46 (vbroadcastsd from memory).
    return cpu.Feature.Avx
}

const Sets: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]

test "masm_x64 J9: a form outside the code object's feature set is refused, never emitted; inside it, emitted" (sys: &System) {
    a := sys.arena
    for set in Sets {
        for i in 0..GatedForms {
            var e := Enc.NewFor(a, set)
            EmitGated(mut e, i)
            if set.Has(FeatureOf(i)) {
                Assert(e.Failure() == Fault.None && e.Offset() > 0)
            } else {
                Assert(Refused(&e, Fault.NoFeature))
            }
        }
    }
    // Enc.New and Asm.New assume the baseline: every gated form is refused there.
    for i in 0..GatedForms {
        var e := Enc.New(a)
        EmitGated(mut e, i)
        Assert(Refused(&e, Fault.NoFeature))
    }
    Assert(Asm.New(a).enc.Features() == cpu.FeatureSet.Baseline)
    Assert(Asm.NewFor(a, cpu.FeatureSet.V2).enc.Features() == cpu.FeatureSet.V2)
}

test "masm_x64 J9: SSE2's forms need no feature; a refusal is sticky" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.SseRR(VecOp.Addsd, Xmm.X0, Xmm.X1)
    e.SseRR(VecOp.Paddd, Xmm.X0, Xmm.X1)
    e.SseLoad(VecMove.Movsd, Xmm.X0, Mem.At(Gpr.Rax))
    e.Cvtsi2sdXR(Width.W64, Xmm.X0, Gpr.Rax)
    e.SseShiftI(VecShiftImm.Psrldq, Xmm.X0, 8)
    Assert(e.Failure() == Fault.None)
    n := e.Offset()
    // `lzcnt` without LZCNT would decode as `bsr`: refused, and nothing after it is emitted.
    e.BitCountRR(BitCount.Lzcnt, Width.W32, Gpr.Rax, Gpr.Rcx)
    e.SseRR(VecOp.Addsd, Xmm.X0, Xmm.X1)
    Assert(e.Failure() == Fault.NoFeature && e.Offset() == n)
}

// IsFma is true for the fused multiply-adds' opcodes: map 0F 38, 96-9F, A6-AF and B6-BF (Intel SDM vol. 2
// VFMADD132PD to VFNMSUB231SS).
IsFma(c: Code): bool {
    hi := c.op >> 4
    return c.map == Map0F38 && hi >= 9 && hi <= 0xB && (c.op & 15) >= 6
}

// NoFmaRow is true when c is no FMA opcode and lies in the maps 0F, 0F 38 or 0F 3A, the only ones the legacy and VEX
// encodings here say (AVX-512's maps need EVEX, which the encoder lacks; L-130).
NoFmaRow(c: Code): bool {
    return !IsFma(c) && c.map >= Map0F && c.map <= Map0F3A
}

test "masm_x64 J9: no operation row is a fused multiply-add, and none is outside the maps 0F, 0F 38 and 0F 3A" {
    for t in 0..VecOpCount {
        Assert(NoFmaRow(VecOpAt(t).Info().code))
    }
    for t in 0..VecUnCount {
        Assert(NoFmaRow(VecUnAt(t).Info().code))
    }
    for t in 0..VecMoveCount {
        Assert(NoFmaRow(VecMoveAt(t).Load()) && NoFmaRow(VecMoveAt(t).Store()))
    }
    for t in 0..VecShiftCount {
        Assert(NoFmaRow(Cast[VecShiftImm](Trunc[u8](t)).Info().code))
    }
    for t in 0..3 {
        Assert(NoFmaRow(Cast[VecShuf](Trunc[u8](t)).Info().code) && NoFmaRow(Cast[VecMask](Trunc[u8](t)).Info().code))
    }
    for t in 0..VecCmpCount {
        Assert(NoFmaRow(Cast[VecCmp](Trunc[u8](t)).Info().code))
    }
    for t in 0..VecBcastCount {
        Assert(NoFmaRow(Cast[VecBcast](Trunc[u8](t)).Code()))
    }
    for t in 0..VecBinImmCount {
        Assert(NoFmaRow(Cast[VecBinImm](Trunc[u8](t)).Info().code))
    }
    Assert(NoFmaRow(VecExtract.Vextractf128.Info().code) && NoFmaRow(VecExtract.Vextracti128.Info().code))
    fixed: [7]Code = [RoundsdCode, PblendvbCode, VpblendvbCode, AndnCode, C(Pp66, Map0F38, 0xF7), MovdToX, Cvtsi2sdCode]
    for c in fixed {
        Assert(NoFmaRow(c))
    }
    // The check is live: vfmadd231sd's opcode (VEX.66.0F38.W1 B9) is one.
    Assert(IsFma(C(Pp66, Map0F38, 0xB9)) && !IsFma(C(Pp66, Map0F38, 0x39)))
}

// EmitSse2Rest emits every legacy form that takes no VecOp, each register and memory variant once: SSE2's, so all
// of them need nothing beyond the baseline.
EmitSse2Rest(e: mut Enc, m: Mem) {
    for t in 0..VecUnCount {
        op := VecUnAt(t)
        if (op.Info().flags & FLegacyGate) != 0 {
            continue
        }
        e.SseUnRR(op, Xmm.X0, Xmm.X9)
        e.SseUnRM(op, Xmm.X1, m)
    }
    for t in 0..VecMoveCount {
        mv := VecMoveAt(t)
        e.SseLoad(mv, Xmm.X2, m)
        e.SseStore(mv, m, Xmm.X3)
        if !mv.Scalar() {
            e.SseMov(mv, Xmm.X4, Xmm.X12)
        }
    }
    for t in 0..VecShiftCount {
        e.SseShiftI(Cast[VecShiftImm](Trunc[u8](t)), Xmm.X5, 3)
    }
    for t in 0..3 {
        e.SseShufRR(Cast[VecShuf](Trunc[u8](t)), Xmm.X6, Xmm.X7, 0x1B)
        e.SseShufRM(Cast[VecShuf](Trunc[u8](t)), Xmm.X6, m, 0x1B)
        e.MovmskRX(Cast[VecMask](Trunc[u8](t)), Gpr.Rdx, Xmm.X10)
    }
    for t in 0..VecCmpCount {
        e.SseCmpRR(Cast[VecCmp](Trunc[u8](t)), CmpPred.Nle, Xmm.X8, Xmm.X9)
        e.SseCmpRM(Cast[VecCmp](Trunc[u8](t)), CmpPred.Ord, Xmm.X8, m)
    }
    for w in Dwords {
        e.MovdXR(w, Xmm.X11, Gpr.R9)
        e.MovdRX(w, Gpr.R9, Xmm.X11)
        e.Cvtsi2sdXR(w, Xmm.X12, Gpr.Rcx)
        e.Cvtsi2sdXM(w, Xmm.X12, m)
        e.Cvttsd2siRX(w, Gpr.Rcx, Xmm.X13)
        e.Cvttsd2siRM(w, Gpr.Rcx, m)
    }
}

test "masm_x64 J9: every legacy SSE2 form is emitted under the baseline; of the VecOps only gated ones are refused" (sys: &System) {
    a := sys.arena
    m := Mem.Indexed(Gpr.Rax, Gpr.R11, Scale.S8, DispWord)
    for t in 0..VecOpCount {
        op := VecOpAt(t)
        var e := Enc.New(a)
        e.SseRR(op, Xmm.X0, Xmm.X14)
        e.SseRM(op, Xmm.X15, m)
        if (op.Info().flags & FLegacyGate) != 0 {
            Assert(Refused(&e, Fault.NoFeature))
        } else {
            Assert(e.Failure() == Fault.None && e.Offset() > 0)
        }
    }
    var e := Enc.New(a)
    EmitSse2Rest(mut e, m)
    Assert(e.Failure() == Fault.None && e.Offset() > 0)
}

// Each form that writes a general register, writing dst, into an encoder with every feature.
const GprWriters: int = 15

EmitGprWriter(e: mut Enc, i: int, dst: Gpr) {
    m := Mem.Plus(Gpr.Rax, DispWord)
    match i {
        0 { e.MovdRX(Width.W64, dst, Xmm.X1) }
        1 { e.Cvttsd2siRX(Width.W32, dst, Xmm.X1) }
        2 { e.Cvttsd2siRM(Width.W64, dst, m) }
        3 { e.MovmskRX(VecMask.Pmovmskb, dst, Xmm.X1) }
        4 { e.BitCountRR(BitCount.Popcnt, Width.W64, dst, Gpr.Rcx) }
        5 { e.BitCountRM(BitCount.Lzcnt, Width.W32, dst, m) }
        6 { e.AndnRRR(Width.W64, dst, Gpr.Rcx, Gpr.Rdx) }
        7 { e.AndnRRM(Width.W32, dst, Gpr.Rcx, m) }
        8 { e.ShiftXRRR(ShiftX.Sarx, Width.W32, dst, Gpr.Rcx, Gpr.Rdx) }
        9 { e.ShiftXRMR(ShiftX.Shrx, Width.W64, dst, m, Gpr.Rdx) }
        10 { e.VmovdRX(Width.W32, dst, Xmm.X1) }
        11 { e.Vcvttsd2siRX(Width.W64, dst, Xmm.X1) }
        12 { e.Vcvttsd2siRM(Width.W32, dst, m) }
        13 { e.VmovmskRX(VecMask.Movmskpd, VecLen.L256, dst, Xmm.X1) }
        _ { e.BitCountRR(BitCount.Tzcnt, Width.W16, dst, Gpr.Rcx) }
    }
}

test "masm_x64 J21: in stub mode a form that writes a pinned general register is refused" (sys: &System) {
    a := sys.arena
    for i in 0..GprWriters {
        for r in 0..16 {
            dst := RegAt(r)
            var e := Enc.NewStub(a)
            e.features = cpu.FeatureSet.V3
            EmitGprWriter(mut e, i, dst)
            // rsp written explicitly is refused in stub mode too (L-399).
            if IsPinned(dst) || dst == Gpr.Rsp {
                Assert(Refused(&e, Fault.PinnedWrite))
            } else {
                Assert(e.Failure() == Fault.None && e.Offset() > 0)
            }
        }
    }
    // A pinned register as a source or base stays allowed, and vector forms write no general register.
    var e := Enc.NewStub(a)
    e.features = cpu.FeatureSet.V3
    e.MovdXR(Width.W64, Xmm.X0, Gpr.Rbx)
    e.VexLoad(VecMove.Movupd, VecLen.L256, Xmm.X1, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, DispWord))
    e.BitCountRR(BitCount.Popcnt, Width.W64, Gpr.Rax, Gpr.R15)
    Assert(e.Failure() == Fault.None)
}

test "masm_x64 L4-19: forms with no encoding are BadForm" (sys: &System) {
    a := sys.arena
    var e := Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Addsd, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexUnRR(VecUn.Ucomisd, VecLen.L256, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.SseMov(VecMove.Movsd, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexMov(VecMove.Movss, VecLen.L128, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VbroadcastRR(VecBcast.Vbroadcastsd, VecLen.L128, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.MovdXR(Width.W16, Xmm.X0, Gpr.Rax)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.BitCountRR(BitCount.Popcnt, Width.W8, Gpr.Rax, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.AndnRRR(Width.W16, Gpr.Rax, Gpr.Rcx, Gpr.Rdx)
    Assert(Refused(&e, Fault.BadForm))
    // An index of rsp, a memory operand without a base, and a lock before a vector form.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexLoad(VecMove.Movdqa, VecLen.L128, Xmm.X0, Mem.Indexed(Gpr.Rax, Gpr.Rsp, Scale.S1, DispZero))
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.SseLoad(VecMove.Movsd, Xmm.X0, Mem(base: none, index: none, scale: Scale.S1, disp: DispZero, target: none))
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Lock()
    e.SseRR(VecOp.Paddd, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
}

test "masm_x64 3.3: the legacy prefix precedes REX; two-byte VEX exactly for map 0F, W0, no REX.X or REX.B" (sys: &System) {
    a := sys.arena
    var e := Enc.NewFor(a, cpu.FeatureSet.V3)
    e.SseRR(VecOp.Addsd, Xmm.X8, Xmm.X1)
    Assert(Emitted(&e, b"\xF2\x44\x0F\x58\xC1"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.BitCountRR(BitCount.Popcnt, Width.W16, Gpr.Rax, Gpr.Rcx)
    Assert(Emitted(&e, b"\x66\xF3\x0F\xB8\xC1"))
    // Two-byte VEX: REX.R and a high vvvv are expressible in it.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Addpd, VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2)
    Assert(Emitted(&e, b"\xC5\xF1\x58\xC2"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Addpd, VecLen.L256, Xmm.X8, Xmm.X9, Xmm.X2)
    Assert(Emitted(&e, b"\xC5\x35\x58\xC2"))
    // Three-byte VEX: REX.B, VEX.W1, map 0F38.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Subpd, VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X8)
    Assert(Emitted(&e, b"\xC4\xC1\x71\x5C\xC0"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VmovdXR(Width.W64, Xmm.X0, Gpr.Rax)
    Assert(Emitted(&e, b"\xC4\xE1\xF9\x6E\xC0"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Pminsd, VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2)
    Assert(Emitted(&e, b"\xC4\xE2\x71\x39\xC2"))
    // The swaps that reach the two-byte form: a commutative source pair, a move's store opcode.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Addpd, VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X8)
    Assert(Emitted(&e, b"\xC5\xB9\x58\xC1"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexMov(VecMove.Movapd, VecLen.L128, Xmm.X0, Xmm.X8)
    Assert(Emitted(&e, b"\xC5\x79\x29\xC0"))
    // vpblendvb's fourth register in imm8[7:4]; a shift by immediate names its destination in vvvv.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpblendvb(VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2, Xmm.X3)
    Assert(Emitted(&e, b"\xC4\xE3\x71\x4C\xC2\x30"))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexShiftI(VecShiftImm.Psllw, VecLen.L256, Xmm.X3, Xmm.X9, 5)
    Assert(Emitted(&e, b"\xC4\xC1\x65\x71\xF1\x05"))
    // roundsd's imm8 carries the precision-exception suppression bit.
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Roundsd(RoundMode.Floor, Xmm.X0, Xmm.X1)
    Assert(Emitted(&e, b"\x66\x0F\x3A\x0B\xC1\x09"))
}
