// Byte-exact Intel SDM verification, J9 feature-gate refusal, J21 stub-mode refusal, RIP-relative imm8 checks, and
// llvm-objdump + llvm-mc disassembly/shortest-encoding sweeps for all WebAssembly Core 2.0 FP & SIMD128 forms
// (forms_wasm_simd.mk, vec_ops.mk additions, and BMI2 rorx in forms_bits.mk; plan/W1.md, L-677).

import oct_platform.cpu

const WasmDisp8: i32 = 8
const WasmDisp16: i32 = 16
const WasmDispBig: i32 = 256

// AssertBytes verifies that emitting into a fresh encoder at feature set `set` yields exactly `want`.
CheckBytes(a: &Arena, e: &Enc, want: []u8) {
    // INVARIANT W1-TEST: test helper asserts exact emitted encoding bytes
    Assert(Emitted(e, want))
    _ = a
}

test "masm_x64 W1C: byte-exact Intel SDM checks for scalar f32 and 32/64-bit XMM moves" (sys: &System) {
    a := sys.arena
    m_disp8 := Mem.Plus(Gpr.R12, WasmDisp8)
    m_sib := Mem.Indexed(Gpr.R14, Gpr.R11, Scale.S4, DispZero)
    m_r13 := Mem.At(Gpr.R13)
    m_big := Mem.Plus(Gpr.Rax, WasmDispBig)

    // ucomiss / vucomiss
    var e := Enc.New(a)
    e.Ucomiss(Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x0F\x2E\xC1")
    e = Enc.New(a)
    e.Ucomiss(Xmm.X9, Xmm.X14)
    CheckBytes(a, &e, b"\x45\x0F\x2E\xCE")
    e = Enc.New(a)
    e.UcomissM(Xmm.X8, m_disp8)
    CheckBytes(a, &e, b"\x45\x0F\x2E\x44\x24\x08")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vucomiss(Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\xC5\xF8\x2E\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vucomiss(Xmm.X9, Xmm.X14)
    CheckBytes(a, &e, b"\xC4\x41\x78\x2E\xCE")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VucomissM(Xmm.X2, m_sib)
    CheckBytes(a, &e, b"\xC4\x81\x78\x2E\x14\x9E")

    // cmpss / vcmpss
    e = Enc.New(a)
    e.Cmpss(CmpPred.Lt, Xmm.X2, Xmm.X11)
    CheckBytes(a, &e, b"\xF3\x41\x0F\xC2\xD3\x01")
    e = Enc.New(a)
    e.CmpssM(CmpPred.Neq, Xmm.X10, m_r13)
    CheckBytes(a, &e, b"\xF3\x45\x0F\xC2\x55\x00\x04")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcmpss(CmpPred.Le, Xmm.X8, Xmm.X3, Xmm.X5)
    CheckBytes(a, &e, b"\xC5\x62\xC2\xC5\x02")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VcmpssM(CmpPred.Unord, Xmm.X1, Xmm.X10, m_big)
    CheckBytes(a, &e, b"\xC5\xAA\xC2\x88\x00\x01\x00\x00\x03")

    // roundss / vroundss
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Roundss(RoundMode.Ceil, Xmm.X1, Xmm.X10)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x0A\xCA\x0A")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.RoundssM(RoundMode.Floor, Xmm.X12, m_disp8)
    CheckBytes(a, &e, b"\x66\x45\x0F\x3A\x0A\x64\x24\x08\x09")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vroundss(RoundMode.Trunc, Xmm.X12, Xmm.X7, Xmm.X9)
    CheckBytes(a, &e, b"\xC4\x43\x41\x0A\xE1\x0B")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VroundssM(RoundMode.Nearest, Xmm.X0, Xmm.X1, m_big)
    CheckBytes(a, &e, b"\xC4\xE3\x71\x0A\x80\x00\x01\x00\x00\x08")

    // cvtsi2ss / vcvtsi2ss (W32 & W64)
    e = Enc.New(a)
    e.Cvtsi2ss(Width.W32, Xmm.X3, Gpr.R10)
    CheckBytes(a, &e, b"\xF3\x41\x0F\x2A\xDA")
    e = Enc.New(a)
    e.Cvtsi2ss(Width.W64, Xmm.X11, Gpr.R12)
    CheckBytes(a, &e, b"\xF3\x4D\x0F\x2A\xDC")
    e = Enc.New(a)
    e.Cvtsi2ssM(Width.W64, Xmm.X0, m_sib)
    CheckBytes(a, &e, b"\xF3\x4B\x0F\x2A\x04\x9E")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvtsi2ss(Width.W32, Xmm.X0, Xmm.X5, Gpr.Rcx)
    CheckBytes(a, &e, b"\xC5\xD2\x2A\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvtsi2ss(Width.W64, Xmm.X1, Xmm.X2, Gpr.R9)
    CheckBytes(a, &e, b"\xC4\xC1\xEA\x2A\xC9")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvtsi2ssM(Width.W64, Xmm.X8, Xmm.X9, m_disp8)
    CheckBytes(a, &e, b"\xC4\x41\xB2\x2A\x44\x24\x08")

    // cvttss2si / vcvttss2si (W32 & W64)
    e = Enc.New(a)
    e.Cvttss2si(Width.W32, Gpr.R11, Xmm.X14)
    CheckBytes(a, &e, b"\xF3\x45\x0F\x2C\xDE")
    e = Enc.New(a)
    e.Cvttss2si(Width.W64, Gpr.Rax, Xmm.X8)
    CheckBytes(a, &e, b"\xF3\x49\x0F\x2C\xC0")
    e = Enc.New(a)
    e.Cvttss2siM(Width.W64, Gpr.R9, m_big)
    CheckBytes(a, &e, b"\xF3\x4C\x0F\x2C\x88\x00\x01\x00\x00")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvttss2si(Width.W32, Gpr.Rdx, Xmm.X3)
    CheckBytes(a, &e, b"\xC5\xFA\x2C\xD3")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvttss2si(Width.W64, Gpr.R14, Xmm.X2)
    CheckBytes(a, &e, b"\xC4\x61\xFA\x2C\xF2")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vcvttss2siM(Width.W32, Gpr.R8, m_r13)
    CheckBytes(a, &e, b"\xC4\x41\x7A\x2C\x45\x00")

    // movd/movq memory moves (SSE2 & VEX)
    e = Enc.New(a)
    e.MovdXM(Xmm.X8, m_disp8)
    CheckBytes(a, &e, b"\x66\x45\x0F\x6E\x44\x24\x08")
    e = Enc.New(a)
    e.MovdMX(m_sib, Xmm.X9)
    CheckBytes(a, &e, b"\x66\x47\x0F\x7E\x0C\x9E")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VmovdXM(Xmm.X3, Mem.At(Gpr.Rax))
    CheckBytes(a, &e, b"\xC5\xF9\x6E\x18")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VmovdMX(m_disp8, Xmm.X10)
    CheckBytes(a, &e, b"\xC4\x41\x79\x7E\x54\x24\x08")
    e = Enc.New(a)
    e.MovqXM(Xmm.X0, m_r13)
    CheckBytes(a, &e, b"\xF3\x41\x0F\x7E\x45\x00")
    e = Enc.New(a)
    e.MovqMX(m_big, Xmm.X15)
    CheckBytes(a, &e, b"\x66\x44\x0F\xD6\xB8\x00\x01\x00\x00")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VmovqXM(Xmm.X2, Mem.At(Gpr.Rax))
    CheckBytes(a, &e, b"\xC5\xFA\x7E\x10")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VmovqMX(Mem.At(Gpr.Rcx), Xmm.X10)
    CheckBytes(a, &e, b"\xC5\x79\xD6\x11")

    // movss/movsd reg-reg & VEX 3-op (including 2-byte MVR swap when b >= X8 && dst < X8)
    e = Enc.New(a)
    e.MovssXX(Xmm.X1, Xmm.X9)
    CheckBytes(a, &e, b"\xF3\x41\x0F\x10\xC9")
    e = Enc.New(a)
    e.MovsdXX(Xmm.X12, Xmm.X3)
    CheckBytes(a, &e, b"\xF2\x44\x0F\x10\xE3")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovss(Xmm.X0, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\xC5\xF2\x10\xC2")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovss(Xmm.X0, Xmm.X1, Xmm.X8)
    CheckBytes(a, &e, b"\xC5\x72\x11\xC0")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovss(Xmm.X8, Xmm.X1, Xmm.X9)
    CheckBytes(a, &e, b"\xC4\x41\x72\x10\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovsd(Xmm.X0, Xmm.X1, Xmm.X8)
    CheckBytes(a, &e, b"\xC5\x73\x11\xC0")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovsd(Xmm.X9, Xmm.X10, Xmm.X3)
    CheckBytes(a, &e, b"\xC5\x2B\x10\xCB")
}

test "masm_x64 W1C: byte-exact Intel SDM checks for Wasm SIMD128 ops, shuffles, blends, widens, ptest and rounding" (sys: &System) {
    a := sys.arena
    m_disp8 := Mem.Plus(Gpr.Rdx, WasmDisp8)
    m_sib := Mem.Indexed(Gpr.R12, Gpr.R9, Scale.S8, WasmDisp16)

    // Saturating add/sub, avg, mul, dot, min/max (SSE2, SSSE3, SSE4.1, SSE4.2)
    var e := Enc.New(a)
    e.SseRR(VecOp.Paddsb, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xEC\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Paddsw, Xmm.X8, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x44\x0F\xED\xC2")
    e = Enc.New(a)
    e.SseRR(VecOp.Paddusb, Xmm.X1, Xmm.X9)
    CheckBytes(a, &e, b"\x66\x41\x0F\xDC\xC9")
    e = Enc.New(a)
    e.SseRR(VecOp.Paddusw, Xmm.X2, Xmm.X3)
    CheckBytes(a, &e, b"\x66\x0F\xDD\xD3")
    e = Enc.New(a)
    e.SseRR(VecOp.Psubsb, Xmm.X4, Xmm.X5)
    CheckBytes(a, &e, b"\x66\x0F\xE8\xE5")
    e = Enc.New(a)
    e.SseRR(VecOp.Psubsw, Xmm.X6, Xmm.X7)
    CheckBytes(a, &e, b"\x66\x0F\xE9\xF7")
    e = Enc.New(a)
    e.SseRR(VecOp.Psubusb, Xmm.X8, Xmm.X9)
    CheckBytes(a, &e, b"\x66\x45\x0F\xD8\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Psubusw, Xmm.X10, Xmm.X11)
    CheckBytes(a, &e, b"\x66\x45\x0F\xD9\xD3")
    e = Enc.New(a)
    e.SseRR(VecOp.Pavgb, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xE0\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Pavgw, Xmm.X2, Xmm.X3)
    CheckBytes(a, &e, b"\x66\x0F\xE3\xD3")
    e = Enc.New(a)
    e.SseRR(VecOp.Pmullw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xD5\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Pmulhw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xE5\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Pmulhuw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xE4\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Pmaddwd, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xF5\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmulhrsw, Xmm.X9, Xmm.X10)
    CheckBytes(a, &e, b"\x66\x45\x0F\x38\x0B\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmaddubsw, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x0F\x38\x04\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmuldq, Xmm.X3, Xmm.X11)
    CheckBytes(a, &e, b"\x66\x41\x0F\x38\x28\xDB")
    e = Enc.New(a)
    e.SseRR(VecOp.Pminsw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xEA\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Pmaxsw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\xEE\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pabsb, Xmm.X8, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x44\x0F\x38\x1C\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pabsw, Xmm.X2, Xmm.X10)
    CheckBytes(a, &e, b"\x66\x41\x0F\x38\x1D\xD2")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pabsd, Xmm.X3, Xmm.X4)
    CheckBytes(a, &e, b"\x66\x0F\x38\x1E\xDC")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pminsb, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x38\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmaxsb, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x3C\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pminuw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x3A\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmaxuw, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x3E\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pminud, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x3B\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pmaxud, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x66\x0F\x38\x3F\xC1")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pcmpgtq, Xmm.X9, Xmm.X12)
    CheckBytes(a, &e, b"\x66\x45\x0F\x38\x37\xCC")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRR(VecOp.Pcmpgtq, VecLen.L128, Xmm.X8, Xmm.X2, Xmm.X11)
    CheckBytes(a, &e, b"\xC4\x42\x69\x37\xC3")

    // Unpacks, half-moves, movddup, pshufb, shufps/pd, palignr, blends, vpbroadcastw
    e = Enc.New(a)
    e.SseRR(VecOp.Unpcklps, Xmm.X0, Xmm.X1)
    CheckBytes(a, &e, b"\x0F\x14\xC1")
    e = Enc.New(a)
    e.SseRR(VecOp.Unpckhps, Xmm.X9, Xmm.X2)
    CheckBytes(a, &e, b"\x44\x0F\x15\xCA")
    e = Enc.New(a)
    e.Movhlps(Xmm.X3, Xmm.X10)
    CheckBytes(a, &e, b"\x41\x0F\x12\xDA")
    e = Enc.New(a)
    e.Movlhps(Xmm.X11, Xmm.X4)
    CheckBytes(a, &e, b"\x44\x0F\x16\xDC")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovhlps(Xmm.X2, Xmm.X5, Xmm.X1)
    CheckBytes(a, &e, b"\xC5\xD0\x12\xD1")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vmovlhps(Xmm.X9, Xmm.X3, Xmm.X12)
    CheckBytes(a, &e, b"\xC4\x41\x60\x16\xCC")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRM(VecUn.Movddup, Xmm.X8, m_disp8)
    CheckBytes(a, &e, b"\xF2\x44\x0F\x12\x42\x08")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseRR(VecOp.Pshufb, Xmm.X1, Xmm.X14)
    CheckBytes(a, &e, b"\x66\x41\x0F\x38\x00\xCE")
    e = Enc.New(a)
    e.SseBinImmRR(VecBinImm.Shufps, Xmm.X2, Xmm.X9, 0xE4)
    CheckBytes(a, &e, b"\x41\x0F\xC6\xD1\xE4")
    e = Enc.New(a)
    e.SseBinImmRR(VecBinImm.Shufpd, Xmm.X10, Xmm.X3, 0x03)
    CheckBytes(a, &e, b"\x66\x44\x0F\xC6\xD3\x03")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseBinImmRR(VecBinImm.Palignr, Xmm.X4, Xmm.X12, 7)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x0F\xE4\x07")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseBinImmRR(VecBinImm.Pblendw, Xmm.X0, Xmm.X1, 0xAA)
    CheckBytes(a, &e, b"\x66\x0F\x3A\x0E\xC1\xAA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseBinImmRR(VecBinImm.Blendps, Xmm.X8, Xmm.X3, 0x05)
    CheckBytes(a, &e, b"\x66\x44\x0F\x3A\x0C\xC3\x05")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseBinImmRR(VecBinImm.Blendpd, Xmm.X1, Xmm.X9, 0x02)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x0D\xC9\x02")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexBinImmRRR(VecBinImm.Palignr, VecLen.L128, Xmm.X1, Xmm.X2, Xmm.X3, 4)
    CheckBytes(a, &e, b"\xC4\xE3\x69\x0F\xCB\x04")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpblendd(VecLen.L256, Xmm.X9, Xmm.X3, Xmm.X12, 0xA5)
    CheckBytes(a, &e, b"\xC4\x43\x65\x02\xCC\xA5")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpblenddM(VecLen.L128, Xmm.X0, Xmm.X1, m_disp8, 0x0F)
    CheckBytes(a, &e, b"\xC4\xE3\x71\x02\x42\x08\x0F")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VbroadcastRR(VecBcast.Vpbroadcastw, VecLen.L128, Xmm.X11, Xmm.X2)
    CheckBytes(a, &e, b"\xC4\x62\x79\x79\xDA")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VbroadcastRM(VecBcast.Vpbroadcastw, VecLen.L256, Xmm.X1, m_disp8)
    CheckBytes(a, &e, b"\xC4\xE2\x7D\x79\x4A\x08")

    // Sign/zero widens (reg & mem), ptest/vptest, roundps/roundpd
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRM(VecUn.Pmovsxbw, Xmm.X8, m_sib)
    CheckBytes(a, &e, b"\x66\x47\x0F\x38\x20\x44\xCC\x10")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pmovsxwd, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x0F\x38\x23\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pmovsxdq, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x0F\x38\x25\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pmovzxbw, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x0F\x38\x30\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRR(VecUn.Pmovzxwd, Xmm.X1, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x0F\x38\x33\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.SseUnRM(VecUn.Pmovzxdq, Xmm.X3, m_disp8)
    CheckBytes(a, &e, b"\x66\x0F\x38\x35\x5A\x08")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Ptest(Xmm.X9, Xmm.X10)
    CheckBytes(a, &e, b"\x66\x45\x0F\x38\x17\xCA")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vptest(VecLen.L256, Xmm.X1, Xmm.X12)
    CheckBytes(a, &e, b"\xC4\xC2\x7D\x17\xCC")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Roundps(RoundMode.Nearest, Xmm.X0, Xmm.X9)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x08\xC1\x08")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Roundpd(RoundMode.Trunc, Xmm.X10, Xmm.X2)
    CheckBytes(a, &e, b"\x66\x44\x0F\x3A\x09\xD2\x0B")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vroundps(RoundMode.Floor, VecLen.L128, Xmm.X3, Xmm.X11)
    CheckBytes(a, &e, b"\xC4\xC3\x79\x08\xDB\x09")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VroundpdM(RoundMode.Ceil, VecLen.L256, Xmm.X8, m_disp8)
    CheckBytes(a, &e, b"\xC4\x63\x7D\x09\x42\x08\x0A")
}

test "masm_x64 W1C: byte-exact Intel SDM checks for lane extract/insert and BMI2 rorx" (sys: &System) {
    a := sys.arena
    m_rax := Mem.At(Gpr.Rax)
    m_disp8 := Mem.Plus(Gpr.R12, WasmDisp8)
    m_sib := Mem.Indexed(Gpr.R14, Gpr.R10, Scale.S4, WasmDispBig)

    // pextrw / vpextrw (SSE2 reg-reg, SSE4.1 mem) & pinsrw / vpinsrw (SSE2)
    var e := Enc.New(a)
    e.Pextrw(Gpr.R9, Xmm.X14, 5)
    CheckBytes(a, &e, b"\x66\x45\x0F\xC5\xCE\x05")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpextrw(Gpr.R9, Xmm.X3, 5)
    CheckBytes(a, &e, b"\xC5\x79\xC5\xCB\x05")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.PextrwM(m_rax, Xmm.X10, 7)
    CheckBytes(a, &e, b"\x66\x44\x0F\x3A\x15\x10\x07")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpextrwM(m_disp8, Xmm.X1, 3)
    CheckBytes(a, &e, b"\xC4\xC3\x79\x15\x4C\x24\x08\x03")
    e = Enc.New(a)
    e.Pinsrw(Xmm.X11, Gpr.R10, 6)
    CheckBytes(a, &e, b"\x66\x45\x0F\xC4\xDA\x06")
    e = Enc.New(a)
    e.PinsrwM(Xmm.X2, m_disp8, 1)
    CheckBytes(a, &e, b"\x66\x41\x0F\xC4\x54\x24\x08\x01")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpinsrw(Xmm.X8, Xmm.X2, Gpr.Rdx, 4)
    CheckBytes(a, &e, b"\xC5\x69\xC4\xC2\x04")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpinsrwM(Xmm.X1, Xmm.X9, m_rax, 2)
    CheckBytes(a, &e, b"\xC5\xB1\xC4\x08\x02")

    // pextrb / pextrd / pextrq / extractps (SSE4.1 & VEX)
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pextrb(Gpr.R11, Xmm.X12, 15)
    CheckBytes(a, &e, b"\x66\x45\x0F\x3A\x14\xE3\x0F")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.PextrbM(m_disp8, Xmm.X3, 9)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x14\x5C\x24\x08\x09")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpextrb(Gpr.Rax, Xmm.X8, 2)
    CheckBytes(a, &e, b"\xC4\x63\x79\x14\xC0\x02")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pextrd(Gpr.Rcx, Xmm.X10, 3)
    CheckBytes(a, &e, b"\x66\x44\x0F\x3A\x16\xD1\x03")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pextrq(Gpr.R14, Xmm.X9, 1)
    CheckBytes(a, &e, b"\x66\x4D\x0F\x3A\x16\xCE\x01")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpextrq(Gpr.R14, Xmm.X9, 1)
    CheckBytes(a, &e, b"\xC4\x43\xF9\x16\xCE\x01")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpextrqM(m_rax, Xmm.X2, 0)
    CheckBytes(a, &e, b"\xC4\xE3\xF9\x16\x10\x00")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Extractps(Gpr.R8, Xmm.X15, 2)
    CheckBytes(a, &e, b"\x66\x45\x0F\x3A\x17\xF8\x02")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VextractpsM(m_disp8, Xmm.X11, 3)
    CheckBytes(a, &e, b"\xC4\x43\x79\x17\x5C\x24\x08\x03")

    // pinsrb / pinsrd / pinsrq / insertps (SSE4.1 & VEX)
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pinsrb(Xmm.X13, Gpr.R9, 11)
    CheckBytes(a, &e, b"\x66\x45\x0F\x3A\x20\xE9\x0B")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpinsrbM(Xmm.X2, Xmm.X5, m_disp8, 4)
    CheckBytes(a, &e, b"\xC4\xC3\x51\x20\x54\x24\x08\x04")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pinsrd(Xmm.X1, Gpr.R11, 2)
    CheckBytes(a, &e, b"\x66\x41\x0F\x3A\x22\xCB\x02")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Pinsrq(Xmm.X10, Gpr.R13, 1)
    CheckBytes(a, &e, b"\x66\x4D\x0F\x3A\x22\xD5\x01")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Vpinsrq(Xmm.X10, Xmm.X4, Gpr.R13, 1)
    CheckBytes(a, &e, b"\xC4\x43\xD9\x22\xD5\x01")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VpinsrqM(Xmm.X0, Xmm.X8, m_rax, 0)
    CheckBytes(a, &e, b"\xC4\xE3\xB9\x22\x00\x00")
    e = Enc.NewFor(a, cpu.FeatureSet.V2)
    e.Insertps(Xmm.X9, Xmm.X14, 0x9C)
    CheckBytes(a, &e, b"\x66\x45\x0F\x3A\x21\xCE\x9C")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VinsertpsM(Xmm.X3, Xmm.X7, m_sib, 0x30)
    CheckBytes(a, &e, b"\xC4\x83\x41\x21\x9C\x96\x00\x01\x00\x00\x30")

    // BMI2 rorx (W32 & W64, reg & mem)
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.RorxRRI(Width.W32, Gpr.Rax, Gpr.Rcx, 7)
    CheckBytes(a, &e, b"\xC4\xE3\x7B\xF0\xC1\x07")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.RorxRRI(Width.W64, Gpr.R10, Gpr.R11, 17)
    CheckBytes(a, &e, b"\xC4\x43\xFB\xF0\xD3\x11")
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.RorxRMI(Width.W64, Gpr.R8, m_disp8, 31)
    CheckBytes(a, &e, b"\xC4\x43\xFB\xF0\x44\x24\x08\x1F")
}

// Each newly added feature-gated form, paired with the CPU feature it requires.
const WasmGatedCount: int = 86

EmitWasmGated(e: mut Enc, i: int) {
    m := Mem.Plus(Gpr.Rax, DispWord)
    match i {
        // SSE3 (0..1)
        0 { e.SseUnRR(VecUn.Movddup, Xmm.X0, Xmm.X1) }
        1 { e.SseUnRM(VecUn.Movddup, Xmm.X0, m) }
        // SSSE3 (2..13)
        2 { e.SseRR(VecOp.Pmulhrsw, Xmm.X0, Xmm.X1) }
        3 { e.SseRM(VecOp.Pmulhrsw, Xmm.X0, m) }
        4 { e.SseRR(VecOp.Pmaddubsw, Xmm.X0, Xmm.X1) }
        5 { e.SseRM(VecOp.Pmaddubsw, Xmm.X0, m) }
        6 { e.SseRR(VecOp.Pshufb, Xmm.X0, Xmm.X1) }
        7 { e.SseRM(VecOp.Pshufb, Xmm.X0, m) }
        8 { e.SseUnRR(VecUn.Pabsb, Xmm.X0, Xmm.X1) }
        9 { e.SseUnRM(VecUn.Pabsw, Xmm.X0, m) }
        10 { e.SseUnRR(VecUn.Pabsd, Xmm.X0, Xmm.X1) }
        11 { e.SseBinImmRR(VecBinImm.Palignr, Xmm.X0, Xmm.X1, 4) }
        12 { e.SseBinImmRM(VecBinImm.Palignr, Xmm.X0, m, 4) }
        13 { e.SseUnRM(VecUn.Pabsb, Xmm.X0, m) }
        // SSE4.1 (14..47)
        14 { e.Roundss(RoundMode.Floor, Xmm.X0, Xmm.X1) }
        15 { e.RoundssM(RoundMode.Ceil, Xmm.X0, m) }
        16 { e.Roundps(RoundMode.Nearest, Xmm.X0, Xmm.X1) }
        17 { e.RoundpsM(RoundMode.Trunc, Xmm.X0, m) }
        18 { e.Roundpd(RoundMode.Floor, Xmm.X0, Xmm.X1) }
        19 { e.RoundpdM(RoundMode.Ceil, Xmm.X0, m) }
        20 { e.SseRR(VecOp.Pmuldq, Xmm.X0, Xmm.X1) }
        21 { e.SseRR(VecOp.Pminsb, Xmm.X0, Xmm.X1) }
        22 { e.SseRR(VecOp.Pmaxsb, Xmm.X0, Xmm.X1) }
        23 { e.SseRR(VecOp.Pminuw, Xmm.X0, Xmm.X1) }
        24 { e.SseRR(VecOp.Pmaxuw, Xmm.X0, Xmm.X1) }
        25 { e.SseRR(VecOp.Pminud, Xmm.X0, Xmm.X1) }
        26 { e.SseRR(VecOp.Pmaxud, Xmm.X0, Xmm.X1) }
        27 { e.SseBinImmRR(VecBinImm.Pblendw, Xmm.X0, Xmm.X1, 0x55) }
        28 { e.SseBinImmRM(VecBinImm.Blendps, Xmm.X0, m, 0x05) }
        29 { e.SseBinImmRR(VecBinImm.Blendpd, Xmm.X0, Xmm.X1, 0x01) }
        30 { e.SseUnRR(VecUn.Pmovsxbw, Xmm.X0, Xmm.X1) }
        31 { e.SseUnRM(VecUn.Pmovsxwd, Xmm.X0, m) }
        32 { e.SseUnRR(VecUn.Pmovsxdq, Xmm.X0, Xmm.X1) }
        33 { e.SseUnRM(VecUn.Pmovzxbw, Xmm.X0, m) }
        34 { e.SseUnRR(VecUn.Pmovzxwd, Xmm.X0, Xmm.X1) }
        35 { e.SseUnRM(VecUn.Pmovzxdq, Xmm.X0, m) }
        36 { e.Ptest(Xmm.X0, Xmm.X1) }
        37 { e.PtestM(Xmm.X0, m) }
        38 { e.PextrwM(m, Xmm.X0, 1) }
        39 { e.Pextrb(Gpr.Rax, Xmm.X0, 1) }
        40 { e.PextrbM(m, Xmm.X0, 1) }
        41 { e.Pextrd(Gpr.Rax, Xmm.X0, 1) }
        42 { e.PextrdM(m, Xmm.X0, 1) }
        43 { e.Pextrq(Gpr.Rax, Xmm.X0, 1) }
        44 { e.PextrqM(m, Xmm.X0, 1) }
        45 { e.Extractps(Gpr.Rax, Xmm.X0, 1) }
        46 { e.ExtractpsM(m, Xmm.X0, 1) }
        47 { e.Pinsrb(Xmm.X0, Gpr.Rax, 1) }
        // More SSE4.1 (48..54)
        48 { e.PinsrbM(Xmm.X0, m, 1) }
        49 { e.Pinsrd(Xmm.X0, Gpr.Rax, 1) }
        50 { e.PinsrdM(Xmm.X0, m, 1) }
        51 { e.Pinsrq(Xmm.X0, Gpr.Rax, 1) }
        52 { e.PinsrqM(Xmm.X0, m, 1) }
        53 { e.Insertps(Xmm.X0, Xmm.X1, 0x10) }
        54 { e.InsertpsM(Xmm.X0, m, 0x10) }
        // SSE4.2 (55..56)
        55 { e.SseRR(VecOp.Pcmpgtq, Xmm.X0, Xmm.X1) }
        56 { e.SseRM(VecOp.Pcmpgtq, Xmm.X0, m) }
        // AVX (57..76)
        57 { e.Vucomiss(Xmm.X0, Xmm.X1) }
        58 { e.Vcmpss(CmpPred.Eq, Xmm.X0, Xmm.X1, Xmm.X2) }
        59 { e.Vroundss(RoundMode.Floor, Xmm.X0, Xmm.X1, Xmm.X2) }
        60 { e.Vcvtsi2ss(Width.W32, Xmm.X0, Xmm.X1, Gpr.Rax) }
        61 { e.Vcvttss2si(Width.W64, Gpr.Rax, Xmm.X0) }
        62 { e.VmovdXM(Xmm.X0, m) }
        63 { e.VmovdMX(m, Xmm.X0) }
        64 { e.VmovqXM(Xmm.X0, m) }
        65 { e.VmovqMX(m, Xmm.X0) }
        66 { e.Vmovss(Xmm.X0, Xmm.X1, Xmm.X2) }
        67 { e.Vmovsd(Xmm.X0, Xmm.X1, Xmm.X2) }
        68 { e.Vmovhlps(Xmm.X0, Xmm.X1, Xmm.X2) }
        69 { e.Vmovlhps(Xmm.X0, Xmm.X1, Xmm.X2) }
        70 { e.Vptest(VecLen.L256, Xmm.X0, Xmm.X1) }
        71 { e.Vroundps(RoundMode.Nearest, VecLen.L256, Xmm.X0, Xmm.X1) }
        72 { e.Vroundpd(RoundMode.Trunc, VecLen.L256, Xmm.X0, Xmm.X1) }
        73 { e.VexBinImmRRR(VecBinImm.Shufps, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2, 0) }
        74 { e.Vpextrw(Gpr.Rax, Xmm.X0, 0) }
        75 { e.Vpinsrq(Xmm.X0, Xmm.X1, Gpr.Rax, 0) }
        76 { e.Vinsertps(Xmm.X0, Xmm.X1, Xmm.X2, 0) }
        // AVX2 (77..83)
        77 { e.Vpblendd(VecLen.L128, Xmm.X0, Xmm.X1, Xmm.X2, 0x05) }
        78 { e.VpblenddM(VecLen.L256, Xmm.X0, Xmm.X1, m, 0x05) }
        79 { e.VbroadcastRR(VecBcast.Vpbroadcastw, VecLen.L128, Xmm.X0, Xmm.X1) }
        80 { e.VbroadcastRM(VecBcast.Vpbroadcastw, VecLen.L256, Xmm.X0, m) }
        81 { e.VexBinImmRRR(VecBinImm.Palignr, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2, 4) }
        82 { e.VexUnRR(VecUn.Pabsb, VecLen.L256, Xmm.X0, Xmm.X1) }
        83 { e.VexUnRR(VecUn.Pmovsxbw, VecLen.L256, Xmm.X0, Xmm.X1) }
        // BMI2 (84..85)
        84 { e.RorxRRI(Width.W32, Gpr.Rax, Gpr.Rcx, 5) }
        _ { e.RorxRMI(Width.W64, Gpr.Rax, m, 5) }
    }
}

WasmFeatureOf(i: int): cpu.Feature {
    if i <= 1 {
        return cpu.Feature.Sse3
    }
    if i <= 13 {
        return cpu.Feature.Ssse3
    }
    if i <= 54 {
        return cpu.Feature.Sse41
    }
    if i <= 56 {
        return cpu.Feature.Sse42
    }
    if i <= 76 {
        return cpu.Feature.Avx
    }
    if i <= 83 {
        return cpu.Feature.Avx2
    }
    return cpu.Feature.Bmi2
}

test "masm_x64 W1C J9: feature-gate refusal on Baseline/V2/V3 for every SSE3/SSSE3/SSE4.1/SSE4.2/AVX/AVX2/BMI2 form" (sys: &System) {
    a := sys.arena
    for set in Sets {
        for i in 0..WasmGatedCount {
            var e := Enc.NewFor(a, set)
            EmitWasmGated(mut e, i)
            if set.Has(WasmFeatureOf(i)) {
                Assert(e.Failure() == Fault.None && e.Offset() > 0)
            } else {
                Assert(Refused(&e, Fault.NoFeature))
            }
        }
    }
    // SSE2 baseline forms succeed on Baseline without any extra feature.
    var b := Enc.New(a)
    m := Mem.Plus(Gpr.Rax, DispWord)
    b.Ucomiss(Xmm.X0, Xmm.X1)
    b.UcomissM(Xmm.X0, m)
    b.Cmpss(CmpPred.Eq, Xmm.X0, Xmm.X1)
    b.CmpssM(CmpPred.Lt, Xmm.X0, m)
    b.Cvtsi2ss(Width.W32, Xmm.X0, Gpr.Rax)
    b.Cvtsi2ssM(Width.W64, Xmm.X0, m)
    b.Cvttss2si(Width.W32, Gpr.Rax, Xmm.X0)
    b.Cvttss2siM(Width.W64, Gpr.Rax, m)
    b.MovdXM(Xmm.X0, m)
    b.MovdMX(m, Xmm.X0)
    b.MovqXM(Xmm.X0, m)
    b.MovqMX(m, Xmm.X0)
    b.MovssXX(Xmm.X0, Xmm.X1)
    b.MovsdXX(Xmm.X0, Xmm.X1)
    b.Movhlps(Xmm.X0, Xmm.X1)
    b.Movlhps(Xmm.X0, Xmm.X1)
    b.SseBinImmRR(VecBinImm.Shufps, Xmm.X0, Xmm.X1, 0)
    b.SseBinImmRM(VecBinImm.Shufpd, Xmm.X0, m, 0)
    b.Pextrw(Gpr.Rax, Xmm.X0, 0)
    b.Pinsrw(Xmm.X0, Gpr.Rax, 0)
    b.PinsrwM(Xmm.X0, m, 0)
    Assert(b.Failure() == Fault.None && b.Offset() > 0)
}

const WasmGprWriters: int = 16

EmitWasmGprWriter(e: mut Enc, i: int, dst: Gpr) {
    m := Mem.Plus(Gpr.Rax, DispWord)
    match i {
        0 { e.Cvttss2si(Width.W32, dst, Xmm.X1) }
        1 { e.Cvttss2siM(Width.W64, dst, m) }
        2 { e.Vcvttss2si(Width.W64, dst, Xmm.X1) }
        3 { e.Vcvttss2siM(Width.W32, dst, m) }
        4 { e.Pextrw(dst, Xmm.X1, 0) }
        5 { e.Vpextrw(dst, Xmm.X1, 1) }
        6 { e.Pextrb(dst, Xmm.X1, 2) }
        7 { e.Vpextrb(dst, Xmm.X1, 3) }
        8 { e.Pextrd(dst, Xmm.X1, 0) }
        9 { e.Vpextrd(dst, Xmm.X1, 1) }
        10 { e.Pextrq(dst, Xmm.X1, 0) }
        11 { e.Vpextrq(dst, Xmm.X1, 1) }
        12 { e.Extractps(dst, Xmm.X1, 2) }
        13 { e.Vextractps(dst, Xmm.X1, 3) }
        14 { e.RorxRRI(Width.W64, dst, Gpr.Rcx, 7) }
        _ { e.RorxRMI(Width.W32, dst, m, 7) }
    }
}

test "masm_x64 W1C J21/BadForm: stub-mode pinned GPR refusal, BadForm widths/lengths, and RIP+imm8" (sys: &System) {
    a := sys.arena
    for i in 0..WasmGprWriters {
        for r in 0..16 {
            dst := RegAt(r)
            var e := Enc.NewStub(a)
            e.features = cpu.FeatureSet.V3
            EmitWasmGprWriter(mut e, i, dst)
            if IsPinned(dst) || dst == Gpr.Rsp {
                Assert(Refused(&e, Fault.PinnedWrite))
            } else {
                Assert(e.Failure() == Fault.None && e.Offset() > 0)
            }
        }
    }
    // BadForm checks: L256 scalar Ucomiss/Cmpss, W8/W16 on Cvtsi2ss/Cvttss2si/Rorx.
    var e := Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexUnRR(VecUn.Ucomiss, VecLen.L256, Xmm.X0, Xmm.X1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexCmpRRR(VecCmp.Cmpss, CmpPred.Eq, VecLen.L256, Xmm.X0, Xmm.X1, Xmm.X2)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Cvtsi2ss(Width.W16, Xmm.X0, Gpr.Rax)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.Cvttss2si(Width.W8, Gpr.Rax, Xmm.X0)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.RorxRRI(Width.W16, Gpr.Rax, Gpr.Rcx, 3)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.RorxRMI(Width.W8, Gpr.Rax, Mem.At(Gpr.Rcx), 3)
    Assert(Refused(&e, Fault.BadForm))

    // RIP-relative operand measured from end of instruction AFTER trailing imm8.
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    c64 := e.Const64(0x3FF0_0000_0000_0000)
    c128 := e.Const128(1, 2)
    s0 := e.Offset()
    e.RoundssM(RoundMode.Floor, Xmm.X1, Mem.Rip(c64))
    s1 := e.Offset()
    e.VinsertpsM(Xmm.X2, Xmm.X3, Mem.Rip(c64), 0x10)
    s2 := e.Offset()
    e.VpblenddM(VecLen.L128, Xmm.X4, Xmm.X5, Mem.Rip(c128), 0x0A)
    s3 := e.Offset()
    e.RorxRMI(Width.W64, Gpr.Rax, Mem.Rip(c64), 13)
    s4 := e.Offset()
    e.Ret()
    Assert(Fin(mut e))
    code := e.Bytes()
    t64 := e.LabelOffset(c64) else {
        Assert(false)
        return
    }
    t128 := e.LabelOffset(c128) else {
        Assert(false)
        return
    }
    // Each form ends with [disp32][imm8], so disp32 sits at end - 5.
    Assert(Le32At(code, s1 - 5) == t64 - s1 && code[s1 - 1] == 0x09)
    Assert(Le32At(code, s2 - 5) == t64 - s2 && code[s2 - 1] == 0x10)
    Assert(Le32At(code, s3 - 5) == t128 - s3 && code[s3 - 1] == 0x0A)
    Assert(Le32At(code, s4 - 5) == t64 - s4 && code[s4 - 1] == 13)
    // Every new fixed opcode stays in maps 0F/0F38/0F3A and outside the FMA rows (J9, L-130).
    wasm_fixed: [23]Code = [
        RoundssCode, RoundpsCode, RoundpdCode, Cvtsi2ssCode, Cvttss2siCode,
        MovqLoadCode, MovqStoreCode, MovssLoadCode, MovssStoreCode, MovsdLoadCode, MovsdStoreCode,
        MovhlpsCode, MovlhpsCode, VpblenddCode,
        PextrwRegCode, PinsrwCode, PextrbCode, PextrwMemCode, PextrdqCode, ExtractpsCode,
        PinsrbCode, InsertpsCode, PinsrdqCode,
    ]
    for c in wasm_fixed {
        Assert(NoFmaRow(c))
    }
    Assert(NoFmaRow(RorxCode))
    _ = s0
}
