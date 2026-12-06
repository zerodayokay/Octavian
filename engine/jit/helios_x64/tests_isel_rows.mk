// Why: guards against encoding bugs or operand-order mismatches across every single
// straight-line MopX64 opcode in both v3 (VEX) and baseline (legacy SSE) modes.
// What: 1 exhaustive table-driven disassembly test covering all straight-line MopX64 rows.
// How: encodes each row's sample operands separated by int3 and compares the resulting
// llvm-objdump Intel-syntax instructions line-for-line against expected mnemonics.

import helios_ir
import oct_platform.cpu
import masm_x64

// The listing of every encodable row under `set`, each row's bytes followed by an `int3`, and the rows' names in
// order. Rows outside `set` are left out.
view struct IselTRowCode {
    code: List[u8]
    names: List[str]
}

// Encodes every straight-line row's sample under `set` (see the file comment).
IselTRowsUnder(a: &Arena, set: cpu.FeatureSet): IselTRowCode from a {
    var rc := IselTRowCode(code: List[u8].New(a), names: List[str].New(a))
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode) else { return rc }
    _ = f.StartBlock(helios_ir.NoBlock) else { return rc }
    for t in 0..MopCount {
        info := MopTable[t]
        if info.terminator || info.call || info.macro || IselTNoForm(info.op) || info.op == MopX64.Nop || info.op == MopX64.Int3 {
            continue
        }
        i := f.AddInst(u16(info.op), IselTRowImm(&info), 0, helios_ir.RegSet.None()) else { return rc }
        locs := IselTSample(a, &info) else { return rc }
        for k, l in locs.Items() {
            IselTOp(mut f, v, k == 0 && info.shape != MopShape.U && info.shape != MopShape.UU && info.shape != MopShape.UA && info.shape != MopShape.UX, l) else { return rc }
        }
        var e := masm_x64.Enc.NewFor(a, set)
        IselEncode(mut e, &f, i) else { continue }
        if e.Failure() != masm_x64.Fault.None || e.Offset() == 0 {
            continue
        }
        e.Int3()
        for b in e.Bytes() {
            rc.code.Push(b) else { return rc }
        }
        rc.names.Push(info.name) else { return rc }
    }
    return rc
}

// A sample immediate per row kind, so the immediate's field shows in the listing: a displacement of 0x20 with scale 4
// for an address, the condition `l` for a cmov or setcc, 5 for an immediate (a rounding mode of 9, floor).
IselTRowImm(info: &MopInfo): u64 {
    return match info.imm {
        .Disp { MopDisp(0x20, 2) }
        .Cond { u64(u8(masm_x64.Cond.L)) }
        .Value { if info.op == MopX64.Roundsd { 9 } else { 5 } }
        _ { 0 }
    }
}

// The lines of `entry` (`Name: line; line`) when its name is `name`, or none.
IselTRowEntry(entry: str, name: str): ?str from entry {
    if entry.Len() < name.Len() + 2 || entry[..name.Len()] != name || entry[name.Len()..name.Len() + 2] != ": " {
        return none
    }
    return some(entry[name.Len() + 2..])
}

// The lines `table` gives row `name`, else `fallback`'s, else `<missing>`.
IselTRowWant(table: []str, fallback: []str, name: str): str from table, fallback {
    for entry in table {
        if w := IselTRowEntry(entry, name) {
            return w
        }
    }
    for entry in fallback {
        if w := IselTRowEntry(entry, name) {
            return w
        }
    }
    return "<missing>"
}

// Compares the listing of `rc` with `table` (then `fallback`) row by row; prints every row that differs, in the
// table's form.
IselTRowsMatch(sys: &System, rc: &IselTRowCode, table: []str, fallback: []str, mode: str): bool {
    a := sys.arena
    listing := IselTDisasm(sys, rc.code.Items())
    if !listing.found {
        return !masm_x64.ObjdumpRequired(sys)
    }
    var ok := true
    var at := 0
    lines := listing.lines.Items()
    for name in rc.names.Items() {
        var got := List[u8].New(a)
        var n := 0
        for at < lines.Len() && lines[at] != "int3" {
            if n > 0 {
                for b in "; ".AsBytes() {
                    got.Push(b) else { return false }
                }
            }
            for b in lines[at].AsBytes() {
                got.Push(b) else { return false }
            }
            n += 1
            at += 1
        }
        at += 1
        got_text := str.From(got.Items()) else { "" }
        want_text := IselTRowWant(table, fallback, name)
        if got_text != want_text {
            ok = false
            sys.PrintErr("isel rows {m}: \"{r}: {g}\" (want \"{w}\")\n", (m: mode, r: name, g: got_text, w: want_text)) else {}
        }
    }
    if at != lines.Len() {
        ok = false
    }
    sys.Print("isel rows {m}: {n} rows compared\n", (m: mode, n: rc.names.Len())) else {}
    return ok
}

test "isel_enc R6: every straight-line row disassembles to its form under v3 and the baseline (llvm-objdump)" (sys: &System) {
    a := sys.arena
    v3 := IselTRowsUnder(a, cpu.FeatureSet.V3)
    base := IselTRowsUnder(a, cpu.FeatureSet.Baseline)
    Assert(v3.names.Len() > 200)
    Assert(base.names.Len() > 120)
    ok3 := IselTRowsMatch(sys, &v3, IselTRowsV3[..], IselTRowsV3[..], "v3")
    okb := IselTRowsMatch(sys, &base, IselTRowsBase[..], IselTRowsV3[..], "baseline")
    Assert(ok3 && okb)
}

// The rows under v3.
const IselTRowsV3: []str = [
    "Mov32: mov\tesi, edi",
    "Mov64: mov\trsi, rdi",
    "Mov32I: mov\tesi, 0x5",
    "Mov64I: mov\tesi, 0x5",
    "Movzx8: movzx\tesi, dil",
    "Movzx16: movzx\tesi, di",
    "Movsx8: movsx\tesi, dil",
    "Movsx16: movsx\tesi, di",
    "Movsxd: movsxd\trsi, edi",
    "Load8Zx: movzx\tesi, byte ptr [r9 + 0x20]",
    "Load8Sx: movsx\tesi, byte ptr [r9 + 0x20]",
    "Load16Zx: movzx\tesi, word ptr [r9 + 0x20]",
    "Load16Sx: movsx\tesi, word ptr [r9 + 0x20]",
    "Load32: mov\tesi, dword ptr [r9 + 0x20]",
    "Load32Sx: movsxd\trsi, dword ptr [r9 + 0x20]",
    "Load64: mov\trsi, qword ptr [r9 + 0x20]",
    "Store8: mov\tbyte ptr [r9 + 0x20], dil",
    "Store16: mov\tword ptr [r9 + 0x20], di",
    "Store32: mov\tdword ptr [r9 + 0x20], edi",
    "Store64: mov\tqword ptr [r9 + 0x20], rdi",
    "Lea32: lea\tesi, [r9 + 0x20]",
    "Lea64: lea\trsi, [r9 + 0x20]",
    "LoadCage32: mov\tesi, dword ptr [r14 + 8*r10 + 0x5]",
    "LoadCage64: mov\trsi, qword ptr [r14 + 8*r10 + 0x5]",
    "StoreCage32: mov\tdword ptr [r14 + 8*r10 + 0x5], edi",
    "StoreCage64: mov\tqword ptr [r14 + 8*r10 + 0x5], rdi",
    "DecodeCage: lea\trsi, [r14 + 8*rdi]",
    "LoadCx64: mov\trsi, qword ptr [r15 + 0x5]",
    "LoadCx32: mov\tesi, dword ptr [r15 + 0x5]",
    "StoreCx64: mov\tqword ptr [r15 + 0x5], rdi",
    "Add32: mov\tesi, edi; add\tesi, r8d",
    "Add64: mov\trsi, rdi; add\trsi, r8",
    "Sub32: mov\tesi, edi; sub\tesi, r8d",
    "Sub64: mov\trsi, rdi; sub\trsi, r8",
    "And32: mov\tesi, edi; and\tesi, r8d",
    "And64: mov\trsi, rdi; and\trsi, r8",
    "Or32: mov\tesi, edi; or\tesi, r8d",
    "Or64: mov\trsi, rdi; or\trsi, r8",
    "Xor32: mov\tesi, edi; xor\tesi, r8d",
    "Xor64: mov\trsi, rdi; xor\trsi, r8",
    "Imul32: mov\tesi, edi; imul\tesi, r8d",
    "Imul64: mov\trsi, rdi; imul\trsi, r8",
    "Add32I: mov\tesi, edi; add\tesi, 0x5",
    "Add64I: mov\trsi, rdi; add\trsi, 0x5",
    "Sub32I: mov\tesi, edi; sub\tesi, 0x5",
    "Sub64I: mov\trsi, rdi; sub\trsi, 0x5",
    "And32I: mov\tesi, edi; and\tesi, 0x5",
    "And64I: mov\trsi, rdi; and\trsi, 0x5",
    "Or32I: mov\tesi, edi; or\tesi, 0x5",
    "Or64I: mov\trsi, rdi; or\trsi, 0x5",
    "Xor32I: mov\tesi, edi; xor\tesi, 0x5",
    "Xor64I: mov\trsi, rdi; xor\trsi, 0x5",
    "Imul32I: imul\tesi, edi, 0x5",
    "Imul64I: imul\trsi, rdi, 0x5",
    "Mul64Wide: mul\trdi",
    "Imul64Wide: imul\trdi",
    "Cdq: cdq",
    "Cqo: cqo",
    "Idiv32: idiv\tedi",
    "Div32: div\tedi",
    "Idiv64: idiv\trdi",
    "Div64: div\trdi",
    "Neg32: mov\tesi, edi; neg\tesi",
    "Neg64: mov\trsi, rdi; neg\trsi",
    "Not32: mov\tesi, edi; not\tesi",
    "Not64: mov\trsi, rdi; not\trsi",
    "Shl32: mov\tesi, edi; shl\tesi, cl",
    "Shl32I: mov\tesi, edi; shl\tesi, 0x5",
    "Shl64: mov\trsi, rdi; shl\trsi, cl",
    "Shl64I: mov\trsi, rdi; shl\trsi, 0x5",
    "Shr32: mov\tesi, edi; shr\tesi, cl",
    "Shr32I: mov\tesi, edi; shr\tesi, 0x5",
    "Shr64: mov\trsi, rdi; shr\trsi, cl",
    "Shr64I: mov\trsi, rdi; shr\trsi, 0x5",
    "Sar32: mov\tesi, edi; sar\tesi, cl",
    "Sar32I: mov\tesi, edi; sar\tesi, 0x5",
    "Sar64: mov\trsi, rdi; sar\trsi, cl",
    "Sar64I: mov\trsi, rdi; sar\trsi, 0x5",
    "Rol32: mov\tesi, edi; rol\tesi, cl",
    "Rol32I: mov\tesi, edi; rol\tesi, 0x5",
    "Rol64: mov\trsi, rdi; rol\trsi, cl",
    "Rol64I: mov\trsi, rdi; rol\trsi, 0x5",
    "Ror32: mov\tesi, edi; ror\tesi, cl",
    "Ror32I: mov\tesi, edi; ror\tesi, 0x5",
    "Ror64: mov\trsi, rdi; ror\trsi, cl",
    "Ror64I: mov\trsi, rdi; ror\trsi, 0x5",
    "Shlx32: shlx\tesi, edi, r8d",
    "Shlx64: shlx\trsi, rdi, r8",
    "Shrx32: shrx\tesi, edi, r8d",
    "Shrx64: shrx\trsi, rdi, r8",
    "Sarx32: sarx\tesi, edi, r8d",
    "Sarx64: sarx\trsi, rdi, r8",
    "Andn32: andn\tesi, edi, r8d",
    "Tzcnt32: tzcnt\tesi, edi",
    "Lzcnt32: lzcnt\tesi, edi",
    "Popcnt32: popcnt\tesi, edi",
    "Bsf32: bsf\tesi, edi",
    "Bsr32: bsr\tesi, edi",
    "Bswap32: mov\tesi, edi; bswap\tesi",
    "Bt32: bt\tedi, r8d",
    "Andn64: andn\trsi, rdi, r8",
    "Tzcnt64: tzcnt\trsi, rdi",
    "Lzcnt64: lzcnt\trsi, rdi",
    "Popcnt64: popcnt\trsi, rdi",
    "Bsf64: bsf\trsi, rdi",
    "Bsr64: bsr\trsi, rdi",
    "Bswap64: mov\trsi, rdi; bswap\trsi",
    "Bt64: bt\trdi, r8",
    "Cmp32: cmp\tedi, r8d",
    "Cmp32I: cmp\tedi, 0x5",
    "Test32: test\tedi, r8d",
    "Test32I: test\tedi, 0x5",
    "Cmov32: mov\tesi, edi; cmovl\tesi, r8d",
    "Cmp64: cmp\trdi, r8",
    "Cmp64I: cmp\trdi, 0x5",
    "Test64: test\trdi, r8",
    "Test64I: test\trdi, 0x5",
    "Cmov64: mov\trsi, rdi; cmovl\trsi, r8",
    "Cmp32M: cmp\tedi, dword ptr [r9 + 0x20]",
    "Cmp64M: cmp\trdi, qword ptr [r9 + 0x20]",
    "Setcc: setl\tsil; movzx\tesi, sil",
    "Xchg32: mov\tesi, edi; xchg\tdword ptr [r9 + 0x20], esi",
    "LockXadd32: mov\tesi, edi; lock; xadd\tdword ptr [r9 + 0x20], esi",
    "LockCmpxchg32: lock; cmpxchg\tdword ptr [r9 + 0x20], edi",
    "Xchg64: mov\trsi, rdi; xchg\tqword ptr [r9 + 0x20], rsi",
    "LockXadd64: mov\trsi, rdi; lock; xadd\tqword ptr [r9 + 0x20], rsi",
    "LockCmpxchg64: lock; cmpxchg\tqword ptr [r9 + 0x20], rdi",
    "Mfence: mfence",
    "Lfence: lfence",
    "Pause: pause",
    "Movsd: vmovaps\txmm1, xmm2",
    "MovsdLoad: vmovsd\txmm1, qword ptr [r9 + 0x20]",
    "MovsdStore: vmovsd\tqword ptr [r9 + 0x20], xmm2",
    "MovssLoad: vmovss\txmm1, dword ptr [r9 + 0x20]",
    "MovssStore: vmovss\tdword ptr [r9 + 0x20], xmm2",
    "MovqToXmm: vmovq\txmm1, rdi",
    "MovqFromXmm: vmovq\trsi, xmm2",
    "MovdToXmm: vmovd\txmm1, edi",
    "MovdFromXmm: vmovd\tesi, xmm2",
    "Addsd: vaddsd\txmm1, xmm2, xmm3",
    "Subsd: vsubsd\txmm1, xmm2, xmm3",
    "Mulsd: vmulsd\txmm1, xmm2, xmm3",
    "Divsd: vdivsd\txmm1, xmm2, xmm3",
    "Minsd: vminsd\txmm1, xmm2, xmm3",
    "Maxsd: vmaxsd\txmm1, xmm2, xmm3",
    "Sqrtsd: vsqrtsd\txmm1, xmm2, xmm2",
    "Ucomisd: vucomisd\txmm2, xmm3",
    "Cvtsi2sd32: vxorps\txmm1, xmm1, xmm1; vcvtsi2sd\txmm1, xmm1, edi",
    "Cvtsi2sd64: vxorps\txmm1, xmm1, xmm1; vcvtsi2sd\txmm1, xmm1, rdi",
    "Cvttsd2si32: vcvttsd2si\tesi, xmm2",
    "Cvttsd2si64: vcvttsd2si\trsi, xmm2",
    "Cvtsd2ss: vcvtsd2ss\txmm1, xmm2, xmm2",
    "Cvtss2sd: vcvtss2sd\txmm1, xmm2, xmm2",
    "Andpd: vandpd\txmm1, xmm2, xmm3",
    "Andnpd: vandnpd\txmm1, xmm2, xmm3",
    "Orpd: vorpd\txmm1, xmm2, xmm3",
    "Xorpd: vxorpd\txmm1, xmm2, xmm3",
    "Roundsd: vroundsd\txmm1, xmm2, xmm2, 0x9",
    "MovdquLoad: vmovdqu\txmm1, xmmword ptr [r9 + 0x20]",
    "MovdquStore: vmovdqu\txmmword ptr [r9 + 0x20], xmm2",
    "Movdqa: vmovdqa\txmm1, xmm2",
    "Paddd: vpaddd\txmm1, xmm2, xmm3",
    "Psubd: vpsubd\txmm1, xmm2, xmm3",
    "Pmulld: vpmulld\txmm1, xmm2, xmm3",
    "Pand: vpand\txmm1, xmm2, xmm3",
    "Pandn: vpandn\txmm1, xmm2, xmm3",
    "Por: vpor\txmm1, xmm2, xmm3",
    "Pxor: vpxor\txmm1, xmm2, xmm3",
    "Pslld: vpslld\txmm1, xmm2, xmm3",
    "Psrad: vpsrad\txmm1, xmm2, xmm3",
    "Psrld: vpsrld\txmm1, xmm2, xmm3",
    "Pcmpeqd: vpcmpeqd\txmm1, xmm2, xmm3",
    "Pcmpgtd: vpcmpgtd\txmm1, xmm2, xmm3",
    "Pminsd: vpminsd\txmm1, xmm2, xmm3",
    "Pmaxsd: vpmaxsd\txmm1, xmm2, xmm3",
    "Packusdw: vpackusdw\txmm1, xmm2, xmm3",
    "Packuswb: vpackuswb\txmm1, xmm2, xmm3",
    "Packssdw: vpackssdw\txmm1, xmm2, xmm3",
    "Addpd: vaddpd\txmm1, xmm2, xmm3",
    "Subpd: vsubpd\txmm1, xmm2, xmm3",
    "Mulpd: vmulpd\txmm1, xmm2, xmm3",
    "Divpd: vdivpd\txmm1, xmm2, xmm3",
    "Addps: vaddps\txmm1, xmm2, xmm3",
    "Subps: vsubps\txmm1, xmm2, xmm3",
    "Mulps: vmulps\txmm1, xmm2, xmm3",
    "Divps: vdivps\txmm1, xmm2, xmm3",
    "PslldI: vpslld\txmm1, xmm2, 0x5",
    "PsradI: vpsrad\txmm1, xmm2, 0x5",
    "PsrldI: vpsrld\txmm1, xmm2, 0x5",
    "Sqrtpd: vsqrtpd\txmm1, xmm2",
    "Sqrtps: vsqrtps\txmm1, xmm2",
    "Cvtdq2pd: vcvtdq2pd\txmm1, xmm2",
    "Cvttpd2dq: vcvttpd2dq\txmm1, xmm2",
    "Cvtps2pd: vcvtps2pd\txmm1, xmm2",
    "Cvtpd2ps: vcvtpd2ps\txmm1, xmm2",
    "Cvtdq2ps: vcvtdq2ps\txmm1, xmm2",
    "Cvttps2dq: vcvttps2dq\txmm1, xmm2",
    "Pshufd: vpshufd\txmm1, xmm2, 0x5         # xmm1 = xmm2[1,1,0,0]",
    "Pblendvb: vpblendvb\txmm1, xmm2, xmm3, xmm0",
    "VMovdquLoad: vmovdqu\tymm1, ymmword ptr [r9 + 0x20]",
    "VMovdquStore: vmovdqu\tymmword ptr [r9 + 0x20], ymm2",
    "VMovdqa: vmovdqa\tymm1, ymm2",
    "VPaddd: vpaddd\tymm1, ymm2, ymm3",
    "VPsubd: vpsubd\tymm1, ymm2, ymm3",
    "VPmulld: vpmulld\tymm1, ymm2, ymm3",
    "VPand: vpand\tymm1, ymm2, ymm3",
    "VPandn: vpandn\tymm1, ymm2, ymm3",
    "VPor: vpor\tymm1, ymm2, ymm3",
    "VPxor: vpxor\tymm1, ymm2, ymm3",
    "VPslld: vpslld\tymm1, ymm2, xmm3",
    "VPsrad: vpsrad\tymm1, ymm2, xmm3",
    "VPsrld: vpsrld\tymm1, ymm2, xmm3",
    "VPcmpeqd: vpcmpeqd\tymm1, ymm2, ymm3",
    "VPcmpgtd: vpcmpgtd\tymm1, ymm2, ymm3",
    "VPminsd: vpminsd\tymm1, ymm2, ymm3",
    "VPmaxsd: vpmaxsd\tymm1, ymm2, ymm3",
    "VPackusdw: vpackusdw\tymm1, ymm2, ymm3",
    "VPackuswb: vpackuswb\tymm1, ymm2, ymm3",
    "VAddpd: vaddpd\tymm1, ymm2, ymm3",
    "VSubpd: vsubpd\tymm1, ymm2, ymm3",
    "VMulpd: vmulpd\tymm1, ymm2, ymm3",
    "VDivpd: vdivpd\tymm1, ymm2, ymm3",
    "VAddps: vaddps\tymm1, ymm2, ymm3",
    "VSubps: vsubps\tymm1, ymm2, ymm3",
    "VMulps: vmulps\tymm1, ymm2, ymm3",
    "VDivps: vdivps\tymm1, ymm2, ymm3",
    "VSqrtpd: vsqrtpd\tymm1, ymm2",
    "VSqrtps: vsqrtps\tymm1, ymm2",
    "VCvtdq2pd: vcvtdq2pd\tymm1, xmm2",
    "VCvttpd2dq: vcvttpd2dq\txmm1, ymm2",
    "VCvtps2pd: vcvtps2pd\tymm1, xmm2",
    "VCvtpd2ps: vcvtpd2ps\txmm1, ymm2",
    "VPbroadcastd: vpbroadcastd\tymm1, xmm2",
    "VBroadcastsd: vbroadcastsd\tymm1, xmm2",
    "VExtracti128: vextracti128\txmm1, ymm2, 0x1",
    "VPblendvb: vpblendvb\tymm1, ymm2, ymm3, ymm0",
    "Vzeroupper: vzeroupper",
]

// The rows under the baseline that differ from v3 (the XMM rows' legacy forms); an integer row is the same in both.
const IselTRowsBase: []str = [
    "Movsd: movaps\txmm1, xmm2",
    "MovsdLoad: movsd\txmm1, qword ptr [r9 + 0x20]",
    "MovsdStore: movsd\tqword ptr [r9 + 0x20], xmm2",
    "MovssLoad: movss\txmm1, dword ptr [r9 + 0x20]",
    "MovssStore: movss\tdword ptr [r9 + 0x20], xmm2",
    "MovqToXmm: movq\txmm1, rdi",
    "MovqFromXmm: movq\trsi, xmm2",
    "MovdToXmm: movd\txmm1, edi",
    "MovdFromXmm: movd\tesi, xmm2",
    "Addsd: movaps\txmm1, xmm2; addsd\txmm1, xmm3",
    "Subsd: movaps\txmm1, xmm2; subsd\txmm1, xmm3",
    "Mulsd: movaps\txmm1, xmm2; mulsd\txmm1, xmm3",
    "Divsd: movaps\txmm1, xmm2; divsd\txmm1, xmm3",
    "Minsd: movaps\txmm1, xmm2; minsd\txmm1, xmm3",
    "Maxsd: movaps\txmm1, xmm2; maxsd\txmm1, xmm3",
    "Sqrtsd: sqrtsd\txmm1, xmm2",
    "Ucomisd: ucomisd\txmm2, xmm3",
    "Cvtsi2sd32: xorps\txmm1, xmm1; cvtsi2sd\txmm1, edi",
    "Cvtsi2sd64: xorps\txmm1, xmm1; cvtsi2sd\txmm1, rdi",
    "Cvttsd2si32: cvttsd2si\tesi, xmm2",
    "Cvttsd2si64: cvttsd2si\trsi, xmm2",
    "Cvtsd2ss: cvtsd2ss\txmm1, xmm2",
    "Cvtss2sd: cvtss2sd\txmm1, xmm2",
    "Andpd: movaps\txmm1, xmm2; andpd\txmm1, xmm3",
    "Andnpd: movaps\txmm1, xmm2; andnpd\txmm1, xmm3",
    "Orpd: movaps\txmm1, xmm2; orpd\txmm1, xmm3",
    "Xorpd: movaps\txmm1, xmm2; xorpd\txmm1, xmm3",
    "MovdquLoad: movdqu\txmm1, xmmword ptr [r9 + 0x20]",
    "MovdquStore: movdqu\txmmword ptr [r9 + 0x20], xmm2",
    "Movdqa: movdqa\txmm1, xmm2",
    "Paddd: movaps\txmm1, xmm2; paddd\txmm1, xmm3",
    "Psubd: movaps\txmm1, xmm2; psubd\txmm1, xmm3",
    "Pand: movaps\txmm1, xmm2; pand\txmm1, xmm3",
    "Pandn: movaps\txmm1, xmm2; pandn\txmm1, xmm3",
    "Por: movaps\txmm1, xmm2; por\txmm1, xmm3",
    "Pxor: movaps\txmm1, xmm2; pxor\txmm1, xmm3",
    "Pslld: movaps\txmm1, xmm2; pslld\txmm1, xmm3",
    "Psrad: movaps\txmm1, xmm2; psrad\txmm1, xmm3",
    "Psrld: movaps\txmm1, xmm2; psrld\txmm1, xmm3",
    "Pcmpeqd: movaps\txmm1, xmm2; pcmpeqd\txmm1, xmm3",
    "Pcmpgtd: movaps\txmm1, xmm2; pcmpgtd\txmm1, xmm3",
    "Packuswb: movaps\txmm1, xmm2; packuswb\txmm1, xmm3",
    "Packssdw: movaps\txmm1, xmm2; packssdw\txmm1, xmm3",
    "Addpd: movaps\txmm1, xmm2; addpd\txmm1, xmm3",
    "Subpd: movaps\txmm1, xmm2; subpd\txmm1, xmm3",
    "Mulpd: movaps\txmm1, xmm2; mulpd\txmm1, xmm3",
    "Divpd: movaps\txmm1, xmm2; divpd\txmm1, xmm3",
    "Addps: movaps\txmm1, xmm2; addps\txmm1, xmm3",
    "Subps: movaps\txmm1, xmm2; subps\txmm1, xmm3",
    "Mulps: movaps\txmm1, xmm2; mulps\txmm1, xmm3",
    "Divps: movaps\txmm1, xmm2; divps\txmm1, xmm3",
    "PslldI: movaps\txmm1, xmm2; pslld\txmm1, 0x5",
    "PsradI: movaps\txmm1, xmm2; psrad\txmm1, 0x5",
    "PsrldI: movaps\txmm1, xmm2; psrld\txmm1, 0x5",
    "Sqrtpd: sqrtpd\txmm1, xmm2",
    "Sqrtps: sqrtps\txmm1, xmm2",
    "Cvtdq2pd: cvtdq2pd\txmm1, xmm2",
    "Cvttpd2dq: cvttpd2dq\txmm1, xmm2",
    "Cvtps2pd: cvtps2pd\txmm1, xmm2",
    "Cvtpd2ps: cvtpd2ps\txmm1, xmm2",
    "Cvtdq2ps: cvtdq2ps\txmm1, xmm2",
    "Cvttps2dq: cvttps2dq\txmm1, xmm2",
    "Pshufd: pshufd\txmm1, xmm2, 0x5         # xmm1 = xmm2[1,1,0,0]",
]
