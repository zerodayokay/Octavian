// Disassembly and llvm-mc shortest-encoding verification sweep over all WebAssembly Core 2.0 FP, SIMD128,
// VecBinImm, and BMI2 rorx forms (forms_wasm_simd.mk, forms_bits.mk; plan/W1.md, L-677).

import oct_platform.cpu

// Harness.WasmScalar sweeps scalar f32 forms and 32/64-bit XMM moves.
Harness.WasmScalar(mut self, ms: []Mem): OutOfMemory!void {
    for i in 0..64 + ms.Len() {
        d := XAt(i / 4)
        s := XAt(i * 5 + 1)
        a := XAt(i * 3 + 7)
        mode := RoundModes[i % 4]
        imm := u8(mode) | RoundInexact
        // roundss / vroundss
        try self.Mark()
        try self.want.Mn("roundss")
        try self.want.X(VecLen.L128, d)
        if i < 64 {
            self.code.enc.Roundss(mode, d, s)
            try self.want.X(VecLen.L128, s)
        } else {
            m := ms[i - 64]
            self.code.enc.RoundssM(mode, d, m)
            try self.want.VMem(DwordPtr, &m)
        }
        try self.Imm8(imm)
        try self.want.End()
        try self.Mark()
        try self.want.Mn("vroundss")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        if i < 64 {
            self.code.enc.Vroundss(mode, d, a, s)
            try self.want.X(VecLen.L128, s)
        } else {
            m := ms[i - 64]
            self.code.enc.VroundssM(mode, d, a, m)
            try self.want.VMem(DwordPtr, &m)
        }
        try self.Imm8(imm)
        try self.want.End()
    }
    // cvtsi2ss / cvttss2si at W32 and W64, legacy and VEX
    for w in Dwords {
        for vex in [false, true] {
            for i in 0..64 + ms.Len() {
                x := XAt(i / 4)
                r := RegAt(i % 16)
                a := XAt(i * 3 + 1)
                try self.Mark()
                try self.want.VMn(vex, "cvtsi2ss")
                try self.want.X(VecLen.L128, x)
                if vex {
                    try self.want.X(VecLen.L128, a)
                }
                if i < 64 {
                    if vex { self.code.enc.Vcvtsi2ss(w, x, a, r) } else { self.code.enc.Cvtsi2ss(w, x, r) }
                    try self.want.Reg(w, r)
                } else {
                    m := ms[i - 64]
                    if vex { self.code.enc.Vcvtsi2ssM(w, x, a, m) } else { self.code.enc.Cvtsi2ssM(w, x, m) }
                    try self.want.VMem(GprPtr(w), &m)
                }
                try self.want.End()
                try self.Mark()
                try self.want.VMn(vex, "cvttss2si")
                try self.want.Reg(w, r)
                if i < 64 {
                    if vex { self.code.enc.Vcvttss2si(w, r, x) } else { self.code.enc.Cvttss2si(w, r, x) }
                    try self.want.X(VecLen.L128, x)
                } else {
                    m := ms[i - 64]
                    if vex { self.code.enc.Vcvttss2siM(w, r, m) } else { self.code.enc.Cvttss2siM(w, r, m) }
                    try self.want.VMem(DwordPtr, &m)
                }
                try self.want.End()
            }
        }
    }
    // movd/movq mem moves & movss/movsd reg-reg + VEX 3-op
    for k in 0..ms.Len() {
        m := ms[k]
        x := XAt(k)
        for vex in [false, true] {
            try self.Mark()
            if vex { self.code.enc.VmovdXM(x, m) } else { self.code.enc.MovdXM(x, m) }
            try self.want.VMn(vex, "movd")
            try self.want.X(VecLen.L128, x)
            try self.want.VMem(DwordPtr, &m)
            try self.want.End()
            try self.Mark()
            if vex { self.code.enc.VmovdMX(m, x) } else { self.code.enc.MovdMX(m, x) }
            try self.want.VMn(vex, "movd")
            try self.want.VMem(DwordPtr, &m)
            try self.want.X(VecLen.L128, x)
            try self.want.End()
            try self.Mark()
            if vex { self.code.enc.VmovqXM(x, m) } else { self.code.enc.MovqXM(x, m) }
            try self.want.VMn(vex, "movq")
            try self.want.X(VecLen.L128, x)
            try self.want.VMem(QwordPtr, &m)
            try self.want.End()
            try self.Mark()
            if vex { self.code.enc.VmovqMX(m, x) } else { self.code.enc.MovqMX(m, x) }
            try self.want.VMn(vex, "movq")
            try self.want.VMem(QwordPtr, &m)
            try self.want.X(VecLen.L128, x)
            try self.want.End()
        }
    }
    for i in 0..256 {
        d := XAt(i / 16)
        b := XAt(i)
        a := XAt(i * 5 + 3)
        try self.Mark()
        self.code.enc.MovssXX(d, b)
        try self.want.Mn("movss")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.MovsdXX(d, b)
        try self.want.Mn("movsd")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.Vmovss(d, a, b)
        try self.want.Mn("vmovss")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.Vmovsd(d, a, b)
        try self.want.Mn("vmovsd")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
    }
}

// Harness.WasmShufBlend sweeps VecBinImm, vpblendd, movhlps/movlhps and roundps/roundpd.
Harness.WasmShufBlend(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..VecBinImmCount {
        op := Cast[VecBinImm](Trunc[u8](t))
        for i in 0..64 + ms.Len() {
            imm := VecImms[i % VecImms.Len()]
            d := XAt(i / 4)
            s := XAt(i * 3 + 1)
            a := XAt(i * 5 + 2)
            try self.Mark()
            try self.want.Mn(VecBinImmNames[t])
            try self.want.X(VecLen.L128, d)
            if i < 64 {
                self.code.enc.SseBinImmRR(op, d, s, imm)
                try self.want.X(VecLen.L128, s)
            } else {
                m := ms[i - 64]
                self.code.enc.SseBinImmRM(op, d, m, imm)
                try self.want.VMem(XmmwordPtr, &m)
            }
            try self.Imm8(imm)
            try self.want.End()
            for l in Lens {
                try self.Mark()
                try self.want.VMn(true, VecBinImmNames[t])
                try self.want.X(l, d)
                try self.want.X(l, a)
                if i < 64 {
                    self.code.enc.VexBinImmRRR(op, l, d, a, s, imm)
                    try self.want.X(l, s)
                } else {
                    m := ms[i - 64]
                    self.code.enc.VexBinImmRRM(op, l, d, a, m, imm)
                    try self.want.VMem(VecPtr(l), &m)
                }
                try self.Imm8(imm)
                try self.want.End()
            }
        }
    }
    // vpblendd (AVX2)
    for l in Lens {
        for i in 0..64 + ms.Len() {
            imm := VecImms[i % VecImms.Len()]
            d := XAt(i / 4)
            a := XAt(i * 3 + 2)
            b := XAt(i * 5 + 1)
            try self.Mark()
            try self.want.Mn("vpblendd")
            try self.want.X(l, d)
            try self.want.X(l, a)
            if i < 64 {
                self.code.enc.Vpblendd(l, d, a, b, imm)
                try self.want.X(l, b)
            } else {
                m := ms[i - 64]
                self.code.enc.VpblenddM(l, d, a, m, imm)
                try self.want.VMem(VecPtr(l), &m)
            }
            try self.Imm8(imm)
            try self.want.End()
        }
    }
    // movhlps / movlhps + VEX
    for i in 0..256 {
        d := XAt(i / 16)
        b := XAt(i)
        a := XAt(i * 3 + 5)
        try self.Mark()
        self.code.enc.Movhlps(d, b)
        try self.want.Mn("movhlps")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.Movlhps(d, b)
        try self.want.Mn("movlhps")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.Vmovhlps(d, a, b)
        try self.want.Mn("vmovhlps")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
        try self.Mark()
        self.code.enc.Vmovlhps(d, a, b)
        try self.want.Mn("vmovlhps")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        try self.want.X(VecLen.L128, b)
        try self.want.End()
    }
    // roundps / roundpd + vroundps / vroundpd
    for is_pd in [false, true] {
        mn := if is_pd { "roundpd" } else { "roundps" }
        for i in 0..64 + ms.Len() {
            mode := RoundModes[i % 4]
            imm := u8(mode) | RoundInexact
            d := XAt(i / 4)
            s := XAt(i * 5 + 3)
            try self.Mark()
            try self.want.Mn(mn)
            try self.want.X(VecLen.L128, d)
            if i < 64 {
                if is_pd { self.code.enc.Roundpd(mode, d, s) } else { self.code.enc.Roundps(mode, d, s) }
                try self.want.X(VecLen.L128, s)
            } else {
                m := ms[i - 64]
                if is_pd { self.code.enc.RoundpdM(mode, d, m) } else { self.code.enc.RoundpsM(mode, d, m) }
                try self.want.VMem(XmmwordPtr, &m)
            }
            try self.Imm8(imm)
            try self.want.End()
            for l in Lens {
                try self.Mark()
                try self.want.VMn(true, mn)
                try self.want.X(l, d)
                if i < 64 {
                    if is_pd { self.code.enc.Vroundpd(mode, l, d, s) } else { self.code.enc.Vroundps(mode, l, d, s) }
                    try self.want.X(l, s)
                } else {
                    m := ms[i - 64]
                    if is_pd { self.code.enc.VroundpdM(mode, l, d, m) } else { self.code.enc.VroundpsM(mode, l, d, m) }
                    try self.want.VMem(VecPtr(l), &m)
                }
                try self.Imm8(imm)
                try self.want.End()
            }
        }
    }
}

// Harness.WasmExtractInsert sweeps all lane extract/insert forms (legacy & VEX) and BMI2 rorx.
Harness.WasmExtractInsert(mut self, ms: []Mem): OutOfMemory!void {
    for vex in [false, true] {
        for i in 0..64 + ms.Len() {
            r := RegAt(i % 16)
            x := XAt(i / 4)
            a := XAt(i * 3 + 5)
            b := XAt(i * 5 + 1)
            lane := Trunc[u8](i % 16)
            // pextrw / vpextrw
            if i < 64 {
                try self.Mark()
                if vex { self.code.enc.Vpextrw(r, x, lane) } else { self.code.enc.Pextrw(r, x, lane) }
                try self.want.VMn(vex, "pextrw")
                try self.want.Reg(Width.W32, r)
                try self.want.X(VecLen.L128, x)
                try self.Imm8(lane)
                try self.want.End()
            } else {
                m := ms[i - 64]
                try self.Mark()
                if vex { self.code.enc.VpextrwM(m, x, lane) } else { self.code.enc.PextrwM(m, x, lane) }
                try self.want.VMn(vex, "pextrw")
                try self.want.VMem(WordPtr, &m)
                try self.want.X(VecLen.L128, x)
                try self.Imm8(lane)
                try self.want.End()
            }
            // pextrb / pextrd / pextrq / extractps
            for kind in 0..4 {
                mn := match kind {
                    0 { "pextrb" }
                    1 { "pextrd" }
                    2 { "pextrq" }
                    _ { "extractps" }
                }
                w := if kind == 2 { Width.W64 } else { Width.W32 }
                ptr := match kind {
                    0 { BytePtr }
                    2 { QwordPtr }
                    _ { DwordPtr }
                }
                try self.Mark()
                try self.want.VMn(vex, mn)
                if i < 64 {
                    match kind {
                        0 { if vex { self.code.enc.Vpextrb(r, x, lane) } else { self.code.enc.Pextrb(r, x, lane) } }
                        1 { if vex { self.code.enc.Vpextrd(r, x, lane) } else { self.code.enc.Pextrd(r, x, lane) } }
                        2 { if vex { self.code.enc.Vpextrq(r, x, lane) } else { self.code.enc.Pextrq(r, x, lane) } }
                        _ { if vex { self.code.enc.Vextractps(r, x, lane) } else { self.code.enc.Extractps(r, x, lane) } }
                    }
                    try self.want.Reg(w, r)
                } else {
                    m := ms[i - 64]
                    match kind {
                        0 { if vex { self.code.enc.VpextrbM(m, x, lane) } else { self.code.enc.PextrbM(m, x, lane) } }
                        1 { if vex { self.code.enc.VpextrdM(m, x, lane) } else { self.code.enc.PextrdM(m, x, lane) } }
                        2 { if vex { self.code.enc.VpextrqM(m, x, lane) } else { self.code.enc.PextrqM(m, x, lane) } }
                        _ { if vex { self.code.enc.VextractpsM(m, x, lane) } else { self.code.enc.ExtractpsM(m, x, lane) } }
                    }
                    try self.want.VMem(ptr, &m)
                }
                try self.want.X(VecLen.L128, x)
                try self.Imm8(lane)
                try self.want.End()
            }
            // pinsrb / pinsrw / pinsrd / pinsrq
            for kind in 0..4 {
                mn := match kind {
                    0 { "pinsrb" }
                    1 { "pinsrw" }
                    2 { "pinsrd" }
                    _ { "pinsrq" }
                }
                w := if kind == 3 { Width.W64 } else { Width.W32 }
                ptr := match kind {
                    0 { BytePtr }
                    1 { WordPtr }
                    2 { DwordPtr }
                    _ { QwordPtr }
                }
                try self.Mark()
                try self.want.VMn(vex, mn)
                try self.want.X(VecLen.L128, x)
                if vex {
                    try self.want.X(VecLen.L128, a)
                }
                if i < 64 {
                    match kind {
                        0 { if vex { self.code.enc.Vpinsrb(x, a, r, lane) } else { self.code.enc.Pinsrb(x, r, lane) } }
                        1 { if vex { self.code.enc.Vpinsrw(x, a, r, lane) } else { self.code.enc.Pinsrw(x, r, lane) } }
                        2 { if vex { self.code.enc.Vpinsrd(x, a, r, lane) } else { self.code.enc.Pinsrd(x, r, lane) } }
                        _ { if vex { self.code.enc.Vpinsrq(x, a, r, lane) } else { self.code.enc.Pinsrq(x, r, lane) } }
                    }
                    try self.want.Reg(w, r)
                } else {
                    m := ms[i - 64]
                    match kind {
                        0 { if vex { self.code.enc.VpinsrbM(x, a, m, lane) } else { self.code.enc.PinsrbM(x, m, lane) } }
                        1 { if vex { self.code.enc.VpinsrwM(x, a, m, lane) } else { self.code.enc.PinsrwM(x, m, lane) } }
                        2 { if vex { self.code.enc.VpinsrdM(x, a, m, lane) } else { self.code.enc.PinsrdM(x, m, lane) } }
                        _ { if vex { self.code.enc.VpinsrqM(x, a, m, lane) } else { self.code.enc.PinsrqM(x, m, lane) } }
                    }
                    try self.want.VMem(ptr, &m)
                }
                try self.Imm8(lane)
                try self.want.End()
            }
            // insertps / vinsertps
            ins_imm := VecImms[i % VecImms.Len()]
            try self.Mark()
            try self.want.VMn(vex, "insertps")
            try self.want.X(VecLen.L128, x)
            if vex {
                try self.want.X(VecLen.L128, a)
            }
            if i < 64 {
                if vex { self.code.enc.Vinsertps(x, a, b, ins_imm) } else { self.code.enc.Insertps(x, b, ins_imm) }
                try self.want.X(VecLen.L128, b)
            } else {
                m := ms[i - 64]
                if vex { self.code.enc.VinsertpsM(x, a, m, ins_imm) } else { self.code.enc.InsertpsM(x, m, ins_imm) }
                try self.want.VMem(DwordPtr, &m)
            }
            try self.Imm8(ins_imm)
            try self.want.End()
        }
    }
    // BMI2 rorx
    for w in Dwords {
        for i in 0..64 + ms.Len() {
            d := RegAt(i / 4 % 16)
            s := RegAt(i % 16)
            c := VecCounts[i % VecCounts.Len()]
            try self.Mark()
            try self.want.Mn("rorx")
            try self.want.Reg(w, d)
            if i < 64 {
                self.code.enc.RorxRRI(w, d, s, c)
                try self.want.Reg(w, s)
            } else {
                m := ms[i - 64]
                self.code.enc.RorxRMI(w, d, m, c)
                try self.want.Mem(true, w, &m)
            }
            try self.Imm8(c)
            try self.want.End()
        }
    }
}

test "masm_x64 W1C 3.12: every Wasm FP, SIMD128 and rorx form disassembles and matches llvm-mc byte-for-byte" (sys: &System) {
    a := sys.arena
    var h := Harness(
        code: Asm.NewFor(a, cpu.FeatureSet.V3),
        want: NewListing(a),
        form_line: List[int].New(a),
        form_off: List[int].New(a),
        swaps: List[int].New(a),
    )
    mems := try SampleMems(a)
    try h.WasmScalar(mems.Items())
    try h.WasmShufBlend(mems.Items())
    try h.WasmExtractInsert(mems.Items())
    Assert(h.code.enc.Failure() == Fault.None)
    out := try Disassemble(sys, h.code.enc.Bytes(), false)
    if !out.found {
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 W1C disasm harness: SKIPPED: no llvm-objdump\n") else {}
        return
    }
    Assert(out.text.Len() > 0)
    got := try VecInstructions(a, out.text)
    bad := try h.Compare(sys, got.Items())
    sys.Print("masm_x64 W1C disasm harness: {n} instructions compared, {b} differ\n", (n: h.want.lines, b: bad)) else {}
    Assert(bad == 0)
    longer := try h.McCheck(sys)
    if longer < 0 {
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 W1C llvm-mc check: SKIPPED: no llvm-mc\n") else {}
        return
    }
    sys.Print("masm_x64 W1C llvm-mc check: {n} forms, {b} differ from llvm-mc's encoding\n", (n: h.form_off.Len(), b: longer)) else {}
    Assert(longer == 0)
}
