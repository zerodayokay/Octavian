// Why: Completes the vector/BMI disassembly sweep and runs both `llvm-objdump` and `llvm-mc` verification tests.
// What: `Harness` methods (`Rounds`, `Blends`, `Extracts`, `Bcasts`, `GprVec`, `Bits`, `AllVec`) and the full vector/VEX/BMI disassembly + shortest-encoding test.
// How: Encodes every SSE4.1, AVX/AVX2, GPR-to-XMM, and BMI form into a `FeatureSet.V3` encoder and checks both `llvm-objdump` text and `llvm-mc` byte-for-byte shortest encoding.

import oct_platform.cpu

const RoundModes: [4]RoundMode = [RoundMode.Nearest, RoundMode.Floor, RoundMode.Ceil, RoundMode.Trunc]
const BitCounts: [3]BitCount = [BitCount.Popcnt, BitCount.Tzcnt, BitCount.Lzcnt]
const BitNames: [3]str = ["popcnt", "tzcnt", "lzcnt"]
const ShiftXs: [3]ShiftX = [ShiftX.Shlx, ShiftX.Sarx, ShiftX.Shrx]
const WideWidths: [3]Width = [Width.W16, Width.W32, Width.W64]

// Harness.Rounds sweeps `roundsd` and `vroundsd` with every mode over every register pair or triple and every
// memory operand.
Harness.Rounds(mut self, ms: []Mem): OutOfMemory!void {
    for i in 0..256 + ms.Len() {
        mode := RoundModes[i % 4]
        imm := u8(mode) | RoundInexact
        d := XAt(i / 16)
        a := XAt(i * 3 + 7)
        try self.Mark()
        try self.want.Mn("roundsd")
        try self.want.X(VecLen.L128, d)
        if i < 256 {
            self.code.enc.Roundsd(mode, d, XAt(i))
            try self.want.X(VecLen.L128, XAt(i))
        } else {
            m := ms[i - 256]
            self.code.enc.RoundsdRM(mode, d, m)
            try self.want.VMem(QwordPtr, &m)
        }
        try self.Imm8(imm)
        try self.want.End()
        try self.Mark()
        try self.want.Mn("vroundsd")
        try self.want.X(VecLen.L128, d)
        try self.want.X(VecLen.L128, a)
        if i < 256 {
            self.code.enc.Vroundsd(mode, d, a, XAt(i))
            try self.want.X(VecLen.L128, XAt(i))
        } else {
            m := ms[i - 256]
            self.code.enc.VroundsdRRM(mode, d, a, m)
            try self.want.VMem(QwordPtr, &m)
        }
        try self.Imm8(imm)
        try self.want.End()
    }
}

// Harness.Blends sweeps `pblendvb` (mask xmm0) and `vpblendvb` at each length over every register pair, with the
// other two registers rotating, and every memory operand.
Harness.Blends(mut self, ms: []Mem): OutOfMemory!void {
    for i in 0..256 + ms.Len() {
        d := XAt(i / 16)
        try self.Mark()
        try self.want.Mn("pblendvb")
        try self.want.X(VecLen.L128, d)
        if i < 256 {
            self.code.enc.Pblendvb(d, XAt(i))
            try self.want.X(VecLen.L128, XAt(i))
        } else {
            m := ms[i - 256]
            self.code.enc.PblendvbRM(d, m)
            try self.want.VMem(XmmwordPtr, &m)
        }
        try self.want.X(VecLen.L128, Xmm.X0)
        try self.want.End()
        for l in Lens {
            a := XAt(i * 5 + 2)
            mask := XAt(i * 11 + 9)
            try self.Mark()
            try self.want.Mn("vpblendvb")
            try self.want.X(l, d)
            try self.want.X(l, a)
            if i < 256 {
                self.code.enc.Vpblendvb(l, d, a, XAt(i), mask)
                try self.want.X(l, XAt(i))
            } else {
                m := ms[i - 256]
                self.code.enc.VpblendvbRRM(l, d, a, m, mask)
                try self.want.VMem(VecPtr(l), &m)
            }
            try self.want.X(l, mask)
            try self.want.End()
        }
    }
}

// Harness.Lanes sweeps the extracts (both halves) over every register pair and memory operand, the broadcasts at each
// length they have from every register pair and memory operand, and `vzeroupper`.
Harness.Lanes(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..2 {
        op := Cast[VecExtract](Trunc[u8](t))
        for i in 0..256 + ms.Len() {
            high := i % 2 == 1
            s := XAt(i / 16)
            try self.Mark()
            try self.want.Mn(VecExtractNames[t])
            if i < 256 {
                self.code.enc.VextractRR(op, XAt(i), s, high)
                try self.want.X(VecLen.L128, XAt(i))
            } else {
                m := ms[i - 256]
                self.code.enc.VextractMR(op, m, s, high)
                try self.want.VMem(XmmwordPtr, &m)
            }
            try self.want.X(VecLen.L256, s)
            try self.Imm8(if high { 1 } else { 0 })
            try self.want.End()
        }
    }
    for t in 0..5 {
        op := Cast[VecBcast](Trunc[u8](t))
        for l in Lens {
            if op == VecBcast.Vbroadcastsd && l == VecLen.L128 {
                continue
            }
            for i in 0..256 + ms.Len() {
                d := XAt(i / 16)
                try self.Mark()
                try self.want.Mn(VecBcastNames[t])
                try self.want.X(l, d)
                if i < 256 {
                    self.code.enc.VbroadcastRR(op, l, d, XAt(i))
                    try self.want.X(VecLen.L128, XAt(i))
                } else {
                    m := ms[i - 256]
                    self.code.enc.VbroadcastRM(op, l, d, m)
                    ptr := match op {
                        .Vpbroadcastb { BytePtr }
                        .Vpbroadcastd | .Vbroadcastss { DwordPtr }
                        _ { QwordPtr }
                    }
                    try self.want.VMem(ptr, &m)
                }
                try self.want.End()
            }
        }
    }
    try self.Mark()
    self.code.enc.Vzeroupper()
    try self.want.Line("vzeroupper")
}

// Harness.GprVec sweeps the forms between general and vector registers at W32 and W64, legacy and VEX: movd/movq both
// ways, cvtsi2sd and cvttsd2si (register and memory), and the sign-mask moves at each length.
Harness.GprVec(mut self, ms: []Mem): OutOfMemory!void {
    for w in Dwords {
        mv := if w == Width.W64 { "movq" } else { "movd" }
        for vex in [false, true] {
            for i in 0..256 {
                x := XAt(i / 16)
                r := RegAt(i % 16)
                a := XAt(i * 3 + 1)
                try self.Mark()
                try self.want.VMn(vex, mv)
                try self.want.X(VecLen.L128, x)
                try self.want.Reg(w, r)
                try self.want.End()
                if vex { self.code.enc.VmovdXR(w, x, r) } else { self.code.enc.MovdXR(w, x, r) }
                try self.Mark()
                try self.want.VMn(vex, mv)
                try self.want.Reg(w, r)
                try self.want.X(VecLen.L128, x)
                try self.want.End()
                if vex { self.code.enc.VmovdRX(w, r, x) } else { self.code.enc.MovdRX(w, r, x) }
                try self.Mark()
                try self.want.VMn(vex, "cvtsi2sd")
                try self.want.X(VecLen.L128, x)
                if vex {
                    try self.want.X(VecLen.L128, a)
                    self.code.enc.Vcvtsi2sdXR(w, x, a, r)
                } else {
                    self.code.enc.Cvtsi2sdXR(w, x, r)
                }
                try self.want.Reg(w, r)
                try self.want.End()
                try self.Mark()
                try self.want.VMn(vex, "cvttsd2si")
                try self.want.Reg(w, r)
                try self.want.X(VecLen.L128, x)
                try self.want.End()
                if vex { self.code.enc.Vcvttsd2siRX(w, r, x) } else { self.code.enc.Cvttsd2siRX(w, r, x) }
            }
            for k in 0..16 + ms.Len() {
                m := MemAt(ms, k)
                x := XAt(k)
                r := RegAt(k % 16)
                a := XAt(k * 3 + 1)
                try self.Mark()
                try self.want.VMn(vex, "cvtsi2sd")
                try self.want.X(VecLen.L128, x)
                if vex {
                    try self.want.X(VecLen.L128, a)
                    self.code.enc.Vcvtsi2sdXM(w, x, a, m)
                } else {
                    self.code.enc.Cvtsi2sdXM(w, x, m)
                }
                try self.want.VMem(GprPtr(w), &m)
                try self.want.End()
                try self.Mark()
                try self.want.VMn(vex, "cvttsd2si")
                try self.want.Reg(w, r)
                try self.want.VMem(QwordPtr, &m)
                try self.want.End()
                if vex { self.code.enc.Vcvttsd2siRM(w, r, m) } else { self.code.enc.Cvttsd2siRM(w, r, m) }
            }
        }
    }
    try self.Masks()
}

// Harness.Masks sweeps the sign-mask moves over every register pair, legacy and VEX at each length.
Harness.Masks(mut self): OutOfMemory!void {
    for t in 0..3 {
        op := Cast[VecMask](Trunc[u8](t))
        for form in 0..3 {
            vex := form > 0
            l := if form == 2 { VecLen.L256 } else { VecLen.L128 }
            for i in 0..256 {
                r := RegAt(i / 16)
                try self.Mark()
                if vex { self.code.enc.VmovmskRX(op, l, r, XAt(i)) } else { self.code.enc.MovmskRX(op, r, XAt(i)) }
                try self.want.VMn(vex, VecMaskNames[t])
                try self.want.Reg(Width.W32, r)
                try self.want.X(l, XAt(i))
                try self.want.End()
            }
        }
    }
}

// Harness.Bits sweeps the bit counts at W16, W32 and W64, and andn and the BMI2 shifts at W32 and W64, over every
// register pair (the third register rotating) and every memory operand.
Harness.Bits(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..3 {
        for w in WideWidths {
            for k in 0..256 + ms.Len() {
                d := RegAt(k / 16 % 16)
                try self.Mark()
                try self.want.Mn(BitNames[t])
                try self.want.Reg(w, d)
                if k < 256 {
                    self.code.enc.BitCountRR(BitCounts[t], w, d, RegAt(k % 16))
                    try self.want.Reg(w, RegAt(k % 16))
                } else {
                    m := ms[k - 256]
                    self.code.enc.BitCountRM(BitCounts[t], w, d, m)
                    try self.want.Mem(true, w, &m)
                }
                try self.want.End()
            }
        }
    }
    for w in Dwords {
        for k in 0..256 + ms.Len() {
            d := RegAt(k / 16 % 16)
            a := RegAt((k * 7 + 3) % 16)
            try self.Mark()
            try self.want.Mn("andn")
            try self.want.Reg(w, d)
            try self.want.Reg(w, a)
            if k < 256 {
                self.code.enc.AndnRRR(w, d, a, RegAt(k % 16))
                try self.want.Reg(w, RegAt(k % 16))
            } else {
                m := ms[k - 256]
                self.code.enc.AndnRRM(w, d, a, m)
                try self.want.Mem(true, w, &m)
            }
            try self.want.End()
            for op in ShiftXs {
                try self.Mark()
                try self.want.Mn(ShiftXNames[Cast[int](u8(op))])
                try self.want.Reg(w, d)
                if k < 256 {
                    self.code.enc.ShiftXRRR(op, w, d, RegAt(k % 16), a)
                    try self.want.Reg(w, RegAt(k % 16))
                } else {
                    m := ms[k - 256]
                    self.code.enc.ShiftXRMR(op, w, d, m, a)
                    try self.want.Mem(true, w, &m)
                }
                try self.want.Reg(w, a)
                try self.want.End()
            }
        }
    }
}

// Harness.AllVec emits every vector, VEX, and bit-count form of the sweep.
Harness.AllVec(mut self, ms: []Mem): OutOfMemory!void {
    try self.VecOps(ms)
    try self.VecUns(ms)
    try self.Moves(ms)
    try self.Shuffles(ms)
    try self.Compares(ms)
    try self.Rounds(ms)
    try self.Blends(ms)
    try self.Lanes(ms)
    try self.GprVec(ms)
    try self.Bits(ms)
}

test "masm_x64 3.12: every vector, VEX and bit-count form disassembles to its intended instruction (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var h := Harness(
        code: Asm.NewFor(a, cpu.FeatureSet.V3),
        want: NewListing(a),
        form_line: List[int].New(a),
        form_off: List[int].New(a),
        swaps: List[int].New(a),
    )
    mems := try SampleMems(a)
    try h.AllVec(mems.Items())
    Assert(h.code.enc.Failure() == Fault.None)
    out := try Disassemble(sys, h.code.enc.Bytes(), false)
    if !out.found {
        // Fails where the environment requires llvm-objdump; skips only where none exists.
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 vector disasm harness: SKIPPED: no llvm-objdump in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return
    }
    Assert(out.text.Len() > 0)
    got := try VecInstructions(a, out.text)
    bad := try h.Compare(sys, got.Items())
    sys.Print("masm_x64 vector disasm harness: {n} instructions compared, {b} differ\n", (n: h.want.lines, b: bad)) else {}
    Assert(bad == 0)
    // The shortest encoding: llvm-mc's bytes for the same listing (tests_vec_mc.mk).
    longer := try h.McCheck(sys)
    if longer < 0 {
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 vector llvm-mc check: SKIPPED: no llvm-mc in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return
    }
    sys.Print("masm_x64 vector llvm-mc check: {n} forms, {b} differ from llvm-mc's encoding\n", (n: h.form_off.Len(), b: longer)) else {}
    Assert(longer == 0)
}
