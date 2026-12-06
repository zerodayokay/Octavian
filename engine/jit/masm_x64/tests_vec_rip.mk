// Why: Tests RIP-relative addressing on legacy SSE, trailing-`imm8`, `VEX.256`, and 3-byte VEX BMI forms.
// What: Unit tests verifying byte-exact encodings, `llvm-objdump` target resolution, and `BadForm` rejections on invalid base-less vector operands.
// How: Emits `addsd`, `roundsd`, `vaddpd`, and `andn` against pool constants and checks that `disp32` accounts for trailing `imm8` bytes.

import oct_platform.cpu

// RipForm emits one form reaching l: 0 addsd, 1 roundsd with an imm8, 2 vaddpd ymm, 3 andn.
RipForm(e: mut Enc, i: int, l: Label) {
    m := Mem.Rip(l)
    match i {
        0 { e.SseRM(VecOp.Addsd, Xmm.X9, m) }
        1 { e.RoundsdRM(RoundMode.Floor, Xmm.X1, m) }
        2 { e.VexRRM(VecOp.Addpd, VecLen.L256, Xmm.X8, Xmm.X2, m) }
        _ { e.AndnRRM(Width.W64, Gpr.Rax, Gpr.Rcx, m) }
    }
}

// The bytes before each form's disp32, and the length of what follows it (roundsd's imm8: Floor with the precision
// exception suppressed, 9).
const RipHeads: [4][]u8 = [b"\xF2\x44\x0F\x58\x0D", b"\x66\x0F\x3A\x0B\x0D", b"\xC5\x6D\x58\x05", b"\xC4\xE2\xF0\xF2\x05"]
const RipTails: [4]int = [0, 1, 0, 0]

// The listing's text of each form before its RIP operand.
const RipTexts: [4]str = ["addsd\txmm9, qword ptr ", "roundsd\txmm1, qword ptr ", "vaddpd\tymm8, ymm2, ymmword ptr ", "andn\trax, rcx, qword ptr "]

test "masm_x64 3.3: a vector or BMI form's RIP operand is measured from the end of its instruction, after any imm8 (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var e := Enc.NewFor(a, cpu.FeatureSet.V3)
    c64 := e.Const64(0x4009_21FB_5444_2D18)
    c128 := e.Const128(1, 2)
    c256 := e.Const256([1, 2, 3, 4])
    targets := [c64, c128, c256, c64]
    var starts: [5]int = [0; 5]
    for i in 0..4 {
        starts[i] = e.Offset()
        RipForm(mut e, i, targets[i])
    }
    starts[4] = e.Offset()
    e.Ret()
    Assert(Fin(mut e))
    code := e.Bytes()
    var l := NewListing(a)
    for i in 0..4 {
        head := RipHeads[i]
        at := starts[i]
        end := starts[i + 1]
        // The form's length: its head, the disp32 and its tail.
        Assert(end - at == head.Len() + 4 + RipTails[i])
        for j in 0..head.Len() {
            Assert(code[at + j] == head[j])
        }
        t := e.LabelOffset(targets[i]) else {
            Assert(false)
            return
        }
        // The disp32 reaches the target from the end of the instruction, past the imm8.
        Assert(Le32At(code, at + head.Len()) == t - end)
        if RipTails[i] == 1 {
            Assert(code[end - 1] == 0x09)
        }
        try l.Loc(at)
        try l.Str(RipTexts[i])
        try l.Str("[rip + ")
        try l.Hex(i64(t - end))
        try l.Str("]")
        if RipTails[i] == 1 {
            try l.Str(", 0x9")
        }
        try l.Target(t)
    }
    try l.Loc(starts[4])
    try l.Line("ret")
    k := try Disagree(sys, "vector rip", code[0..e.CodeLen()], &l)
    if k == -1 {
        Assert(!ObjdumpRequired(sys))
        return
    }
    Assert(k == 0)
}

test "masm_x64 3.2: a base-less vector operand with an index, without a target or with another encoder's label is BadForm" (sys: &System) {
    a := sys.arena
    var other := Enc.NewFor(a, cpu.FeatureSet.V3)
    _ = other.NewLabel()
    // Label 1 of another encoder: this one has made none.
    foreign := other.NewLabel()
    var e := Enc.NewFor(a, cpu.FeatureSet.V3)
    c := e.Const64(1)
    var m := Mem.Rip(c)
    m.index = some(Gpr.Rcx)
    e.SseRM(VecOp.Addsd, Xmm.X0, m)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.NewFor(a, cpu.FeatureSet.V3)
    e.VexRRM(VecOp.Addpd, VecLen.L128, Xmm.X0, Xmm.X1, Mem.Rip(foreign))
    Assert(Refused(&e, Fault.BadForm))
}
