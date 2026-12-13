// Why: Verifies `Glint` value macros emit exact shortest encodings, enforce pinned-register rules, and compute valid NaN-boxed results across all value tags.
// What: `Emitted`, `Refused`, `Words`, `NaNs`, `NotNaNs`, and tests for cell displacements, pinned-register refusals, tag precision, NaN canonicalization, `ScriptImm` sizing, and `llvm-objdump`/`llvm-mc` parity.
// How: Executes emitted bytes on `Cpu` over a full matrix of tagged values and IEEE 754 NaN/non-NaN bit patterns and checks every macro against `llvm-objdump` and `llvm-mc`.

import layout
import masm_x64
import oct_heap.word

// Emitted is true when g emitted exactly want and recorded no failure.
Emitted(g: &Glint, want: []u8): bool {
    return g.Failure() == Fault.None && g.Offset() == want.Len() && HasBytes(g.Bytes(), 0, want)
}

// Refused is true when g recorded f and emitted nothing.
Refused(g: &Glint, f: Fault): bool {
    return g.Failure() == f && g.Offset() == 0
}

test "masm 3.1: a Lumen cell is [rbx + disp], disp8 through 120 and disp32 from 128" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.LoadCell(Gpr.Rax, Trunc[i32](layout.LumenArgc))
    Assert(Emitted(&g, b"\x48\x8B\x43\x18"))
    g = Glint.New(a)
    g.LoadCell(Gpr.R8, Trunc[i32](layout.LumenArgs + 7 * layout.LumenCellBytes))
    Assert(Emitted(&g, b"\x4C\x8B\x43\x78"))
    g = Glint.New(a)
    g.LoadCell(Gpr.Rax, Trunc[i32](layout.LumenArgs + 8 * layout.LumenCellBytes))
    Assert(Emitted(&g, b"\x48\x8B\x83\x80\x00\x00\x00"))
    g = Glint.New(a)
    g.StoreCell(Trunc[i32](layout.LumenCallee), Gpr.Rcx)
    Assert(Emitted(&g, b"\x48\x89\x4B\x28"))
    // The header's cells follow the Lumen frame layout: `this` is cell 7.
    g = Glint.New(a)
    g.LoadCell(Gpr.Rdx, Trunc[i32](layout.LumenThis))
    Assert(Emitted(&g, b"\x48\x8B\x53\x38"))
    // A displacement below the frame base, or not a whole cell, is refused.
    g = Glint.New(a)
    g.LoadCell(Gpr.Rax, -8)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.StoreCell(12, Gpr.Rax)
    Assert(Refused(&g, Fault.BadForm))
    // A tag test on a cell is one 7-byte `cmp dword [rbx + d + 4], hi`, then its jne.
    g = Glint.New(a)
    l := g.NewLabel()
    g.TestCellHigh(Trunc[i32](layout.LumenThis), word.HiInt32, l)
    Assert(HasBytes(g.Bytes(), 0, b"\x81\x7B\x3C\x00\x00\xF9\xFF") && g.Offset() == 7 + 6)
    // A boxed Int32 goes straight into a cell: the payload, then the tag half, with no scratch register.
    g = Glint.New(a)
    g.StoreInt32Cell(Trunc[i32](layout.LumenArgc), Gpr.Rcx)
    Assert(Emitted(&g, b"\x89\x4B\x18\xC7\x43\x1C\x00\x00\xF9\xFF"))
    g = Glint.New(a)
    l2 := g.NewLabel()
    g.TestCellHigh(12, word.HiInt32, l2)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.StoreInt32Cell(-8, Gpr.Rcx)
    Assert(Refused(&g, Fault.BadForm))
}

test "masm: inline string literals use one atom relocation and a fixed string tag" (sys: &System) {
    var g := Glint.New(sys.arena)
    g.StoreAtomCell(Trunc[i32](layout.LumenThis), 77)
    Assert(Emitted(&g, b"\xC7\x43\x38\x4D\x00\x00\x00\xC7\x43\x3C\x00\x00\xFC\xFF"))
    try g.Finish()
    relocs := g.Relocs()
    Assert(relocs.Len() == 1 && relocs[0].kind == masm_x64.RelocKind.Imm32Atom)
    Assert(relocs[0].arg == 77 && relocs[0].at == 3)
    g = Glint.New(sys.arena)
    g.StoreAtomCell(-8, 77)
    Assert(Refused(&g, Fault.BadForm))
}

test "masm: hasOwn guards callee and probes only the same native function feedback" (sys: &System) {
    var g := Glint.New(sys.arena)
    d := Deferred(entry: g.NewLabel(), resume: g.NewLabel())
    recv := Trunc[i32](layout.LumenThis)
    key := Trunc[i32](layout.LumenArgs)
    g.HasOwn(17, recv, recv, key, d)
    g.Bind(d.entry)
    g.Bind(d.resume)
    try g.Finish()
    relocs := g.Relocs()
    Assert(relocs.Len() == 3)
    for r in relocs {
        Assert(r.kind == masm_x64.RelocKind.Imm32Function && r.arg == 17)
    }
}

test "masm: charCodeAt checks the installed function and masks an indexed byte load" (sys: &System) {
    for mask in [false, true] {
        var g := Glint.New(sys.arena)
        g.SetSpectreIndexMask(mask)
        d := Deferred(entry: g.NewLabel(), resume: g.NewLabel())
        recv := Trunc[i32](layout.LumenThis)
        arg := Trunc[i32](layout.LumenArgs)
        g.StringCharCodeAt(17, recv, recv, arg, d)
        g.Bind(d.entry)
        g.Bind(d.resume)
        try g.Finish()
        relocs := g.Relocs()
        Assert(relocs.Len() == 1 && relocs[0].kind == masm_x64.RelocKind.Imm32Function)
        Assert(relocs[0].arg == 17)
        Assert((g.SpectreMaskSites().Len() > 0) == mask)
    }
}

test "masm 3.2: a value macro never writes rsp, rbx, rbp, r14 or r15" (sys: &System) {
    a := sys.arena
    pinned := [Gpr.Rsp, Gpr.Rbx, Gpr.Rbp, Gpr.R14, Gpr.R15]
    for p in pinned {
        var g := Glint.New(a)
        l := g.NewLabel()
        g.LoadCell(p, Trunc[i32](layout.LumenThis))
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.TestHigh(Gpr.Rax, p, word.HiInt32, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.TestDouble(Gpr.Rax, p, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.UnboxInt32(p, Gpr.Rax, Gpr.Rcx, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.UnboxDouble(p, Gpr.Rax, Gpr.Rcx, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        // A pinned scratch refuses the whole unbox: no move follows the refused tag test.
        g = Glint.New(a)
        g.UnboxInt32(Gpr.Rdx, Gpr.Rax, p, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.UnboxDouble(Gpr.Rdx, Gpr.Rax, p, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.BoxInt32(p, Gpr.Rax)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.BoxUnsafeDouble(Gpr.Rax, p, Gpr.Rdx)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.LoadConst(p, word.Undefined)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.AddInt32(p, Gpr.Rax, l)
        Assert(Refused(&g, Fault.PinnedWrite))
        g = Glint.New(a)
        g.MulInt32(Gpr.Rax, Gpr.Rcx, p, l)
        Assert(Refused(&g, Fault.PinnedWrite))
    }
    // Reading a pinned register is allowed: the cell store's source, the tag test's word.
    var g := Glint.New(a)
    l := g.NewLabel()
    g.StoreCell(Trunc[i32](layout.LumenThis), Gpr.R15)
    g.TestHigh(Gpr.R14, Gpr.Rax, word.HiObject, l)
    Assert(g.Failure() == Fault.None)
    // Macros that need two registers apart refuse one register twice.
    g = Glint.New(a)
    g.BoxInt32(Gpr.Rax, Gpr.Rax)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.TestHigh(Gpr.Rax, Gpr.Rax, word.HiInt32, l)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.BoxUnsafeDouble(Gpr.Rax, Gpr.Rcx, Gpr.Rcx)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.UnboxInt32(Gpr.Rdx, Gpr.Rax, Gpr.Rax, l)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    g.UnboxDouble(Gpr.Rdx, Gpr.Rax, Gpr.Rax, l)
    Assert(Refused(&g, Fault.BadForm))
}

// The words of every kind the tag tests are run over: Int32 at its edges, doubles (the canonical NaNs,
// the infinities, the largest word below the Int32 tag), each special, each reference kind, the sentinels, and a
// corrupt Int32 whose bits 47..32 are not zero.
const Words: [21]word.Value = [
    0xFFF9_0000_0000_0005, 0xFFF9_0000_FFFF_FFFF, 0xFFF9_0000_8000_0000, 0xFFF9_0000_0000_0000,
    0x0000_0000_0000_0000, 0x3FF0_0000_0000_0000, 0x7FF8_0000_0000_0000, 0xFFF8_0000_0000_0000,
    0xFFF0_0000_0000_0000, 0xFFF8_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000,
    word.Undefined, word.Null, word.True,
    0xFFFB_0000_0000_0010, 0xFFFC_0000_0000_0010, 0xFFFD_0000_0000_0010, 0xFFFE_0000_0000_0010,
    word.Exc, word.Term, 0xFFF9_0001_0000_0001,
]

test "masm V4: each tag test falls through exactly on its kind, on the emulator" (sys: &System) {
    a := sys.arena
    his := [word.HiInt32, word.HiSpecial, word.HiObject, word.HiString, word.HiSymbol, word.HiBigInt]
    for hi in his {
        var g := Glint.New(a)
        miss := g.NewLabel()
        g.TestHigh(Gpr.R9, Gpr.R10, hi, miss)
        g.Marked(miss)
        try Fin(mut g)
        code := Code(&g)
        for w in Words {
            c := Run(code, &[(r: Gpr.R9, v: w)])
            want := if Trunc[u32](w >> 32) == hi { Halt.Trap } else { Halt.End }
            Assert(c.halt == want)
        }
    }
    limits := [word.DoubleLimit, word.NumberLimit]
    for i in 0..2 {
        var g := Glint.New(a)
        miss := g.NewLabel()
        if i == 0 {
            g.TestDouble(Gpr.Rax, Gpr.Rcx, miss)
        } else {
            g.TestNumber(Gpr.Rax, Gpr.Rcx, miss)
        }
        g.Marked(miss)
        try Fin(mut g)
        code := Code(&g)
        for w in Words {
            c := Run(code, &[(r: Gpr.Rax, v: w)])
            want := if w < limits[i] { Halt.Trap } else { Halt.End }
            Assert(c.halt == want)
        }
    }
}

test "masm V4: register and cell tag tests refuse a value outside the tag set" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    miss := g.NewLabel()
    g.TestHigh(Gpr.Rax, Gpr.Rcx, word.HiInt32 + 1, miss)
    Assert(Refused(&g, Fault.BadForm))
    g = Glint.New(a)
    cell_miss := g.NewLabel()
    g.TestCellHigh(Trunc[i32](layout.LumenThis), word.HiInt32 + 1, cell_miss)
    Assert(Refused(&g, Fault.BadForm))
}

test "masm V1: unbox takes its tag test first; Int32 box and unbox round-trip, zero-extended" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    miss := g.NewLabel()
    g.UnboxInt32(Gpr.Rdx, Gpr.Rax, Gpr.Rcx, miss)
    g.BoxInt32(Gpr.R8, Gpr.Rdx)
    g.Marked(miss)
    try Fin(mut g)
    code := Code(&g)
    for w in Words {
        c := Run(code, &[(r: Gpr.Rax, v: w)])
        if Trunc[u32](w >> 32) == word.HiInt32 {
            Assert(c.halt == Halt.Trap)
            Assert(Reg(&c, Gpr.Rdx) == (w & 0xFFFF_FFFF))
            Assert(Reg(&c, Gpr.R8) == w)
        } else {
            Assert(c.halt == Halt.End)
        }
    }
    // In place, the unbox clears the tag.
    g = Glint.New(a)
    miss2 := g.NewLabel()
    g.UnboxInt32(Gpr.Rax, Gpr.Rax, Gpr.Rcx, miss2)
    g.Marked(miss2)
    try Fin(mut g)
    code2 := Code(&g)
    tagged: word.Value = 0xFFF9_0000_8000_0001
    c := Run(code2, &[(r: Gpr.Rax, v: tagged)])
    Assert(c.halt == Halt.Trap && Reg(&c, Gpr.Rax) == 0x8000_0001)
    // A double unboxes to its own bits; a tagged word takes the miss branch and is never moved.
    g = Glint.New(a)
    miss3 := g.NewLabel()
    g.UnboxDouble(Gpr.Rdx, Gpr.Rax, Gpr.Rcx, miss3)
    g.Marked(miss3)
    try Fin(mut g)
    code3 := Code(&g)
    for w in Words {
        d := Run(code3, &[(r: Gpr.Rax, v: w)])
        if w < word.DoubleLimit {
            Assert(d.halt == Halt.Trap && Reg(&d, Gpr.Rdx) == w)
        } else {
            Assert(d.halt == Halt.End && Reg(&d, Gpr.Rdx) == 0)
        }
    }
}

// NaN patterns covering quiet and signalling NaNs,
// both signs, payloads in bits 48..50 and in the low bits, a NaN whose negation is `EXC` (7FFF_..._FFFE), the
// signalling FFF3_... that quieting turns into an Object tag, payload NaNs shaped like every tag, the hole NaN.
const NaNs: [20]word.Value = [
    0x7FF0_0000_0000_0001, 0x7FF4_0000_0000_0000, 0x7FF7_FFFF_FFFF_FFFF, 0x7FF8_0000_0000_0000,
    0x7FF8_0000_0000_0001, 0x7FF9_0000_0000_0000, 0x7FFF_FFFF_FFFF_FFFE, 0x7FFF_FFFF_FFFF_FFFF,
    0xFFF0_0000_0000_0001, 0xFFF3_0000_0000_0001, 0xFFF7_FFFF_FFFF_FFFF, 0xFFF8_0000_0000_0000,
    0xFFF8_0000_0000_0001, 0xFFF9_0000_0000_0001, 0xFFFA_0000_0000_0003, 0xFFFB_0000_0000_0010,
    0xFFFC_0000_0000_0001, 0xFFFE_0000_0000_0001, 0xFFFF_FFFF_FFFF_FFFE, 0xFFFF_FFFF_FFFF_FFFF,
]

// Doubles that are not NaNs, which a box leaves unchanged: zeros, infinities, the largest finite and the smallest
// subnormal of each sign, ordinary values.
const NotNaNs: [10]word.Value = [
    0x0000_0000_0000_0000, 0x8000_0000_0000_0000, 0x7FF0_0000_0000_0000, 0xFFF0_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF, 0xFFEF_FFFF_FFFF_FFFF, 0x0000_0000_0000_0001, 0x8000_0000_0000_0001,
    0x3FF0_0000_0000_0000, 0xC009_21FB_5444_2D18,
]

test "masm J6: boxing an unsafe double turns every NaN into V1's canonical NaN and keeps every other double" (sys: &System) {
    a := sys.arena
    // Low registers, and REX registers with r13 as the lea's base (its disp8 0 form).
    sets := [[Gpr.Rax, Gpr.Rcx, Gpr.Rdx], [Gpr.R13, Gpr.R10, Gpr.R11]]
    for s in sets {
        var g := Glint.New(a)
        g.BoxUnsafeDouble(s[0], s[1], s[2])
        try Fin(mut g)
        code := Code(&g)
        for w in NaNs {
            // The oracle is IEEE 754's: a NaN is the one double unequal to itself.
            x := f64.FromBits(w)
            Assert(x != x)
            c := Run(code, &[(r: s[0], v: w)])
            Assert(c.halt == Halt.End && Reg(&c, s[0]) == word.CanonicalNaN)
        }
        for w in NotNaNs {
            x := f64.FromBits(w)
            Assert(x == x)
            c := Run(code, &[(r: s[0], v: w)])
            Assert(c.halt == Halt.End && Reg(&c, s[0]) == w)
        }
    }
    // The sequence itself: branch-free, 31 bytes, no XMM register.
    var g := Glint.New(a)
    g.BoxUnsafeDouble(Gpr.Rax, Gpr.Rcx, Gpr.Rdx)
    want := b"\x48\x8D\x0C\x00\x48\xBA\x00\x00\x00\x00\x00\x00\xE0\xFF\x48\x39\xD1\x48\xBA\x00\x00\x00\x00\x00\x00\xF8\xFF\x48\x0F\x47\xC2"
    Assert(Emitted(&g, want))
}

test "masm 3.3: a script constant takes the shortest move, through the one ScriptImm hook" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    // +0.0: `mov eax, 0` (the upper half is zeroed).
    g.LoadConst(Gpr.Rax, 0)
    Assert(Emitted(&g, b"\xB8\x00\x00\x00\x00"))
    g = Glint.New(a)
    g.LoadConst(Gpr.R9, word.Undefined)
    Assert(Emitted(&g, b"\x49\xB9\x00\x00\x00\x00\x00\x00\xFA\xFF"))
    // A word whose value as an i64 is a negative i32 takes the sign-extended form.
    g = Glint.New(a)
    g.LoadConst(Gpr.Rax, word.Exc)
    Assert(Emitted(&g, b"\x48\xC7\xC0\xFE\xFF\xFF\xFF"))
}

test "masm 3.12: every value and int32 macro disassembles to its intended instructions, each the shortest form (llvm-objdump, llvm-mc)" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    miss := g.NewLabel()
    g.LoadCell(Gpr.Rax, Trunc[i32](layout.LumenArgc))
    g.StoreCell(Trunc[i32](layout.LumenArgs + 8 * layout.LumenCellBytes), Gpr.R8)
    g.TestHigh(Gpr.Rax, Gpr.Rcx, word.HiInt32, miss)
    g.TestDouble(Gpr.Rax, Gpr.Rcx, miss)
    g.TestNumber(Gpr.Rdx, Gpr.R11, miss)
    g.UnboxInt32(Gpr.Rdx, Gpr.Rax, Gpr.Rcx, miss)
    g.UnboxDouble(Gpr.Rsi, Gpr.Rax, Gpr.Rcx, miss)
    g.BoxInt32(Gpr.Rcx, Gpr.Rax)
    g.BoxUnsafeDouble(Gpr.Rax, Gpr.Rcx, Gpr.Rdx)
    g.LoadConst(Gpr.Rax, 0x3FF0_0000_0000_0000)
    g.AddInt32(Gpr.Rax, Gpr.Rcx, miss)
    g.SubInt32(Gpr.R9, Gpr.Rax, miss)
    g.AddInt32Imm(Gpr.Rax, 5, miss)
    g.SubInt32Imm(Gpr.Rax, 1000, miss)
    g.MulInt32(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, miss)
    g.TestCellHigh(Trunc[i32](layout.LumenThis), word.HiObject, miss)
    g.StoreInt32Cell(Trunc[i32](layout.LumenArgs + 8 * layout.LumenCellBytes), Gpr.R9)
    g.Bind(miss)
    try Fin(mut g)
    code := Code(&g)
    lines := try Disasm(sys, code)
    got := lines else {
        return
    }
    m := At(&g, miss)
    jne := try BranchText(a, "jne", m)
    jae := try BranchText(a, "jae", m)
    jo := try BranchText(a, "jo", m)
    var want := List[str].New(a)
    for l in [
        "mov\trax, qword ptr [rbx + 0x18]", "mov\tqword ptr [rbx + 0x80], r8",
        "mov\trcx, rax", "shr\trcx, 0x20", "cmp\tecx, 0xfff90000", jne,
        "movabs\trcx, -0x7000000000000", "cmp\trax, rcx", jae,
        "movabs\tr11, -0x6000000000000", "cmp\trdx, r11", jae,
        "mov\trcx, rax", "shr\trcx, 0x20", "cmp\tecx, 0xfff90000", jne, "mov\tedx, eax",
        "movabs\trcx, -0x7000000000000", "cmp\trax, rcx", jae, "mov\trsi, rax",
        "movabs\trcx, -0x7000000000000", "lea\trcx, [rcx + rax]",
        "lea\trcx, [rax + rax]", "movabs\trdx, -0x20000000000000", "cmp\trcx, rdx",
        "movabs\trdx, -0x8000000000000", "cmova\trax, rdx",
        "movabs\trax, 0x3ff0000000000000",
        "add\teax, ecx", jo, "sub\tr9d, eax", jo, "add\teax, 0x5", jo, "sub\teax, 0x3e8", jo,
    ] {
        try want.Push(l)
    }
    // MulInt32's done label is the offset after its last branch: a rel8 jne over the 8 bytes of test and js.
    done := At(&g, Label(id: miss.id + 1))
    js := try BranchText(a, "js", m)
    for l in ["mov\tedx, eax", "or\tedx, ecx", "imul\teax, ecx", jo, "test\teax, eax", try BranchText(a, "jne", done), "test\tedx, edx", js] {
        try want.Push(l)
    }
    // The cell tag test and the boxed store, on the value word's high half (ValueHighHalf).
    for l in [
        "cmp\tdword ptr [rbx + 0x3c], 0xfffb0000", jne, "mov\tdword ptr [rbx + 0x80], r9d",
        "mov\tdword ptr [rbx + 0x84], 0xfff90000",
    ] {
        try want.Push(l)
    }
    Assert(code[done - 8 - 2] == 0x75 && code[done - 8 - 1] == 8)
    Assert(SameListing(sys, got.Items(), want.Items()))
    Assert(try McSame(sys, code, want.Items()))
}
