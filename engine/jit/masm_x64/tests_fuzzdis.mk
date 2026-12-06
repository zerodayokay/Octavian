// Why: Replays the saved `masm` fuzz corpus and synthetic jump-table/pool sequences through `llvm-objdump`.
// What: Corpus disassembly test and jump-table/pool disassembly verification test.
// How: Reconstructs each fuzz program's expected Intel listing with exact offsets and branch targets, then verifies line-for-line agreement against `llvm-objdump`.

import std.fs

// The corpus directory, from the package root (where `mk test` runs a test) or from the workspace root.
const CorpusDirs: [2]str = ["testdata/fuzz/masm", "engine/jit/testdata/fuzz/masm"]

// Listing.Loc starts a line with an instruction's address in the form Normal writes.
Listing.Loc(mut self, at: int): OutOfMemory!void {
    try self.Hex(i64(at))
    try self.Str("\t")
}

// Listing.Any starts a line whose address the comparison does not check.
Listing.Any(mut self): OutOfMemory!void {
    try self.Str("*\t")
}

// Listing.Rip appends the RIP-relative operand `[rip + d]`, with its size keyword when size is not empty.
Listing.Rip(mut self, size: str, d: int): OutOfMemory!void {
    try self.Sep()
    try self.Str(size)
    // llvm-objdump prints a zero displacement as `[rip]`.
    if d == 0 {
        try self.Str("[rip]")
        return
    }
    try self.Str(if d < 0 { "[rip - " } else { "[rip + " })
    try self.Hex(if d < 0 { 0 - i64(d) } else { i64(d) })
    try self.Str("]")
}

// Listing.Target appends a comment naming the absolute target, then ends the line.
Listing.Target(mut self, target: int): OutOfMemory!void {
    try self.Str(" # ")
    try self.Hex(i64(target))
    try self.End()
}

// Listing.Nops appends the lines of n bytes of padding from at: 9-byte nops, then one of the rest (Enc.Nop).
Listing.Nops(mut self, at: int, n: int): OutOfMemory!void {
    var k := 0
    for k < n {
        m := if n - k > MaxNop { MaxNop } else { n - k }
        try self.Loc(at + k)
        try self.Line(NopTexts[m - 1])
        k += m
    }
}

// Listing.Branch appends `mn 0x<target>` at at.
Listing.Branch(mut self, at: int, mn: str, cc: str, target: int): OutOfMemory!void {
    try self.Loc(at)
    try self.Str(mn)
    try self.Mn(cc)
    try self.Imm(i64(target))
    try self.End()
}

// Prog.Expect appends the listing the program's code means, step by step, then the final ret.
Prog.Expect(&self, l: mut Listing): OutOfMemory!void {
    for i in 0..self.steps.Len() {
        st := self.steps.Items()[i]
        try self.ExpectStep(l, &st, self.At(st.at), self.Next(i))
    }
    try l.Loc(self.At(self.end))
    try l.Line("ret")
}

// Prog.ExpectStep appends step st's lines; it lies at [start, next).
Prog.ExpectStep(&self, l: mut Listing, st: &Step, start: int, next: int): OutOfMemory!void {
    t := self.At(st.l)
    match st.op {
        .Bind {}
        .JmpRelax | .Jmp { try l.Branch(start, "jmp", "", t) }
        .JccRelax | .Jcc { try l.Branch(start, "j", CondNames[Cast[int](u8(st.cc))], t) }
        .Short {
            try l.Branch(start, "jmp", "", t)
            try l.Nops(start + 2, st.n)
        }
        .Align | .Pad { try l.Nops(start, next - start) }
        .Lea {
            try l.Loc(start)
            try l.Mn("lea")
            try l.Reg(Width.W64, LeaReg(st.n))
            try l.Rip("", t - (start + 7))
            try l.Target(t)
        }
        .Load {
            try l.Loc(start)
            try l.Mn("mov")
            try l.Reg(Width.W64, Gpr.Rdx)
            try l.Rip("qword ptr ", t - (start + 7))
            try l.Target(t)
        }
        .Switch { try self.ExpectSwitch(l, st, start) }
        .CmpRip {
            try l.Loc(start)
            try l.Mn("cmp")
            end := start + 10 - 2 * st.n
            try l.Rip(if st.n == 0 { "dword ptr " } else { "qword ptr " }, t - end)
            try l.Imm(if st.n == 0 { i64(CmpImm32) } else { 1 })
            try l.Target(t)
        }
        .Ret {
            try l.Loc(start)
            try l.Line("ret")
        }
    }
}

// Prog.ExpectSwitch appends a Switch's six instructions; only the first's address is checked, the
// jae's size being the layout's choice.
Prog.ExpectSwitch(&self, l: mut Listing, st: &Step, start: int): OutOfMemory!void {
    table := self.At(st.table)
    lea_end := start + 4 + SwitchJae(self.e.Bytes(), start + 4) + 7
    try l.Loc(start)
    try l.Mn("cmp")
    try l.Reg(Width.W64, Gpr.Rax)
    try l.Imm(i64(st.k))
    try l.End()
    try l.Any()
    try l.Mn("jae")
    try l.Imm(i64(self.At(st.l)))
    try l.End()
    try l.Any()
    try l.Mn("lea")
    try l.Reg(Width.W64, Gpr.Rcx)
    try l.Rip("", table - lea_end)
    try l.Target(table)
    try l.Any()
    try l.Line("movsxd\trdx, dword ptr [rcx + 4*rax]")
    try l.Any()
    try l.Line("add\trdx, rcx")
    try l.Any()
    try l.Line("jmp\trdx")
}

// Normal appends llvm-objdump's line ln, with its address, in the comparison's form: `0x<addr>\t<instruction>`,
// without the `<.text+..>` symbol names and with a single space before a `#` comment.
Normal(l: mut Listing, ln: str): OutOfMemory!void {
    b := ln.AsBytes()
    var i := 0
    for i < b.Len() && b[i] != 58 {
        i += 1
    }
    try l.Str("0x")
    try l.Str(ln[0..i])
    try l.Str("\t")
    i += 1
    for i < b.Len() && (b[i] == 32 || b[i] == 9) {
        i += 1
    }
    var spaces := 0
    for i < b.Len() {
        c := b[i]
        if c == 32 && i + 1 < b.Len() && b[i + 1] == 60 {
            for i < b.Len() && b[i] != 62 {
                i += 1
            }
            i += 1
            continue
        }
        if c == 32 {
            spaces += 1
            i += 1
            continue
        }
        keep := if c == 35 && spaces > 0 { 1 } else { spaces }
        for _ in 0..keep {
            try l.text.Push(32)
        }
        spaces = 0
        try l.text.Push(c)
        i += 1
    }
    try l.End()
}

// SameLine is true when the normalized line got is the expected line want; a want of `*\t<text>` matches any
// address.
SameLine(want: str, got: str): bool {
    if !want.StartsWith("*\t") {
        return want == got
    }
    gb := got.AsBytes()
    var i := 0
    for i < gb.Len() && gb[i] != 9 {
        i += 1
    }
    return want[1..want.Len()] == got[i..got.Len()]
}

// Lines splits text at its newlines, each line copied into a.
Lines(a: &Arena, text: []u8): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    s := str.From(text) else { "" }
    var lo := 0
    sb := s.AsBytes()
    for i in 0..sb.Len() {
        if sb[i] == 10 {
            try out.Push(try a.Fmt("{x}", (x: s[lo..i])))
            lo = i + 1
        }
    }
    return out
}

// Disagree compares the listing want with llvm-objdump's listing of code (addresses kept), printing up to 10 lines
// that differ, and returns how many do; -1 when llvm-objdump is absent (the caller skips or fails), -2 when it failed.
Disagree(sys: &System, name: str, code: []u8, want: &Listing): OutOfMemory!int {
    a := sys.arena
    out := try Disassemble(sys, code, true)
    if !out.found {
        return -1
    }
    if out.text.Len() == 0 {
        return -2
    }
    raw := try Instructions(a, out.text)
    var norm := NewListing(a)
    for ln in raw.Items() {
        try Normal(mut norm, ln)
    }
    got := try Lines(a, norm.text.Items())
    exp := try Lines(a, want.text.Items())
    var bad := 0
    n := if exp.Len() > got.Len() { exp.Len() } else { got.Len() }
    for i in 0..n {
        wl := if i < exp.Len() { exp.Items()[i] } else { "<none>" }
        gl := if i < got.Len() { got.Items()[i] } else { "<none>" }
        if SameLine(wl, gl) {
            continue
        }
        bad += 1
        if bad <= 10 {
            sys.PrintErr("masm_x64 {name} line {i}: want `{wl}`, llvm-objdump `{gl}`\n", (name, i, wl, gl)) else {}
        }
    }
    return bad
}

// CorpusDir is the first corpus directory that exists.
CorpusDir(sys: &System): ?str {
    for d in CorpusDirs {
        dir := fs.Dir.Open(sys.io, d) else {
            continue
        }
        dir.Close()
        return some(d)
    }
    return none
}

// Replay builds data as the fuzz target does, requires its own checks to pass, and compares its code's disassembly
// with the listing the program means: Disagree's count, -1 when llvm-objdump is absent, -3 when the checks fail.
Replay(sys: &System, name: str, data: []u8): OutOfMemory!int {
    a := sys.arena
    prog := try Build(a, data)
    if !prog.Check() {
        sys.PrintErr("masm_x64 corpus: {n} fails the fuzz target's own checks\n", (n: name)) else {}
        return -3
    }
    var want := NewListing(a)
    try prog.Expect(mut want)
    return try Disagree(sys, name, prog.e.Bytes()[0..prog.e.CodeLen()], &want)
}

// The pseudo-random programs the replay adds to the saved corpus, each as long as an input can be (MaxSteps steps),
// so that llvm-objdump sees the layouts the mutation loop reaches and its self-decoding oracle cannot judge: an
// encoder and a decoder that agree on a wrong encoding.
const ReplayRandom: int = 16

// RandomProgram fills data from xorshift64 state seed (Marsaglia 2003): fixed inputs, the same on every run.
RandomProgram(data: mut []u8, seed: u64) {
    var x := seed
    for i in 0..data.Len() {
        x ^= x << 13
        x ^= x >> 7
        x ^= x << 17
        data[i] = Trunc[u8](x >> 32)
    }
}

test "masm_x64 3.12 L4-46: the masm corpus disassembles instruction by instruction as built (llvm-objdump)" (sys: &System) {
    a := sys.arena
    path := CorpusDir(sys) else {
        sys.PrintErr("masm_x64 corpus: no testdata/fuzz/masm\n") else {}
        Assert(false)
        return
    }
    var dir := fs.Dir.Open(sys.io, path) else {
        Assert(false)
        return
    }
    defer dir.Close()
    var files := 0
    var bad := 0
    var skipped := false
    for {
        ent := dir.Next(a, sys.io) else {
            break
        }
        e := ent else {
            break
        }
        name := e.name.Str() else { "" }
        if e.is_dir || name.EndsWith(".report") {
            continue
        }
        p := try a.Fmt("{d}/{n}", (d: path, n: name))
        data := fs.ReadBytes(a, sys.io, p) else {
            bad += 1
            continue
        }
        k := try Replay(sys, name, data)
        files += 1
        if k == -1 {
            skipped = true
        } else if k != 0 {
            bad += 1
        }
    }
    var data: [1 + 3 * MaxSteps]u8 = [0; 1 + 3 * MaxSteps]
    for i in 0..ReplayRandom {
        RandomProgram(mut data[..], 0x9E37_79B9_7F4A_7C15 *% Cast[u64](i + 1))
        k := try Replay(sys, try a.Fmt("random_{i}", (i: i)), data[..])
        files += 1
        if k == -1 {
            skipped = true
        } else if k != 0 {
            bad += 1
        }
    }
    if skipped {
        // Fails where the environment requires llvm-objdump; skips only where none exists.
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 corpus disasm: SKIPPED: no llvm-objdump (L-113)\n") else {}
    }
    sys.Print("masm_x64 corpus disasm: {f} inputs, {b} disagree\n", (f: files, b: bad)) else {}
    Assert(files > ReplayRandom && bad == 0)
}

test "masm_x64 3.6: a jump table's bounds check and dispatch and the pool references disassemble as meant (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    t0 := e.NewLabel()
    t1 := e.NewLabel()
    dflt := e.NewLabel()
    c := e.Const64(0x4009_21FB_5444_2D18)
    ts := [t0, t1]
    _ = e.Switch(Gpr.R8, Gpr.R10, Gpr.R11, ts[..], dflt)
    e.Bind(t0)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(c))
    e.Bind(t1)
    e.AluMI(AluOp.Cmp, Width.W64, Mem.Rip(c), 0x100)
    e.Bind(dflt)
    e.Ret()
    Assert(Fin(mut e))
    // The code is 46 bytes, so the pool is at 64 and the table, after the constant, at 72.
    want := "0x0\tcmp\tr8, 0x2\n0x4\tjae\t0x2d\n0xa\tlea\tr10, [rip + 0x37] # 0x48\n0x11\tmovsxd\tr11, dword ptr [r10 + 4*r8]\n0x15\tadd\tr11, r10\n0x18\tjmp\tr11\n0x1b\tmov\trax, qword ptr [rip + 0x1e] # 0x40\n0x22\tcmp\tqword ptr [rip + 0x13], 0x100 # 0x40\n0x2d\tret\n"
    var l := NewListing(a)
    try l.Str(want)
    k := try Disagree(sys, "dispatch", e.Bytes()[0..e.CodeLen()], &l)
    if k == -1 {
        Assert(!ObjdumpRequired(sys))
        return
    }
    Assert(k == 0 && e.CodeLen() == 46)
    Assert(Le32At(e.Bytes(), 72) == 0x1B - 72 && Le32At(e.Bytes(), 76) == 0x22 - 72 && Le64At(e.Bytes(), 64) == 0x4009_21FB_5444_2D18)
}
