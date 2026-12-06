// Why: Provides the `llvm-objdump` disassembly test harness and sweeps all integer x86-64 forms against expected Intel syntax.
// What: `Objdump`, `RunLlvm`, `Disassemble`, `ObjdumpRequired`, `Instructions`, `Disagree`, and the full integer disassembly sweep test.
// How: Wraps emitted code in a minimal COFF object, invokes `llvm-objdump -d -M intel`, compares line-by-line against `tests_forms.mk`/`tests_text.mk`, and skips only when `llvm-objdump` is absent and `OCT_REQUIRE_LLVM_OBJDUMP` is unset.

import std.fs
import std.proc

// One harness run: the encoder every form goes into, the expected listing, and per form its first line and
// byte offset, to name the bytes of a line that differs. `swaps` lists, in order, the lines whose last two operands
// the listing swaps from the order the form was asked for (the VEX commutations, tests_vec_disasm.mk), so that
// llvm-mc can be given the listing as asked (Harness.Intent).
view struct Harness {
    code: Asm
    want: Listing
    form_line: List[int]
    form_off: List[int]
    swaps: List[int]
}

// Harness.Mark records where the next form starts.
Harness.Mark(mut self): OutOfMemory!void {
    try self.form_line.Push(self.want.lines)
    try self.form_off.Push(self.code.enc.Offset())
}

// SampleMems is every base with every sample displacement, and every index but rsp at every scale, over rotating
// bases and displacements (r12 and r13 included, as base and as index).
SampleMems(a: &Arena): OutOfMemory!List[Mem] from a {
    var ms := List[Mem].New(a)
    for b in 0..16 {
        for d in Disps {
            try ms.Push(Mem.Plus(RegAt(b), d))
        }
    }
    for i in 0..16 {
        if RegAt(i) == Gpr.Rsp {
            continue
        }
        for s in 0..4 {
            base := RegAt((i * 5 + s * 3) % 16)
            try ms.Push(Mem.Indexed(base, RegAt(i), Cast[Scale](Trunc[u8](s)), Disps[(i + s) % Disps.Len()]))
        }
    }
    return ms
}

// Harness.RR sweeps a register, register form over every pair of registers at every width it has.
Harness.RR(mut self, f: RRForm): OutOfMemory!void {
    for w in AllWidths {
        if !f.WidthOk(w) {
            continue
        }
        for i in 0..16 {
            for j in 0..16 {
                try self.Mark()
                f.Emit(mut self.code.enc, w, RegAt(i), RegAt(j))
                try f.Text(mut self.want, w, RegAt(i), RegAt(j))
            }
        }
    }
}

// Harness.RM sweeps a register, memory form: every register against one operand, then every sample operand.
Harness.RM(mut self, f: RMForm, ms: []Mem): OutOfMemory!void {
    for w in AllWidths {
        if !f.WidthOk(w) {
            continue
        }
        for k in 0..16 + ms.Len() {
            x := RegAt(k % 16)
            m := if k < 16 { ms[k * 7 % ms.Len()] } else { ms[k - 16] }
            try self.Mark()
            f.Emit(mut self.code.enc, w, x, m)
            try f.Text(mut self.want, w, x, &m)
        }
    }
}

// Harness.MR sweeps a memory, register form as RM does.
Harness.MR(mut self, f: MRForm, ms: []Mem): OutOfMemory!void {
    for w in AllWidths {
        if !f.WidthOk(w) {
            continue
        }
        for k in 0..16 + ms.Len() {
            x := RegAt(k % 16)
            m := if k < 16 { ms[k * 7 % ms.Len()] } else { ms[k - 16] }
            try self.Mark()
            f.Emit(mut self.code.enc, w, m, x)
            try f.Text(mut self.want, w, &m, x)
        }
    }
}

// Harness.I sweeps an immediate form over every register and a stride of the sample operands, with every sample
// immediate (or count) that fits the width.
Harness.I(mut self, f: IForm, ms: []Mem): OutOfMemory!void {
    for w in AllWidths {
        if !f.WidthOk(w) {
            continue
        }
        n := if f.TakesCount() { Counts.Len() } else { Imms.Len() }
        for v in 0..n {
            imm := if f.TakesCount() { i32(Counts[v]) } else { Imms[v] }
            if !f.TakesCount() && !FitsImm(w, imm) {
                continue
            }
            for i in 0..16 {
                try self.Mark()
                f.EmitR(mut self.code.enc, w, RegAt(i), imm)
                try f.TextR(mut self.want, w, RegAt(i), imm)
                m := ms[(v * 16 + i) * 5 % ms.Len()]
                try self.Mark()
                f.EmitM(mut self.code.enc, w, m, imm)
                try f.TextM(mut self.want, w, &m, imm)
            }
        }
    }
}

// Harness.One sweeps a one-operand form over every register and every sample operand.
Harness.One(mut self, f: OneForm, ms: []Mem): OutOfMemory!void {
    for w in AllWidths {
        if f.WidthOk(w, false) {
            for i in 0..16 {
                try self.Mark()
                f.EmitR(mut self.code, w, RegAt(i))
                try f.TextR(mut self.want, w, RegAt(i))
            }
        }
        if f.WidthOk(w, true) {
            for k in 0..ms.Len() {
                try self.Mark()
                f.EmitM(mut self.code, w, ms[k])
                try f.TextM(mut self.want, w, &ms[k])
            }
        }
    }
}

// The 64-bit constants of MovImm64 and MovAbs: each of MovImm64's three forms and their edges.
const Imm64s: [10]i64 = [0, 1, 0xFFFF_FFFF, 0x1_0000_0000, -1, -0x8000_0000, -0x8000_0001, 0x7FFF_FFFF_FFFF_FFFF, -0x7FFF_FFFF_FFFF_FFFF - 1, 0x1122_3344_5566_7788]

// What llvm-objdump prints for the nop of each length 1..9 (Enc.Nop).
const NopTexts: [9]str = ["nop", "nop", "nop\tdword ptr [rax]", "nop\tdword ptr [rax]", "nop\tdword ptr [rax + rax]", "nop\tword ptr [rax + rax]", "nop\tdword ptr [rax]", "nop\tdword ptr [rax + rax]", "nop\tword ptr [rax + rax]"]

// Harness.Fixed emits the forms with no operand sweep: the no-operand forms, the nops, push of an immediate and the
// 64-bit constant moves.
Harness.Fixed(mut self): OutOfMemory!void {
    try self.Mark()
    self.code.enc.Ret()
    try self.want.Line("ret")
    try self.Mark()
    self.code.enc.Int3()
    try self.want.Line("int3")
    try self.Mark()
    self.code.enc.Ud2()
    try self.want.Line("ud2")
    try self.Mark()
    self.code.enc.Pause()
    try self.want.Line("pause")
    try self.Mark()
    self.code.enc.Mfence()
    try self.want.Line("mfence")
    try self.Mark()
    self.code.enc.Lfence()
    try self.want.Line("lfence")
    try self.Mark()
    self.code.enc.Endbr64()
    try self.want.Line("endbr64")
    try self.Mark()
    self.code.enc.Cdq()
    try self.want.Line("cdq")
    try self.Mark()
    self.code.enc.Cqo()
    try self.want.Line("cqo")
    for n in 1..NopTexts.Len() + 1 {
        try self.Mark()
        self.code.enc.Nop(n)
        try self.want.Line(NopTexts[n - 1])
    }
    for imm in Imms {
        try self.Mark()
        self.code.enc.PushI(imm)
        try self.want.Mn("push")
        try self.want.Imm(i64(imm))
        try self.want.End()
    }
    try self.Moves64()
}

// Harness.Moves64 emits MovImm64 and MovAbs of every sample constant into every register.
Harness.Moves64(mut self): OutOfMemory!void {
    for v in Imm64s {
        for i in 0..16 {
            r := RegAt(i)
            try self.Mark()
            self.code.enc.MovImm64(r, v)
            if v >= 0 && v <= 0xFFFF_FFFF {
                try self.want.Mn("mov")
                try self.want.Reg(Width.W32, r)
            } else if v >= -0x8000_0000 && v < 0 {
                try self.want.Mn("mov")
                try self.want.Reg(Width.W64, r)
            } else {
                try self.want.Mn("movabs")
                try self.want.Reg(Width.W64, r)
            }
            try self.want.Imm(v)
            try self.want.End()
            try self.Mark()
            self.code.enc.MovAbs(r, v)
            try self.want.Mn("movabs")
            try self.want.Reg(Width.W64, r)
            try self.want.Imm(v)
            try self.want.End()
        }
    }
}

// Harness.All emits the fixed forms and every form of every table over the sample operands ms.
Harness.All(mut self, fs: &Forms, ms: []Mem): OutOfMemory!void {
    try self.Fixed()
    for f in fs.rr.Items() {
        try self.RR(f)
    }
    for f in fs.rm.Items() {
        try self.RM(f, ms)
    }
    for f in fs.mr.Items() {
        try self.MR(f, ms)
    }
    for f in fs.imm.Items() {
        try self.I(f, ms)
    }
    for f in fs.one.Items() {
        try self.One(f, ms)
    }
}

// PutLe appends v as n little-endian bytes, zeros past its eighth.
PutLe(out: mut List[u8], v: u64, n: int): OutOfMemory!void {
    for i in 0..n {
        try out.Push(if i < 8 { Trunc[u8](v >> Cast[u64](i * 8)) } else { 0 })
    }
}

// CoffObject wraps code as the .text of a COFF x86-64 object with no symbols (Microsoft PE/COFF specification,
// sections 3.3 and 4): llvm-objdump reads it on every host.
CoffObject(a: &Arena, code: []u8): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    // File header: machine AMD64, one section, no timestamp, no symbols, no optional header, no flags.
    try PutLe(mut out, 0x8664, 2)
    try PutLe(mut out, 1, 2)
    try PutLe(mut out, 0, 12)
    try PutLe(mut out, 0, 4)
    // Section header: ".text", sizes, the raw data right after the 60 bytes of headers, and the flags code,
    // 16-byte aligned, execute and read (0x60500020).
    for b in b".text\x00\x00\x00" {
        try out.Push(b)
    }
    try PutLe(mut out, 0, 8)
    try PutLe(mut out, Cast[u64](code.Len()), 4)
    try PutLe(mut out, 60, 4)
    try PutLe(mut out, 0, 12)
    try PutLe(mut out, 0x6050_0020, 4)
    for b in code {
        try out.Push(b)
    }
    return out.Done()[..]
}

// Missing is true when e says the program is not there: the one failure that skips the harness.
Missing(e: proc.Error): bool {
    return match e {
        proc.NotFound { true }
        _ { false }
    }
}

/// What RunLlvm found: no such tool (`found` false), one that failed (`text` empty), or its output. The disassembly
/// harness's one home: `masm_x64`'s tests and `oct_jit.masm`'s use it.
export struct Objdump {
    /// False when no such tool exists.
    export found: bool
    /// Its output; empty when it failed to run or exited non-zero, which fails the test.
    export text: str
}

// RunObjdump disassembles the object at path with llvm-objdump (RunLlvm); with `addrs`, each line keeps its address
// (the fuzz replay's listing, tests_fuzzdis.mk).
RunObjdump(sys: &System, path: str, addrs: bool): Objdump from sys {
    with := ["-d", "-M", "intel", "--no-show-raw-insn", path]
    without := ["-d", "-M", "intel", "--no-show-raw-insn", "--no-leading-addr", path]
    return RunLlvm(sys, "llvm-objdump", if addrs { with[..] } else { without[..] }, b"")
}

// The most flags RunLlvm passes.
const MaxFlags: int = 8

/// RunLlvm runs the first LLVM tool named `tool` that exists, MK_LLVM's then PATH's, with flags and input on its
/// standard input. One that exists but fails to run or exits non-zero is found with no text, and the test fails on it,
/// so a broken object or argument is never taken for a missing tool (the harness would pass with nothing compared);
/// so are more than MaxFlags flags.
export RunLlvm(sys: &System, tool: str, flags: []str, input: []u8): Objdump from sys {
    if flags.Len() > MaxFlags {
        return Objdump(found: true, text: "")
    }
    a := sys.arena
    dir := sys.Env("MK_LLVM") else { "" }
    var cands := [
        a.Fmt("{d}/{t}.exe", (d: dir, t: tool)) else { "" },
        a.Fmt("{d}/{t}", (d: dir, t: tool)) else { "" },
        tool,
    ]
    for c in cands {
        if c.Len() == 0 || (dir.Len() == 0 && c != tool) {
            continue
        }
        var args: [MaxFlags + 1]str = [""; MaxFlags + 1]
        args[0] = c
        for i in 0..flags.Len() {
            args[i + 1] = flags[i]
        }
        res := proc.Run(a, sys.io, args[0..flags.Len() + 1], input, 1 << 28) else e {
            if Missing(e) {
                continue
            }
            sys.PrintErr("masm_x64 disasm: {c} exists but could not run\n", (c: c)) else {}
            return Objdump(found: true, text: "")
        }
        if res.code != 0 {
            msg := str.From(res.stderr) else { "" }
            sys.PrintErr("masm_x64 disasm: {c} exited {k}: {msg}\n", (c: c, k: res.code, msg: msg)) else {}
            return Objdump(found: true, text: "")
        }
        text := str.From(res.stdout) else { "" }
        return Objdump(found: true, text: text)
    }
    return Objdump(found: false, text: "")
}

/// Disassemble writes code as a COFF object's .text into a temporary file and runs RunObjdump on it.
export Disassemble(sys: &System, code: []u8, addrs: bool): OutOfMemory!Objdump from sys {
    a := sys.arena
    obj := try CoffObject(a, code)
    // A temporary file that cannot be made fails the test, as a failing llvm-objdump does.
    dir := fs.TempDir(a, sys.io) else {
        return Objdump(found: true, text: "")
    }
    (file, path) := fs.CreateTemp(a, sys.io, dir, "oct_masm_x64_") else {
        return Objdump(found: true, text: "")
    }
    var f := file
    var written := true
    f.WriteAll(sys.io, obj) else { written = false }
    f.Abandon()
    if !written {
        sys.PrintErr("masm_x64 disasm: could not write {p}\n", (p: path)) else {}
        return Objdump(found: true, text: "")
    }
    out := RunObjdump(sys, path, addrs)
    fs.Remove(sys.io, path) else {}
    return out
}

/// ObjdumpRequired is true when the environment says llvm-objdump must be present (OCT_REQUIRE_LLVM_OBJDUMP=1, which
/// the quick gate sets on a machine that has it), so that a harness that would skip fails instead: `mk test` shows no
/// passing test's output, so a SKIPPED line would go unseen.
export ObjdumpRequired(sys: &System): bool {
    v := sys.Env("OCT_REQUIRE_LLVM_OBJDUMP") else { "" }
    return v == "1"
}

/// Instructions returns the instruction lines of llvm-objdump's listing: those after `<.text>:`, without their
/// leading spaces and tab and any trailing CR.
export Instructions(a: &Arena, out: str into a): OutOfMemory!List[str] from a {
    var lines := List[str].New(a)
    var in_text := false
    var pos := 0
    bs := out.AsBytes()
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != 10 {
            end += 1
        }
        var lo := pos
        var hi := end
        pos = end + 1
        for lo < hi && (bs[lo] == 32 || bs[lo] == 9) {
            lo += 1
        }
        for hi > lo && (bs[hi - 1] == 13 || bs[hi - 1] == 32) {
            hi -= 1
        }
        line := out[lo..hi]
        if !in_text {
            in_text = line.EndsWith("<.text>:")
            continue
        }
        if line.Len() > 0 {
            try lines.Push(line)
        }
    }
    return lines
}

// Harness.FormOf is the index of the form whose instruction the expected line `ln` belongs to.
Harness.FormOf(&self, ln: int): int {
    fl := self.form_line.Items()
    var lo := 0
    var hi := fl.Len()
    for hi - lo > 1 {
        mid := (lo + hi) / 2
        if fl[mid] <= ln {
            lo = mid
        } else {
            hi = mid
        }
    }
    return lo
}

// Harness.Compare prints every line that differs from the expected one (up to 20), with its form's bytes, and
// returns how many differ.
Harness.Compare(&self, sys: &System, got: []str): OutOfMemory!int {
    a := sys.arena
    want_text := str.From(self.want.text.Items()) else { "" }
    want := try Instructions(a, try a.Fmt("<.text>:\n{w}", (w: want_text)))
    var bad := 0
    n := if want.Len() > got.Len() { want.Len() } else { got.Len() }
    for i in 0..n {
        wl := if i < want.Len() { want.Items()[i] } else { "<none>" }
        gl := if i < got.Len() { got[i] } else { "<none>" }
        if wl == gl {
            continue
        }
        bad += 1
        if bad <= 20 {
            k := self.FormOf(i)
            lo := self.form_off.Items()[k]
            hi := if k + 1 < self.form_off.Len() { self.form_off.Items()[k + 1] } else { self.code.enc.Offset() }
            var hex := NewListing(a)
            for b in self.code.enc.Bytes()[lo..hi] {
                try hex.Hex(i64(b))
                try hex.Str(" ")
            }
            hx := str.From(hex.text.Items()) else { "" }
            sys.PrintErr("masm_x64 disasm line {i}: want `{wl}`, llvm-objdump `{gl}`, bytes {hx}\n", (i, wl, gl, hx)) else {}
        }
    }
    if want.Len() != got.Len() {
        sys.PrintErr("masm_x64 disasm: {w} lines expected, {g} disassembled\n", (w: want.Len(), g: got.Len())) else {}
    }
    return bad
}

test "masm_x64 3.12: every integer form disassembles to its intended instruction (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var h := Harness(
        code: Asm.New(a),
        want: NewListing(a),
        form_line: List[int].New(a),
        form_off: List[int].New(a),
        swaps: List[int].New(a),
    )
    mems := try SampleMems(a)
    forms := try AllForms(a)
    try h.All(&forms, mems.Items())
    Assert(h.code.enc.Failure() == Fault.None)
    out := try Disassemble(sys, h.code.enc.Bytes(), false)
    if !out.found {
        // Fails where the environment requires llvm-objdump; skips only where none exists.
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 disasm harness: SKIPPED: no llvm-objdump in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return
    }
    Assert(out.text.Len() > 0)
    got := try Instructions(a, out.text)
    bad := try h.Compare(sys, got.Items())
    sys.Print("masm_x64 disasm harness: {n} instructions compared, {b} differ\n", (n: h.want.lines, b: bad)) else {}
    Assert(bad == 0)
}
