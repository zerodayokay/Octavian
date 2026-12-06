// Why: Verifies RIP-relative displacement calculation across every memory-accepting integer, vector, and BMI form via `llvm-objdump`.
// What: `Harness.RipSweep` and the full RIP-relative disassembly test.
// How: Emits every memory form in `tests_forms.mk` and `tests_vec_*.mk` with `Mem.Rip(target)` and checks that every `# 0x...` target reported by `llvm-objdump` equals the target label's final offset.

import oct_platform.cpu

// Harness.RipSweep emits every form of the integer tables and of the vector sweep with ms as their memory operands.
Harness.RipSweep(mut self, fs: &Forms, ms: []Mem): OutOfMemory!void {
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
    try self.AllVec(ms)
}

// MemOperands is how many memory operands the expected listing names: the sweep's base-less operand prints as `[]`
// there (Listing.Addr), one to a line.
MemOperands(text: []u8): int {
    var n := 0
    for i in 1..text.Len() {
        if text[i - 1] == 91 && text[i] == 93 {
            n += 1
        }
    }
    return n
}

// The most hex digits of an address RipTarget reads; more is no address of the code and reads as none.
const MaxAddrDigits: int = 12

// RipTarget is the address llvm-objdump names in the `# 0x..` comment of s, or -1 when s has none.
RipTarget(s: str): int {
    k := s.Find("# 0x") else {
        return -1
    }
    var v := 0
    var i := k + 4
    b := s.AsBytes()
    for i < b.Len() && HexVal(b[i]) >= 0 {
        if i - (k + 4) == MaxAddrDigits {
            return -1
        }
        v = v * 16 + HexVal(b[i])
        i += 1
    }
    return if i == k + 4 { -1 } else { v }
}

// IsComment is true for a line of llvm-objdump's listing that only continues the instruction before it: a target
// comment printed under a shuffle's own comment.
IsComment(line: str): bool {
    return line.StartsWith("#")
}

test "masm_x64 3.3: every memory form's RIP operand reaches its target from the end of its instruction (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var h := Harness(
        code: Asm.NewFor(a, cpu.FeatureSet.V3),
        want: NewListing(a),
        form_line: List[int].New(a),
        form_off: List[int].New(a),
        swaps: List[int].New(a),
    )
    target := h.code.enc.NewLabel()
    rip := [Mem.Rip(target)]
    forms := try AllForms(a)
    try h.RipSweep(&forms, rip[..])
    h.code.enc.Bind(target)
    h.code.enc.Ret()
    Assert(Fin(mut h.code.enc))
    t := Off(&h.code.enc, target)
    out := try Disassemble(sys, h.code.enc.Bytes(), true)
    if !out.found {
        // Fails where the environment requires llvm-objdump; skips only where none exists.
        Assert(!ObjdumpRequired(sys))
        sys.Print("masm_x64 rip sweep: SKIPPED: no llvm-objdump in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return
    }
    Assert(out.text.Len() > 0)
    lines := try Instructions(a, out.text)
    ls := lines.Items()
    var instrs := 0
    var rips := 0
    var bad := 0
    for i in 0..ls.Len() {
        if IsComment(ls[i]) {
            continue
        }
        instrs += 1
        if ls[i].Find("[rip").IsNone() {
            continue
        }
        rips += 1
        // The target comment ends the line, or the next one under a shuffle's comment.
        got := if i + 1 < ls.Len() && IsComment(ls[i + 1]) { RipTarget(ls[i + 1]) } else { RipTarget(ls[i]) }
        if got != t {
            bad += 1
            if bad <= 10 {
                sys.PrintErr("masm_x64 rip sweep: `{l}` reaches {g}, not the label at {t}\n", (l: ls[i], g: got, t: t)) else {}
            }
        }
    }
    sys.Print("masm_x64 rip sweep: {r} RIP operands of {n} instructions, {b} wrong\n", (r: rips, n: instrs, b: bad)) else {}
    // As many instructions as the listing has lines (and the ret), and one RIP operand for each memory operand.
    Assert(bad == 0 && instrs == h.want.lines + 1 && rips == MemOperands(h.want.text.Items()) && rips > 1000)
}
