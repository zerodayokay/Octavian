// Why: Provides the shared disassembly (`llvm-objdump`), shortest-encoding (`llvm-mc`), and register-level x86-64 emulation (`Cpu`) harness used across `oct_jit.masm` tests.
// What: `HarnessError`, `Step`, `Failed`, `Disasm`, `SameListing`, `McWalk`, `McSame`, `Halt`, `Cpu`, `Fin`, `Code`, `Run`, `Reg`, `Glint.Marked`, `HexStr`, `BranchText`, `At`, and `HasBytes`.
// How: Invokes `masm_x64` disassembly/assembly tools (respecting `OCT_REQUIRE_LLVM_OBJDUMP`) and interprets the register-only x86-64 subset in safe Mk.

import masm_x64

// Why a harness step failed; a test that meets one fails with it.
error HarnessError(step: Step)

// The harness steps that can fail.
enum Step: u8 {
    Objdump
    Emitter
}

// What a harness step can fail with.
type Failed = OutOfMemory | HarnessError

// Disasm disassembles code with llvm-objdump: its instruction lines, or none, with a printed
// SKIPPED line, where no llvm-objdump exists; under OCT_REQUIRE_LLVM_OBJDUMP=1 that skip fails the test.
Disasm(sys: &System, code: []u8): Failed!?List[str] from sys {
    a := sys.arena
    out := try masm_x64.Disassemble(sys, code, false)
    if !out.found {
        if masm_x64.ObjdumpRequired(sys) {
            fail HarnessError(step: Step.Objdump)
        }
        sys.Print("masm disasm: SKIPPED: no llvm-objdump in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return none
    }
    if out.text.Len() == 0 {
        fail HarnessError(step: Step.Objdump)
    }
    return some(try masm_x64.Instructions(a, out.text))
}

// SameListing is true when got equals want line for line, printing each line that differs.
SameListing(sys: &System, got: []str, want: []str): bool {
    var ok := got.Len() == want.Len()
    n := if got.Len() > want.Len() { got.Len() } else { want.Len() }
    for i in 0..n {
        wl := if i < want.Len() { want[i] } else { "<none>" }
        gl := if i < got.Len() { got[i] } else { "<none>" }
        if wl != gl {
            ok = false
            sys.PrintErr("masm disasm line {i}: want `{wl}`, llvm-objdump `{gl}`\n", (i, wl, gl)) else {}
        }
    }
    return ok
}

// IsBranch is true for a listing line that is a relative branch (`j..`), whose form is the encoder's choice of
// reach, not llvm-mc's.
IsBranch(line: str): bool {
    return line.StartsWith("j")
}

// BranchLen is the length of the relative branch at code[at]: 2 (EB, 70+cc rel8), 5 (E9 rel32) or 6 (0F 80+cc).
BranchLen(code: []u8, at: int): int {
    return if code[at] == 0x0F { 6 } else if code[at] == 0xE9 { 5 } else { 2 }
}

// McSource is want as llvm-mc's input: Intel syntax, every line but the branches.
McSource(a: &Arena, want: []str): OutOfMemory![]u8 from a {
    var src := List[u8].New(a)
    for b in ".intel_syntax noprefix\n".AsBytes() {
        try src.Push(b)
    }
    for l in want {
        if !IsBranch(l) {
            for b in l.AsBytes() {
                try src.Push(b)
            }
            try src.Push(10)
        }
    }
    return src.Done()[..]
}

// McWalk is the shortest-encoding check over code, whose listing is want: llvm-mc assembles
// every line of want but the branches, and walking code in want's order, each such instruction's bytes must equal
// llvm-mc's encoding of it (a branch is stepped over by its length). It returns how many lines differ, printing each;
// -1 when no llvm-mc exists (the caller skips, or fails where OCT_REQUIRE_LLVM_OBJDUMP=1).
McWalk(sys: &System, code: []u8, want: []str): OutOfMemory!int {
    a := sys.arena
    out := masm_x64.RunLlvm(sys, "llvm-mc", masm_x64.McFlags[..], try McSource(a, want))
    if !out.found {
        return -1
    }
    var ends := List[int].New(a)
    mc := try masm_x64.McEncodings(a, out.text, mut ends)
    var at := 0
    var k := 0
    var bad := 0
    for l in want {
        if at >= code.Len() || (!IsBranch(l) && k >= ends.Len()) {
            sys.PrintErr("masm llvm-mc: the code or llvm-mc's output ends before `{l}`\n", (l)) else {}
            return bad + 1
        }
        if IsBranch(l) {
            at += BranchLen(code, at)
            continue
        }
        lo := if k > 0 { ends.Items()[k - 1] } else { 0 }
        hi := ends.Items()[k]
        k += 1
        if !HasBytes(code, at, mc.Items()[lo..hi]) {
            bad += 1
            sys.PrintErr("masm llvm-mc: `{l}` at {at} is not llvm-mc's encoding\n", (l, at)) else {}
        }
        at += hi - lo
    }
    if at != code.Len() {
        sys.PrintErr("masm llvm-mc: the listing covers {at} of {n} bytes\n", (at, n: code.Len())) else {}
        return bad + 1
    }
    return bad
}

// McSame is true when McWalk finds every non-branch instruction of code llvm-mc's own encoding; with no llvm-mc,
// true where the environment allows a skip.
McSame(sys: &System, code: []u8, want: []str): OutOfMemory!bool {
    bad := try McWalk(sys, code, want)
    if bad < 0 {
        sys.Print("masm llvm-mc check: SKIPPED: no llvm-mc (L-113)\n") else {}
        return !masm_x64.ObjdumpRequired(sys)
    }
    return bad == 0
}

// Why the emulator stopped.
enum Halt: u8 {
    // It ran off the end of the code.
    End
    // It reached `ud2` (the test's fall-through marker, or a stubbed shim call).
    Trap
    // It reached `ret`.
    Ret
    // It met a byte outside the subset, or ran too long.
    Bad
}

// The emulated machine: the sixteen registers, the arithmetic flags, where it stopped.
struct Cpu {
    r: [16]u64
    cf: bool
    zf: bool
    sf: bool
    of: bool
    halt: Halt
    at: int
}

// NewCpu is a machine with every register zero.
NewCpu(): Cpu {
    return Cpu(r: [0; 16], cf: false, zf: false, sf: false, of: false, halt: Halt.Bad, at: 0)
}

// Cpu.Cond is the value of condition cc over the flags (Intel SDM vol. 1 B.1); P and NP are outside the subset.
Cpu.Cond(&self, cc: u8): bool {
    t := match cc >> 1 {
        0 { self.of }
        1 { self.cf }
        2 { self.zf }
        3 { self.cf || self.zf }
        4 { self.sf }
        6 { self.sf != self.of }
        7 { self.zf || self.sf != self.of }
        _ { false }
    }
    return if (cc & 1) == 0 { t } else { !t }
}

// Mask is the value bits of a w64 or 32-bit operation.
Mask(w64: bool): u64 {
    return if w64 { 0xFFFF_FFFF_FFFF_FFFF } else { 0xFFFF_FFFF }
}

// Cpu.Set writes register r at the operation's width: a 32-bit write clears bits 63..32.
Cpu.Set(mut self, r: int, v: u64, w64: bool) {
    self.r[r] = v & Mask(w64)
}

// Cpu.Alu applies ALU digit op (add, or, and, sub, xor, cmp; adc and sbb are outside the subset) to a and b at the
// width, sets the flags, and returns the result.
Cpu.Alu(mut self, op: u8, a0: u64, b0: u64, w64: bool): u64 {
    m := Mask(w64)
    top: u64 = if w64 { 63 } else { 31 }
    a := a0 & m
    b := b0 & m
    var res: u64 = 0
    self.cf = false
    self.of = false
    match op {
        0 {
            res = (a +% b) & m
            self.cf = res < a
            self.of = (((a ^ res) & (b ^ res)) >> top) & 1 == 1
        }
        1 { res = a | b }
        4 { res = a & b }
        6 { res = a ^ b }
        _ {
            res = (a -% b) & m
            self.cf = a < b
            self.of = (((a ^ b) & (a ^ res)) >> top) & 1 == 1
        }
    }
    self.zf = res == 0
    self.sf = (res >> top) & 1 == 1
    return res
}

// The decoded ModRM operand: a register, or the effective address of a memory operand.
struct Rm {
    reg: int
    is_reg: bool
    rm: int
    addr: u64
}

// Cpu.ModRm decodes the ModRM byte at code[pc] with its SIB and displacement under REX bits rex: the operand, and
// the pc after it.
Cpu.ModRm(&self, code: []u8, pc: int, rex: u8): (rm: Rm, pc: int) {
    m := code[pc]
    md := m >> 6
    reg := Cast[int](((m >> 3) & 7) | ((rex & 4) << 1))
    var p := pc + 1
    if md == 3 {
        return (rm: Rm(reg: reg, is_reg: true, rm: Cast[int]((m & 7) | ((rex & 1) << 3)), addr: 0), pc: p)
    }
    var addr: u64 = 0
    var low := m & 7
    if low == 4 {
        sib := code[p]
        p += 1
        ix := ((sib >> 3) & 7) | ((rex & 2) << 2)
        if ix != 4 {
            addr = self.r[Cast[int](ix)] << Cast[u64](sib >> 6)
        }
        low = sib & 7
    }
    if md == 0 && low == 5 {
        // RIP-relative or base-less forms are outside the subset.
        return (rm: Rm(reg: reg, is_reg: false, rm: -1, addr: 0), pc: p)
    }
    addr = addr +% self.r[Cast[int](low | ((rex & 1) << 3))]
    if md == 1 {
        addr = addr +% Trunc[u64](i64(Trunc[i8](code[p])))
        p += 1
    } else if md == 2 {
        addr = addr +% Trunc[u64](i64(Le32(code, p)))
        p += 4
    }
    return (rm: Rm(reg: reg, is_reg: false, rm: 0, addr: addr), pc: p)
}

// Le32 is the signed 32-bit little-endian field at code[p].
Le32(code: []u8, p: int): i32 {
    var u: u32 = 0
    for i in 0..4 {
        u |= u32(code[p + i]) << Cast[u32](i * 8)
    }
    return Trunc[i32](u)
}

// Cpu.Run executes code from offset 0 until it ends, traps, returns or leaves the subset: mov, lea, movabs, the ALU
// group, test, imul, shl and shr by an immediate, cmovcc, jcc and jmp rel8 and rel32, ud2 and ret, on registers
// (lea alone reads a memory operand's address). Records where it stopped.
Cpu.Run(mut self, code: []u8) {
    var pc := 0
    var steps := 0
    for steps < 100_000 {
        steps += 1
        self.at = pc
        if pc == code.Len() {
            self.halt = Halt.End
            return
        }
        if !self.Step(code, mut pc) {
            return
        }
    }
    self.halt = Halt.Bad
}

// Cpu.Step executes the instruction at pc, advancing it; false when the machine stopped (halt set).
Cpu.Step(mut self, code: []u8, pc: mut int): bool {
    var p := *pc
    var rex: u8 = 0
    if code[p] >= 0x40 && code[p] <= 0x4F {
        rex = code[p]
        p += 1
    }
    w64 := (rex & 8) != 0
    op := code[p]
    p += 1
    self.halt = Halt.Bad
    if op == 0x0F {
        return self.Step0F(code, pc, p, rex, w64)
    }
    if op == 0xC3 {
        self.halt = Halt.Ret
        return false
    }
    if op == 0xE9 {
        *pc = p + 4 + Cast[int](Le32(code, p))
        return true
    }
    if op == 0xEB || (op >= 0x70 && op <= 0x7F) {
        // The rel8 branches (Glint's backward branches in reach, a proven short skip).
        next := p + 1
        taken := op == 0xEB || self.Cond(op & 15)
        *pc = if taken { next + Cast[int](Trunc[i8](code[p])) } else { next }
        return true
    }
    if op >= 0xB8 && op <= 0xBF {
        r := Cast[int]((op & 7) | ((rex & 1) << 3))
        if w64 {
            var u: u64 = 0
            for i in 0..8 {
                u |= u64(code[p + i]) << Cast[u64](i * 8)
            }
            self.r[r] = u
            *pc = p + 8
        } else {
            self.Set(r, u64(Trunc[u32](Le32(code, p))), false)
            *pc = p + 4
        }
        return true
    }
    if op < 0x40 && (op & 7) == 5 {
        // The rax short form, `op eax, imm32` (sign-extended for W64).
        res := self.Alu(op >> 3, self.r[0], Trunc[u64](i64(Le32(code, p))), w64)
        if (op >> 3) != 7 {
            self.Set(0, res, w64)
        }
        *pc = p + 4
        return true
    }
    dec := self.ModRm(code, p, rex)
    rm := dec.rm
    q := dec.pc
    if rm.rm < 0 || (op != 0x8D && !rm.is_reg) {
        return false
    }
    next := self.Op(op, rm, code, q, w64)
    if next < 0 {
        return false
    }
    *pc = next
    return true
}

// Cpu.Op executes a one-byte opcode with a register ModRM operand; the pc after it, or -1 outside the subset.
Cpu.Op(mut self, op: u8, rm: Rm, code: []u8, q: int, w64: bool): int {
    a := self.r[rm.rm]
    b := self.r[rm.reg]
    if op == 0x8D {
        self.Set(rm.reg, rm.addr, w64)
    } else if op == 0x89 {
        self.Set(rm.rm, b, w64)
    } else if op == 0x8B {
        self.Set(rm.reg, a, w64)
    } else if op == 0x85 {
        _ = self.Alu(4, a, b, w64)
    } else if op < 0x40 && (op & 7) == 1 {
        res := self.Alu(op >> 3, a, b, w64)
        if (op >> 3) != 7 {
            self.Set(rm.rm, res, w64)
        }
    } else if op < 0x40 && (op & 7) == 3 {
        res := self.Alu(op >> 3, b, a, w64)
        if (op >> 3) != 7 {
            self.Set(rm.reg, res, w64)
        }
    } else if op == 0x81 || op == 0x83 {
        imm := if op == 0x83 { i64(Trunc[i8](code[q])) } else { i64(Le32(code, q)) }
        d := Trunc[u8](Cast[u64](rm.reg) & 7)
        res := self.Alu(d, a, Trunc[u64](imm), w64)
        if d != 7 {
            self.Set(rm.rm, res, w64)
        }
        len := if op == 0x83 { 1 } else { 4 }
        return q + len
    } else if op == 0xC7 && (rm.reg & 7) == 0 {
        self.Set(rm.rm, Trunc[u64](i64(Le32(code, q))), w64)
        return q + 4
    } else if op == 0xC1 {
        bits: u64 = if w64 { 63 } else { 31 }
        n := Cast[u64](code[q]) & bits
        d := rm.reg & 7
        if d == 4 {
            self.Set(rm.rm, a << n, w64)
        } else if d == 5 {
            self.Set(rm.rm, (a & Mask(w64)) >> n, w64)
        } else {
            return -1
        }
        return q + 1
    } else if op == 0xD3 {
        bits: u64 = if w64 { 63 } else { 31 }
        n := self.r[1] & bits
        d := rm.reg & 7
        if d == 4 {
            self.Set(rm.rm, a << n, w64)
        } else if d == 5 {
            self.Set(rm.rm, (a & Mask(w64)) >> n, w64)
        } else {
            return -1
        }
        return q
    } else {
        return -1
    }
    return q
}

// Cpu.Step0F executes a 0F-escaped opcode: ud2, imul, cmovcc, jcc rel32.
Cpu.Step0F(mut self, code: []u8, pc: mut int, p0: int, rex: u8, w64: bool): bool {
    op := code[p0]
    p := p0 + 1
    if op == 0x0B {
        self.halt = Halt.Trap
        return false
    }
    if op >= 0x80 && op <= 0x8F {
        next := p + 4
        *pc = if self.Cond(op & 15) { next + Cast[int](Le32(code, p)) } else { next }
        return true
    }
    dec := self.ModRm(code, p, rex)
    rm := dec.rm
    q := dec.pc
    if !rm.is_reg {
        return false
    }
    if op >= 0x40 && op <= 0x4F {
        v := if self.Cond(op & 15) { self.r[rm.rm] } else { self.r[rm.reg] }
        self.Set(rm.reg, v, w64)
    } else if op == 0xAF && !w64 {
        x := i64(Trunc[i32](self.r[rm.reg]))
        y := i64(Trunc[i32](self.r[rm.rm]))
        prod := x * y
        low := i64(Trunc[i32](prod))
        self.of = prod != low
        self.cf = self.of
        self.Set(rm.reg, Trunc[u64](prod), false)
    } else if op == 0xBD {
        val := if w64 { self.r[rm.rm] } else { self.r[rm.rm] & 0xFFFF_FFFF }
        self.zf = val == 0
        if val != 0 {
            var bit: u64 = if w64 { 63 } else { 31 }
            for bit > 0 && ((val >> bit) & 1) == 0 {
                bit -= 1
            }
            self.Set(rm.reg, bit, w64)
        }
    } else {
        return false
    }
    *pc = q
    return true
}

// Fin finishes g; it fails when g refused a macro or `Finish` failed.
Fin(g: mut Glint): Failed!void {
    g.Finish() else {
        fail HarnessError(step: Step.Emitter)
    }
}

// Code is the finished g's code, before any pool.
Code(g: &Glint): []u8 {
    return g.Bytes()[0..g.CodeLen()]
}

// Run executes code on a machine whose registers are regs (the rest zero) and returns it at its stop.
Run(code: []u8, regs: [](r: Gpr, v: u64)): Cpu {
    var c := NewCpu()
    for x in regs {
        c.r[Cast[int](u8(x.r))] = x.v
    }
    c.Run(code)
    return c
}

// Reg is register r's value in c.
Reg(c: &Cpu, r: Gpr): u64 {
    return c.r[Cast[int](u8(r))]
}

// Marked ends a macro under test: a `ud2` the fall-through path reaches, then `l` bound after it, at the end, so a
// run that halts `Trap` fell through and one that halts `End` took the branch to l.
Glint.Marked(mut self, l: Label) {
    self.code.enc.Ud2()
    self.Bind(l)
}

// HexStr is v as llvm-objdump prints a number: `0x` and lowercase hex digits, `-0x` for a negative v.
HexStr(a: &Arena, v: i64): OutOfMemory!str from a {
    var out := List[u8].New(a)
    var u := Trunc[u64](v)
    if v < 0 {
        try out.Push(45)
        u = 0 -% u
    }
    try out.Push(48)
    try out.Push(120)
    var digits: [16]u8 = [0; 16]
    var n := 0
    for {
        digits[n] = "0123456789abcdef".AsBytes()[Cast[int](u & 15)]
        n += 1
        u = u >> 4
        if u == 0 {
            break
        }
    }
    for k in 0..n {
        try out.Push(digits[n - 1 - k])
    }
    return str.From(out.Done()[..]) else { "" }
}

// BranchText is llvm-objdump's text for a branch `mn` to offset t: `jb<TAB>0x45 <.text+0x45>`, `<.text>` for 0.
BranchText(a: &Arena, mn: str, t: int): OutOfMemory!str from a {
    h := try HexStr(a, i64(t))
    if t == 0 {
        return try a.Fmt("{mn}\t{h} <.text>", (mn, h))
    }
    return try a.Fmt("{mn}\t{h} <.text+{h}>", (mn, h))
}

// At is label l's final offset in the finished g, or -1.
At(g: &Glint, l: Label): int {
    return g.LabelOffset(l) else { -1 }
}

// HasBytes is true when code[at..] begins with want.
HasBytes(code: []u8, at: int, want: []u8): bool {
    if at + want.Len() > code.Len() {
        return false
    }
    for i in 0..want.Len() {
        if code[at + i] != want[i] {
            return false
        }
    }
    return true
}
