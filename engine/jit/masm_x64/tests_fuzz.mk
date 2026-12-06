// Why: Provides the `masm` fuzz target exercising random multi-label programs, branch relaxation, alignments, pool constants, and jump tables.
// What: `FuzzMasm`, `Prog`, `Step`, and fuzz regression tests verifying decoder round-trips and non-vacuous failure detection.
// How: Decodes 3-byte fuzz opcodes inside a fixed 4 MiB heap, requires `Enc.Finish` to succeed, and decodes emitted bytes back to verify branch targets, alignments, pool constants, and jump-table offsets.

import std.mem
import std.testing

// The operations of a fuzz program; each input step is 3 bytes: the operation, then two argument bytes.
enum Op: u8 {
    Bind
    JmpRelax
    JccRelax
    Jmp
    Jcc
    Short
    Align
    Pad
    Lea
    Load
    Switch
    CmpRip
    Ret
}

const OpCount: u8 = 13

// The most steps a program takes, so that its code (at most 256 bytes a step) fits FuzzHeapBytes.
const MaxSteps: int = 1024

// The fixed heap under one input's arena: the code buffer, the moved copy and the records of MaxSteps steps fit it
// many times over. It lives in FuzzMasm's frame (`mk test` runs a test on a 16 MiB stack).
const FuzzHeapBytes = 4 << 20

// One step as emitted: its operation, the label bound before it (so its final offset is known), its label (a branch's
// or operand's target, a Short's own, a constant's), and its arguments.
struct Step {
    op: Op
    at: Label
    l: Label
    // A Switch's table.
    table: Label
    cc: Cond
    n: int
    k: int
    v: u64
}

// A built program: the encoder, its steps, its labels, the jump tables' targets and the label after the last step.
view struct Prog {
    e: Enc
    steps: List[Step]
    labels: List[Label]
    sw: List[Label]
    end: Label
    // How many of `labels` a Bind step has bound, in order.
    bound: int
}

// The registers Lea writes, by its argument's low bit: rax, and r9, whose REX.R the ModRM.reg's high bit needs.
LeaReg(n: int): Gpr {
    return if n == 0 { Gpr.Rax } else { Gpr.R9 }
}

// Build decodes data into a program, emits it and finishes it. Byte 0 is the label count (1 to 8); every label still
// unbound after the last step is bound at the end, before a final `ret`.
Build(a: &Arena, data: []u8): OutOfMemory!Prog from a {
    var p := Prog(e: Enc.New(a), steps: List[Step].New(a), labels: List[Label].New(a), sw: List[Label].New(a), end: Label(id: 0), bound: 0)
    nl := if data.Len() == 0 { 1 } else { 1 + Cast[int](data[0] % 8) }
    for _ in 0..nl {
        try p.labels.Push(p.e.NewLabel())
    }
    var pos := 1
    for pos + 3 <= data.Len() && p.steps.Len() < MaxSteps {
        st := p.Emit(data[pos], data[pos + 1], data[pos + 2])
        var st2 := st
        if st.op == Op.Switch {
            for i in 0..st.k {
                try p.sw.Push(p.labels.Items()[(Cast[int](data[pos + 2]) + i) % nl])
            }
            st2.table = p.e.Switch(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, p.sw.Items()[st.n..st.n + st.k], st.l)
        }
        try p.steps.Push(st2)
        pos += 3
    }
    p.end = p.e.NewLabel()
    p.e.Bind(p.end)
    for i in p.bound..nl {
        p.e.Bind(p.labels.Items()[i])
    }
    p.e.Ret()
    p.e.Finish() else {}
    return p
}

// Prog.Emit emits one step from its three bytes (a Switch's targets are Build's, which owns the lists).
Prog.Emit(mut self, b0: u8, b1: u8, b2: u8): Step {
    nl := self.labels.Len()
    at := self.e.NewLabel()
    self.e.Bind(at)
    l := self.labels.Items()[Cast[int](b1) % nl]
    cc := Cast[Cond](b2 % 16)
    var st := Step(op: Cast[Op](b0 % OpCount), at: at, l: l, table: l, cc: cc, n: 0, k: 0, v: 0)
    match st.op {
        .Bind {
            if self.bound < nl {
                st.l = self.labels.Items()[self.bound]
                self.e.Bind(st.l)
                self.bound += 1
            }
        }
        .JmpRelax { self.e.JmpRelax(l) }
        .JccRelax { self.e.JccRelax(cc, l) }
        .Jmp { self.e.Jmp(l) }
        .Jcc { self.e.Jcc(cc, l) }
        .Short {
            // A rel8 over a fixed-size run of nops, which holds whatever the rest of the code does.
            st.n = Cast[int](b1) % 120
            st.l = self.e.NewLabel()
            self.e.JmpShort(st.l)
            self.e.Nop(st.n)
            self.e.Bind(st.l)
        }
        .Align {
            st.n = 1 << Cast[int](b1 % 7)
            self.e.Align(st.n)
        }
        .Pad {
            st.n = 1 + Cast[int](b1)
            self.e.Nop(st.n)
        }
        .Lea {
            st.n = Cast[int](b2 & 1)
            self.e.Lea(Width.W64, LeaReg(st.n), Mem.Rip(l))
        }
        .Load {
            // Few distinct values, so that equal constants share a slot.
            st.v = u64(b1 % 4) * 0x1111_0000_0000_1111 + u64(b2 % 2)
            st.l = self.e.Const64(st.v)
            self.e.MovRM(Width.W64, Gpr.Rdx, Mem.Rip(st.l))
        }
        .Switch {
            st.n = self.sw.Len()
            st.k = 1 + Cast[int](b1 % 4)
            st.l = self.labels.Items()[Cast[int](b2) % nl]
        }
        .CmpRip {
            st.n = Cast[int](b2 & 1)
            if st.n == 0 {
                self.e.AluMI(AluOp.Cmp, Width.W32, Mem.Rip(l), CmpImm32)
            } else {
                self.e.AluMI(AluOp.Cmp, Width.W64, Mem.Rip(l), 1)
            }
        }
        .Ret { self.e.Ret() }
    }
    return st
}

// The imm32 of CmpRip's first form, an immediate after a RIP-relative disp32.
const CmpImm32: i32 = 0x1234_5678

// Prog.At is the final offset of l.
Prog.At(&self, l: Label): int {
    return self.e.LabelOffset(l) else { -1 }
}

// Prog.Next is the final offset just after step i: the next step's, or the end label's after the last.
Prog.Next(&self, i: int): int {
    return if i + 1 < self.steps.Len() { self.At(self.steps.Items()[i + 1].at) } else { self.At(self.end) }
}

// Prog.Check is true when every step's bytes say what it emitted (the checks of the file's header).
Prog.Check(&self): bool {
    if self.e.Failure() != Fault.Finished || !PoolFill(self.e.Bytes(), self.e.CodeLen()) {
        return false
    }
    for i in 0..self.steps.Len() {
        st := self.steps.Items()[i]
        if !self.CheckStep(&st, self.At(st.at), self.Next(i)) {
            return false
        }
    }
    return true
}

// PoolFill is true when the bytes from the code's end to the next 32-byte boundary, where a pool would start, are
// int3, or the code object ends at the code.
PoolFill(b: []u8, cl: int): bool {
    if b.Len() == cl {
        return true
    }
    for i in cl..AlignUp(cl, PoolAlign) {
        if b[i] != 0xCC {
            return false
        }
    }
    return true
}

// Prog.CheckStep checks step st, which lies at [start, next) of the code.
Prog.CheckStep(&self, st: &Step, start: int, next: int): bool {
    c := self.e.Bytes()
    size := next - start
    t := self.At(st.l)
    return match st.op {
        .Bind { size == 0 }
        .JmpRelax | .Jmp { IsJmp(c, start, size) && BranchTarget(c, start) == t && (st.op == Op.JmpRelax || t <= start || size == 5) }
        .JccRelax | .Jcc { IsJcc(c, start, size, st.cc) && BranchTarget(c, start) == t && (st.op == Op.JccRelax || t <= start || size == 6) }
        .Short { size == 2 + st.n && c[start] == 0xEB && BranchTarget(c, start) == t && t == next }
        .Align { next % st.n == 0 && size < st.n }
        .Pad { size == st.n }
        .Lea { size == 7 && c[start] == 0x48 + Trunc[u8](4 * st.n) && c[start + 1] == 0x8D && start + 7 + Le32At(c, start + 3) == t }
        .Load { size == 7 && c[start + 2] == 0x15 && start + 7 + Le32At(c, start + 3) == t && t >= self.e.CodeLen() && t % 8 == 0 && Le64At(c, t) == st.v }
        .Switch { self.CheckSwitch(st, start, size) }
        .CmpRip { CmpRipOk(c, st.n, start, size, t) }
        .Ret { size == 1 && c[start] == 0xC3 }
    }
}

// IsJmp is true when a jmp of the given size starts at `at`: EB rel8 or E9 rel32.
IsJmp(c: []u8, at: int, size: int): bool {
    return (size == 2 && c[at] == 0xEB) || (size == 5 && c[at] == 0xE9)
}

// IsJcc is true when a jcc on cc of the given size starts at `at`: 70+cc rel8 or 0F 80+cc rel32.
IsJcc(c: []u8, at: int, size: int, cc: Cond): bool {
    return (size == 2 && c[at] == 0x70 + u8(cc)) || (size == 6 && c[at] == 0x0F && c[at + 1] == 0x80 + u8(cc))
}

// CmpRipOk checks CmpRip's two forms: `81 3D disp32 imm32` and `48 83 3D disp32 imm8`, each reaching t from its end.
CmpRipOk(c: []u8, form: int, start: int, size: int, t: int): bool {
    if form == 0 {
        return size == 10 && c[start] == 0x81 && c[start + 1] == 0x3D && start + 10 + Le32At(c, start + 2) == t && Le32At(c, start + 6) == Cast[int](CmpImm32)
    }
    return size == 8 && c[start + 1] == 0x83 && c[start + 2] == 0x3D && start + 8 + Le32At(c, start + 3) == t && c[start + 7] == 1
}

// SwitchJae is the size of the switch's jae at `at`: 2 (73 rel8, a fallback bound before it and in reach) or 6.
SwitchJae(c: []u8, at: int): int {
    return if c[at] == 0x73 { 2 } else { 6 }
}

// Prog.CheckSwitch checks a Switch: the 64-bit bounds compare, the jae to the fallback, the lea of a table after the
// code, aligned, whose entries reach each target from the table's start, then movsxd, add and jmp.
Prog.CheckSwitch(&self, st: &Step, start: int, size: int): bool {
    c := self.e.Bytes()
    jsz := SwitchJae(c, start + 4)
    lea := start + 4 + jsz
    table := lea + 7 + Le32At(c, lea + 3)
    if size != 4 + jsz + 7 + 4 + 3 + 2 || c[start] != 0x48 || c[start + 1] != 0x83 || Cast[int](c[start + 3]) != st.k {
        return false
    }
    if BranchTarget(c, start + 4) != self.At(st.l) || table != self.At(st.table) || table < self.e.CodeLen() || table % 4 != 0 {
        return false
    }
    for i in 0..st.k {
        if table + Le32At(c, table + 4 * i) != self.At(self.sw.Items()[st.n + i]) {
            return false
        }
    }
    return true
}

// FuzzMasm is the target: any bytes build a program that finishes, and every step's bytes check
// (branches, pool, and RIP operands).
FuzzMasm(data: []u8) {
    var heap: [FuzzHeapBytes]u8 = [0; FuzzHeapBytes]
    fh := mem.FixedHeap.New(mut heap[0..FuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        // INVARIANT VT11: an arena header fits a 4 MiB heap
        Assert(false)
        return
    }
    defer a.Free()
    p := Build(&a, data) else {
        // INVARIANT VT11: MaxSteps steps of at most 256 bytes and their records fit FuzzHeapBytes
        Assert(false)
        return
    }
    // INVARIANT J10: every label is bound and every field fits, so Finish succeeds and each step reads back
    Assert(p.Check())
}

test "masm" {
    testing.Fuzz(FuzzMasm)
}

// Poke adds delta to byte `at` of e's finished code object, wherever Finish built it.
Poke(e: mut Enc, at: int, delta: u8) {
    if e.sites.moved {
        e.sites.out.ItemsMut()[at] +%= delta
    } else {
        e.buf.ItemsMut()[at] +%= delta
    }
}

// A program with every operation: branches of each form to labels bound later (a 241-byte pad makes the first
// long), a proven short, an alignment, both Lea registers, a constant, a four-way switch, both CmpRip forms, a ret,
// then the three Binds.
const Seed: [49]u8 = [3, 1, 0, 5, 2, 1, 1, 3, 2, 0, 4, 1, 3, 7, 0xF0, 0, 5, 0x10, 0, 6, 4, 0, 8, 0, 1, 9, 2, 1, 10, 3, 1, 11, 0, 0, 11, 0, 1, 12, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1]

test "masm_x64 L4-46: the fuzz checks are not vacuous: a planted bad byte or an unfinished encoder fails them" (sys: &System) {
    a := sys.arena
    var p := try Build(a, Seed[..])
    Assert(p.Check() && p.steps.Len() == 16 && p.e.Bytes()[0] == 0xE9)
    // The first branch's displacement one off.
    Poke(mut p.e, 1, 1)
    Assert(!p.Check())
    // A pool constant changed.
    var q := try Build(a, Seed[..])
    load := q.steps.Items()[8]
    Assert(load.op == Op.Load && q.Check())
    Poke(mut q.e, q.At(load.l), 1)
    Assert(!q.Check())
    // A jump-table entry changed.
    var r := try Build(a, Seed[..])
    sw := r.steps.Items()[9]
    Assert(sw.op == Op.Switch && r.Check())
    c := r.e.Bytes()
    lea := r.At(sw.at) + 4 + SwitchJae(c, r.At(sw.at) + 4)
    Poke(mut r.e, lea + 7 + Le32At(c, lea + 3), 4)
    Assert(!r.Check())
    // An encoder that did not finish.
    var u := try Build(a, b"\x01\x0C\x00\x00" [..])
    Assert(u.Check())
    u.e.fault = Fault.BadForm
    Assert(!u.Check())
}
