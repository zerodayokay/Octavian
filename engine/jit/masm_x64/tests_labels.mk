// Why: Tests label binding, short/one-pass/relaxable branches, unbound/overflow refusals, alignment padding, and bounded relaxation rounds.
// What: Unit tests covering `Jmp`/`Jcc`, `JmpShort`/`JccShort`, `JmpRelax`/`JccRelax`, cascading relaxation bounds, linear scaling on 50,000 branches, and `Align` nop padding.
// How: Verifies byte-exact opcodes and displacements, checks sticky faults on invalid label/lock/post-Finish usage, and exercises cascading chains exceeding `MaxRelaxRounds`.

import layout

// Fin runs Finish and is true when it succeeded.
Fin(e: mut Enc): bool {
    e.Finish() else {
        return false
    }
    return true
}

// FinInternal is true when Finish failed with CompileError.Internal.
FinInternal(e: mut Enc): bool {
    return match e.Finish() {
        ok(_) { false }
        err(x) { x.kind == layout.CompileErrorKind.Internal }
    }
}

// Done is true when e finished and its code object is exactly want.
Done(e: &Enc, want: []u8): bool {
    got := e.Bytes()
    if e.Failure() != Fault.Finished || got.Len() != want.Len() {
        return false
    }
    for i in 0..want.Len() {
        if got[i] != want[i] {
            return false
        }
    }
    return true
}

// BranchTarget decodes the relative branch or call at offset at of code: its target, measured from the end of the
// instruction, or -1 when no such instruction starts there.
BranchTarget(code: []u8, at: int): int {
    if at < 0 || at + 2 > code.Len() {
        return -1
    }
    op := code[at]
    if op == 0xEB || (op >= 0x70 && op <= 0x7F) {
        return at + 2 + Cast[int](Trunc[i8](code[at + 1]))
    }
    if (op == 0xE9 || op == 0xE8) && at + 5 <= code.Len() {
        return at + 5 + Le32At(code, at + 1)
    }
    if op == 0x0F && code[at + 1] >= 0x80 && code[at + 1] <= 0x8F && at + 6 <= code.Len() {
        return at + 6 + Le32At(code, at + 2)
    }
    return -1
}

// Le32At reads the signed 32-bit little-endian value at offset at of code.
Le32At(code: []u8, at: int): int {
    var u: u32 = 0
    for i in 0..4 {
        u |= u32(code[at + i]) << Cast[u32](i * 8)
    }
    return Cast[int](Trunc[i32](u))
}

// Off is l's final offset, or -1.
Off(e: &Enc, l: Label): int {
    return e.LabelOffset(l) else { -1 }
}

test "masm_x64 3.5: Glint's one pass: a backward branch in reach is short, a forward one rel32" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    top := e.NewLabel()
    fwd := e.NewLabel()
    e.Bind(top)
    e.Nop(1)
    e.Jmp(top)
    e.Jcc(Cond.E, fwd)
    e.Nop(1)
    e.Bind(fwd)
    e.Jmp(fwd)
    e.Ret()
    Assert(Fin(mut e))
    Assert(Done(&e, b"\x90\xEB\xFD\x0F\x84\x01\x00\x00\x00\x90\xEB\xFE\xC3"))
    Assert(Off(&e, top) == 0 && Off(&e, fwd) == 10 && e.CodeLen() == 13 && !e.sites.moved)
    // The rel8 edge: -128 is short, -129 is rel32, each measured from the end of the branch.
    var f := Enc.New(a)
    t := f.NewLabel()
    f.Bind(t)
    f.Nop(126)
    f.Jmp(t)
    f.Nop(1)
    f.Jcc(Cond.L, t)
    Assert(Fin(mut f))
    b := f.Bytes()
    Assert(b[126] == 0xEB && b[127] == 0x80)
    Assert(b[129] == 0x0F && b[130] == 0x8C && BranchTarget(b, 129) == (0) && b.Len() == 135)
}

test "masm_x64 3.5: JmpShort and JccShort take rel8 where the emitter proves the bound" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    l := e.NewLabel()
    e.JmpShort(l)
    e.Nop(125)
    e.JccShort(Cond.Ne, l)
    e.Bind(l)
    Assert(Fin(mut e))
    b := e.Bytes()
    Assert(b[0] == 0xEB && b[1] == 0x7F && b[127] == 0x75 && b[128] == 0x00 && b.Len() == 129)
}

test "masm_x64 J10: Finish refuses a planted unbound label with CompileError.Internal and keeps no code" (sys: &System) {
    a := sys.arena
    // Each way a fixup or an item can name a label: a rel32 branch, a relaxable branch, a rel8 branch, a call, a
    // RIP-relative operand and a jump table.
    for k in 0..6 {
        var s := Asm.New(a)
        l := s.enc.NewLabel()
        s.enc.Ret()
        match k {
            0 { s.enc.Jmp(l) }
            1 { s.enc.JccRelax(Cond.B, l) }
            2 { s.enc.JmpShort(l) }
            3 { s.CallL(l) }
            4 { s.enc.Lea(Width.W64, Gpr.Rax, Mem.Rip(l)) }
            _ {
                ls := [l]
                _ = s.enc.JumpTable(ls[..])
            }
        }
        Assert(s.enc.Failure() == Fault.None)
        Assert(FinInternal(mut s.enc))
        Assert(s.enc.Failure() == Fault.Unresolved && s.enc.Bytes().Len() == 0 && s.enc.LabelOffset(l).IsNone())
    }
    // A label nothing names may stay unbound.
    var e := Enc.New(a)
    _ = e.NewLabel()
    e.Ret()
    Assert(Fin(mut e) && Done(&e, b"\xC3"))
}

test "masm_x64 J10: Finish refuses a displacement too wide for its field, forward and backward" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    l := e.NewLabel()
    e.JmpShort(l)
    e.Nop(128)
    e.Bind(l)
    Assert(FinInternal(mut e))
    Assert(e.Failure() == Fault.Unresolved && e.Bytes().Len() == 0)
    var f := Enc.New(a)
    t := f.NewLabel()
    f.Bind(t)
    f.Nop(127)
    f.JccShort(Cond.E, t)
    Assert(FinInternal(mut f) && f.Bytes().Len() == 0)
    // One byte nearer fits.
    var g := Enc.New(a)
    u := g.NewLabel()
    g.Bind(u)
    g.Nop(126)
    g.JccShort(Cond.E, u)
    Assert(Fin(mut g) && g.Bytes()[127] == 0x80)
}

test "masm_x64 3.5: misused labels, a pending lock and work after Finish are refused" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    var l := e.NewLabel()
    e.Bind(l)
    e.Bind(l)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Bind(Label(id: 7))
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    var c := e.Const64(1)
    e.Jmp(c)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    c = e.Const64(1)
    e.Bind(c)
    Assert(Refused(&e, Fault.BadForm))
    // A label between the lock and its form would make the prefix an instruction of its own.
    e = Enc.New(a)
    l = e.NewLabel()
    e.Lock()
    e.Bind(l)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.Align(16)
    Assert(Refused(&e, Fault.BadForm))
    // A lock with no form after it emits nothing, so Finish refuses it.
    e = Enc.New(a)
    e.Ret()
    e.Lock()
    Assert(FinInternal(mut e) && e.Failure() == Fault.BadForm && e.Bytes().Len() == 0)
    for n in [0, 3, 12, 128] {
        e = Enc.New(a)
        e.Align(n)
        Assert(Refused(&e, Fault.BadForm))
    }
    // A failure before Finish is Finish's failure.
    e = Enc.NewStub(a)
    e.MovRR(Width.W64, Gpr.Rbx, Gpr.Rax)
    Assert(FinInternal(mut e) && e.Failure() == Fault.PinnedWrite)
    // After Finish the encoder takes no more forms, and a second Finish leaves the code object as it is.
    e = Enc.New(a)
    e.Ret()
    Assert(Fin(mut e))
    e.Ret()
    late := e.NewLabel()
    e.Bind(late)
    Assert(FinInternal(mut e) && Done(&e, b"\xC3") && e.LabelOffset(late).IsNone())
}

test "masm_x64 3.5: relaxation makes a short branch long only when its displacement does not fit" (sys: &System) {
    a := sys.arena
    // 127 fits rel8: short, and the code is not moved.
    var e := Enc.New(a)
    var l := e.NewLabel()
    e.JmpRelax(l)
    e.Nop(127)
    e.Bind(l)
    e.Ret()
    Assert(Fin(mut e) && e.Bytes()[0] == 0xEB && e.Bytes()[1] == 0x7F && !e.sites.moved && Off(&e, l) == 129)
    // 128 does not: rel32, everything after it 3 bytes later.
    e = Enc.New(a)
    l = e.NewLabel()
    e.JmpRelax(l)
    e.Nop(128)
    e.Bind(l)
    e.Ret()
    Assert(Fin(mut e) && e.sites.moved && Off(&e, l) == 133 && e.Bytes().Len() == 134)
    Assert(e.Bytes()[0] == 0xE9 && BranchTarget(e.Bytes(), 0) == (133) && e.Bytes()[133] == 0xC3)
    // A long jcc is 0F 80+cc rel32.
    e = Enc.New(a)
    l = e.NewLabel()
    e.JccRelax(Cond.Ne, l)
    e.Nop(200)
    e.Bind(l)
    Assert(Fin(mut e) && e.Bytes()[0] == 0x0F && e.Bytes()[1] == 0x85 && Le32At(e.Bytes(), 2) == 200 && Off(&e, l) == 206)
    // Backward: -128 stays short.
    e = Enc.New(a)
    l = e.NewLabel()
    e.Bind(l)
    e.Nop(126)
    e.JmpRelax(l)
    Assert(Fin(mut e) && e.Bytes()[126] == 0xEB && e.Bytes()[127] == 0x80)
}

test "masm_x64 3.5: a branch grown in one round can push another out of reach in the next" (sys: &System) {
    a := sys.arena
    // A at 0 reaches la over B and 123 bytes: 125 fits, until B, whose target is 200 bytes further, grows by 3.
    var e := Enc.New(a)
    var la := e.NewLabel()
    var lb := e.NewLabel()
    e.JmpRelax(la)
    e.JmpRelax(lb)
    e.Nop(123)
    e.Bind(la)
    e.Nop(200)
    e.Bind(lb)
    Assert(Fin(mut e))
    b := e.Bytes()
    Assert(b[0] == 0xE9 && b[5] == 0xE9 && Off(&e, la) == 133 && Off(&e, lb) == 333)
    Assert(BranchTarget(b, 0) == (133) && BranchTarget(b, 5) == (333))
    // Three bytes fewer and A still fits after B grows: A stays short.
    e = Enc.New(a)
    la = e.NewLabel()
    lb = e.NewLabel()
    e.JmpRelax(la)
    e.JmpRelax(lb)
    e.Nop(120)
    e.Bind(la)
    e.Nop(200)
    e.Bind(lb)
    Assert(Fin(mut e))
    b2 := e.Bytes()
    Assert(b2[0] == 0xEB && b2[2] == 0xE9 && BranchTarget(b2, 0) == (Off(&e, la)) && Off(&e, la) == 127)
}

test "masm_x64 3.5: an alignment's padding can move a target out of rel8 reach of a branch that spans no growth" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    far := e.NewLabel()
    ly := e.NewLabel()
    aligned := e.NewLabel()
    // X grows by 3 (its target is far); Y, after X, spans only the alignment, whose padding goes from 0 to 13.
    e.JmpRelax(far)
    e.Nop(12)
    e.JmpRelax(ly)
    e.Align(16)
    e.Bind(aligned)
    e.Nop(120)
    e.Bind(ly)
    e.Nop(200)
    e.Bind(far)
    e.Ret()
    Assert(Fin(mut e))
    b := e.Bytes()
    Assert(b[0] == 0xE9 && BranchTarget(b, 0) == (Off(&e, far)))
    Assert(b[17] == 0xE9 && BranchTarget(b, 17) == (Off(&e, ly)))
    Assert(Off(&e, aligned) % 16 == 0 && Off(&e, aligned) == 32 && Off(&e, ly) == 152)
    // The padding is nops: 22..31 is one 9-byte and one 1-byte nop.
    Assert(b[22] == 0x66 && b[23] == 0x0F && b[24] == 0x1F && b[31] == 0x90)
}

// Chain emits n relaxable jmps, branch i at 100 * i reaching 125 bytes past its end, over branch i + 1 only; the
// last one's target is far. Each round of an unbounded relaxation makes one more branch long (the last first), and
// only that growth pushes the one before it out of reach in the next round: n rounds of O(n), the quadratic case.
Chain(e: mut Enc, n: int, starts: mut List[Label], targets: mut List[Label]): OutOfMemory!void {
    for i in 0..n {
        s := e.NewLabel()
        t := e.NewLabel()
        try starts.Push(s)
        try targets.Push(t)
        e.Bind(s)
        e.JmpRelax(t)
        if i == 0 {
            e.Nop(98)
        } else {
            e.Nop(25)
            e.Bind(targets.Items()[i - 1])
            e.Nop(73)
        }
    }
    e.Nop(200)
    e.Bind(targets.Items()[n - 1])
}

// ChainRight is true when every branch of a finished Chain is long and reaches its target from its end.
ChainRight(e: &Enc, starts: []Label, targets: []Label): bool {
    for i in 0..starts.Len() {
        at := Off(e, starts[i])
        if e.Bytes()[at] != 0xE9 || BranchTarget(e.Bytes(), at) != Off(e, targets[i]) {
            return false
        }
    }
    return true
}

test "masm_x64 3.5: relaxation ends within MaxRelaxRounds + 1 rounds on a chain that cascades one branch a round" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    var starts := List[Label].New(a)
    var targets := List[Label].New(a)
    try Chain(mut e, 40, mut starts, mut targets)
    Assert(Fin(mut e))
    Assert(e.sites.rounds == MaxRelaxRounds + 1 && ChainRight(&e, starts.Items(), targets.Items()))
}

test "masm_x64 3.5, 07: relaxation is linear on 50,000 cascading branches: five rounds, each branch right" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    var starts := List[Label].New(a)
    var targets := List[Label].New(a)
    try Chain(mut e, 50_000, mut starts, mut targets)
    Assert(Fin(mut e))
    // An unbounded relaxation would run 50,000 rounds of 50,000 items here.
    Assert(e.sites.rounds == MaxRelaxRounds + 1 && ChainRight(&e, starts.Items(), targets.Items()))
}

test "masm_x64 3.5: 50,000 alternating branches that all fit stay short after one round" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    // Backward and forward branches alternate, each over 60 bytes of nops: every one fits rel8.
    for _ in 0..25_000 {
        back := e.NewLabel()
        fwd := e.NewLabel()
        e.Bind(back)
        e.Nop(60)
        e.JccRelax(Cond.Ne, back)
        e.JmpRelax(fwd)
        e.Nop(60)
        e.Bind(fwd)
    }
    e.Ret()
    Assert(Fin(mut e))
    Assert(e.sites.rounds == 1 && e.CodeLen() == 25_000 * 124 + 1)
}

// ShortOver emits `jmp short l` over `inner` (a relaxable branch to `inner_to`), k bytes of nops and l, with a stub
// call before it so that a refusal is seen to drop the relocations too. The rel8 spans 2 + k bytes as emitted and
// 5 + k once the inner branch is long.
ShortOver(s: mut Asm, inner_to: Label, k: int) {
    l := s.enc.NewLabel()
    s.CallStub(1)
    s.enc.JmpShort(l)
    s.enc.JmpRelax(inner_to)
    s.enc.Nop(k)
    s.enc.Bind(l)
}

// RefusedWhole is true when Finish failed the displacement-width check and left neither code nor relocations.
RefusedWhole(s: mut Asm): bool {
    return FinInternal(mut s.enc) && s.enc.Failure() == Fault.Unresolved && s.enc.Bytes().Len() == 0 && s.enc.Relocs().Len() == 0
}

test "masm_x64 J10: a proven rel8 that fits as emitted but not once a branch it spans is long is refused, with no code" (sys: &System) {
    a := sys.arena
    // The inner branch's target is 323 bytes on, so relaxation makes it long: 2 + 123 fits as emitted, 5 + 123 does not.
    var s := Asm.New(a)
    var far := s.enc.NewLabel()
    ShortOver(mut s, far, 123)
    s.enc.Nop(200)
    s.enc.Bind(far)
    Assert(s.enc.Offset() == 5 + 2 + 2 + 123 + 200 && RefusedWhole(mut s))
    // One byte fewer is rel8's edge once the inner branch is long: 127, which fits.
    s = Asm.New(a)
    far = s.enc.NewLabel()
    ShortOver(mut s, far, 122)
    s.enc.Nop(200)
    s.enc.Bind(far)
    Assert(Fin(mut s.enc) && s.enc.Bytes()[5] == 0xEB && s.enc.Bytes()[6] == 0x7F && s.enc.Bytes()[7] == 0xE9)
    Assert(s.enc.Relocs().Len() == 1)
}

test "masm_x64 J10: a proven rel8 over a branch that only the relaxation cap makes long is refused (3.5, ruling 10)" (sys: &System) {
    a := sys.arena
    // The inner branch's target is its own start, in rel8 reach for ever: only the cap after MaxRelaxRounds rounds,
    // which the 40-branch cascade before it reaches, makes it long. 2 + 123 fits as emitted, 5 + 123 does not.
    var s := Asm.New(a)
    var starts := List[Label].New(a)
    var targets := List[Label].New(a)
    try Chain(mut s.enc, 40, mut starts, mut targets)
    var self_to := s.enc.NewLabel()
    s.enc.Bind(self_to)
    ShortOver(mut s, self_to, 123)
    Assert(RefusedWhole(mut s) && s.enc.sites.rounds == MaxRelaxRounds + 1)
    // Without the cascade no round marks the inner branch, and the same rel8 holds.
    s = Asm.New(a)
    self_to = s.enc.NewLabel()
    s.enc.Bind(self_to)
    ShortOver(mut s, self_to, 123)
    Assert(Fin(mut s.enc) && s.enc.sites.rounds == 1 && s.enc.Bytes()[5] == 0xEB && s.enc.Bytes()[6] == 0x7D)
}

test "masm_x64 3.5: an alignment pads to its boundary with nops" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    l := e.NewLabel()
    e.Ret()
    e.Align(16)
    e.Bind(l)
    e.Ret()
    e.Align(1)
    e.Align(64)
    Assert(Fin(mut e) && Off(&e, l) == 16 && e.CodeLen() == 64 && e.Bytes()[1] == 0x66 && e.Bytes()[16] == 0xC3)
}
