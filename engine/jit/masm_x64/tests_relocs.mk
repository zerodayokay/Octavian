// Why: Tests relocation site encodings, stub-mode pinned-register checks, `CheckReach` bounds/far-mode rules, and `Relocate` patching.
// What: Unit tests for `ShimSlot`/`SharedStub`/`CodeRel32`/`Imm32*` sites, `Rel32`, `CheckReach`, `Relocate`, and `Imm32CodeObject` kind preservation.
// How: Verifies unrelocated site widths, site offset tracking across branch relaxation, exact `rel32` boundary values (`-2^31`..`2^31 - 1`), far-mode chunk checks, and atomic all-or-nothing relocation writes.

import layout

// OnlyReloc is true when e finished with exactly the code want and the one relocation record r.
OnlyReloc(e: &Enc, want: []u8, r: Reloc): bool {
    rs := e.Relocs()
    return Done(e, want) && rs.Len() == 1 && rs[0].kind == r.kind && rs[0].at == r.at && rs[0].arg == r.arg && rs[0].aux == r.aux
}

test "masm_x64 3.7: each rel32 site's bytes and record: ShimSlot, SharedStub, CodeRel32" (sys: &System) {
    a := sys.arena
    var s := Asm.New(a)
    s.CallShim(7)
    Assert(Fin(mut s.enc) && OnlyReloc(&s.enc, b"\xFF\x15\x00\x00\x00\x00", Reloc(kind: RelocKind.ShimSlot, at: 2, arg: 7, aux: 0)))
    s = Asm.New(a)
    s.CallStub(3)
    Assert(Fin(mut s.enc) && OnlyReloc(&s.enc, b"\xE8\x00\x00\x00\x00", Reloc(kind: RelocKind.SharedStub, at: 1, arg: 3, aux: 0)))
    s = Asm.New(a)
    s.CallCode(9, 1)
    Assert(Fin(mut s.enc) && OnlyReloc(&s.enc, b"\xE8\x00\x00\x00\x00", Reloc(kind: RelocKind.CodeRel32, at: 1, arg: 9, aux: 1)))
    // A template jumps to a shared stub: stub mode has the jmp, and no call (see tests/neg/oct_jit/stub_no_call_rel).
    var e := Enc.NewStub(a)
    e.JmpStub(4)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\xE9\x00\x00\x00\x00", Reloc(kind: RelocKind.SharedStub, at: 1, arg: 4, aux: 0)))
    var st := Asm(enc: Enc.NewStub(a))
    st.CallStub(1)
    st.CallShim(1)
    st.CallCode(1, 0)
    Assert(st.enc.Failure() == Fault.BadForm && st.enc.Offset() == 0 && st.enc.Relocs().Len() == 0)
}

test "masm_x64 3.7: each Imm32 site is a 4-byte field, never shortened, recorded with its value" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    // The descriptor push: 68 id even for a small value, which PushI would make 6A ib.
    e.PushImm32(RelocKind.Imm32CodeObject, 1)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x68\x01\x00\x00\x00", Reloc(kind: RelocKind.Imm32CodeObject, at: 1, arg: 1, aux: 0)))
    e = Enc.New(a)
    e.MovImm32(RelocKind.Imm32Function, Gpr.R9, 5)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x41\xB9\x05\x00\x00\x00", Reloc(kind: RelocKind.Imm32Function, at: 2, arg: 5, aux: 0)))
    e = Enc.New(a)
    e.AluRImm32(RelocKind.Imm32Shape, AluOp.Cmp, Width.W32, Gpr.Rcx, 1)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x81\xF9\x01\x00\x00\x00", Reloc(kind: RelocKind.Imm32Shape, at: 2, arg: 1, aux: 0)))
    e = Enc.New(a)
    e.AluRImm32(RelocKind.Imm32Atom, AluOp.Cmp, Width.W64, Gpr.Rax, 2)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x48\x3D\x02\x00\x00\x00", Reloc(kind: RelocKind.Imm32Atom, at: 2, arg: 2, aux: 0)))
    e = Enc.New(a)
    e.AluMImm32(RelocKind.Imm32Shape, AluOp.Cmp, Width.W32, Mem.Plus(Gpr.Rbx, DispWord), 1)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x81\x7B\x08\x01\x00\x00\x00", Reloc(kind: RelocKind.Imm32Shape, at: 3, arg: 1, aux: 0)))
    e = Enc.New(a)
    e.MovMImm32(RelocKind.Imm32PublicRef, Width.W32, Mem.At(Gpr.Rbx), 7)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\xC7\x03\x07\x00\x00\x00", Reloc(kind: RelocKind.Imm32PublicRef, at: 2, arg: 7, aux: 0)))
    // A site before a RIP-relative operand's end: the imm32 is the last field, the disp32 before it a label fixup.
    e = Enc.New(a)
    l := e.NewLabel()
    e.AluMImm32(RelocKind.Imm32Shape, AluOp.Cmp, Width.W32, Mem.Rip(l), 0x55)
    e.Bind(l)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x81\x3D\x00\x00\x00\x00\x55\x00\x00\x00", Reloc(kind: RelocKind.Imm32Shape, at: 6, arg: 0x55, aux: 0)))
    // The dependency test: the disp32 is the site, the imm8 after it.
    e = Enc.New(a)
    e.AluMSite(RelocKind.Imm32CodeObject, AluOp.Cmp, Width.W8, Gpr.Rax, 5, 1)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x80\xB8\x05\x00\x00\x00\x01", Reloc(kind: RelocKind.Imm32CodeObject, at: 2, arg: 5, aux: 0)))
    e = Enc.New(a)
    e.AluMSite(RelocKind.Imm32CodeObject, AluOp.Cmp, Width.W8, Gpr.Rsp, 5, 1)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x80\xBC\x24\x05\x00\x00\x00\x01", Reloc(kind: RelocKind.Imm32CodeObject, at: 3, arg: 5, aux: 0)))
    e = Enc.New(a)
    e.AluMSite(RelocKind.Imm32Shape, AluOp.Cmp, Width.W32, Gpr.R13, 0, 1000)
    Assert(Fin(mut e) && OnlyReloc(&e, b"\x41\x81\xBD\x00\x00\x00\x00\xE8\x03\x00\x00", Reloc(kind: RelocKind.Imm32Shape, at: 3, arg: 0, aux: 0)))
}

test "masm_x64 3.7: a site with a kind that is not its own, a short width or a pending lock is refused" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.PushImm32(RelocKind.ShimSlot, 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.AluRImm32(RelocKind.Imm32Shape, AluOp.Add, Width.W16, Gpr.Rcx, 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.MovMImm32(RelocKind.Imm32Shape, Width.W8, Mem.At(Gpr.Rbx), 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.AluMSite(RelocKind.Abs64Record, AluOp.Cmp, Width.W8, Gpr.Rax, 0, 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.PushImm32(RelocKind.Imm32Shape, 1)
    Assert(Refused(&e, Fault.BadForm) && e.Relocs().Len() == 0)
    e = Enc.NewStub(a)
    e.MovImm32(RelocKind.Imm32Atom, Gpr.Rbx, 1)
    Assert(Refused(&e, Fault.PinnedWrite) && e.Relocs().Len() == 0)
}

test "masm_x64 J21: in stub mode M02's register-writing forms refuse rbx, rbp, r14, r15 and rsp; cmp, push and jmp stay" (sys: &System) {
    a := sys.arena
    for p in StubRefused {
        var e := Enc.NewStub(a)
        e.MovImm32(RelocKind.Imm32Atom, p, 1)
        Assert(Obeys(&e, true) && e.Relocs().Len() == 0)
        // Every ALU operation but cmp (AluAt(7)) writes its register, at either width.
        for k in 0..7 {
            for w in [Width.W32, Width.W64] {
                e = Enc.NewStub(a)
                e.AluRImm32(RelocKind.Imm32Shape, AluAt(k), w, p, 1)
                Assert(Obeys(&e, true) && e.Relocs().Len() == 0)
            }
        }
        e = Enc.NewStub(a)
        e.AluRImm32(RelocKind.Imm32Shape, AluOp.Cmp, Width.W64, p, 1)
        Assert(Obeys(&e, false) && e.Relocs().Len() == 1)
        // A switch whose table base or target register is refused fails the code object.
        for k in 0..2 {
            e = Enc.NewStub(a)
            t := e.NewLabel()
            ts := [t]
            if k == 0 {
                _ = e.Switch(Gpr.Rax, p, Gpr.Rdx, ts[..], t)
            } else {
                _ = e.Switch(Gpr.Rax, Gpr.Rcx, p, ts[..], t)
            }
            e.Bind(t)
            Assert(e.Failure() == Fault.PinnedWrite && FinInternal(mut e) && e.Bytes().Len() == 0)
        }
    }
    // push imm32 and a jmp to a shared stub move rsp only implicitly, or not at all.
    var e := Enc.NewStub(a)
    e.PushImm32(RelocKind.Imm32CodeObject, 0x1000_0001)
    e.JmpStub(1)
    Assert(Obeys(&e, false) && e.Relocs().Len() == 2)
}

test "masm_x64 3.7: a site after a branch that relaxation grows moves with the code" (sys: &System) {
    a := sys.arena
    var s := Asm.New(a)
    far := s.enc.NewLabel()
    s.enc.JmpRelax(far)
    s.CallStub(1)
    s.enc.Nop(200)
    s.enc.Bind(far)
    Assert(Fin(mut s.enc))
    rs := s.enc.Relocs()
    Assert(rs.Len() == 1 && rs[0].at == 6 && s.enc.Bytes()[5] == 0xE8)
}

// The synthetic placement of the reach tests: a 64 KiB chunk at an address high in the user half.
const ChunkAt: u64 = 0x7FF0_0000_0000
const ChunkLen: u64 = 0x1_0000

// RelocCode is a finished code object with one site of each kind that installation fills: a shim call (field at 2),
// a stub call (7), a direct call (12), a descriptor push (17) and an Abs64 entry.
RelocCode(a: &Arena): Asm {
    var s := Asm.New(a)
    abs := s.enc.Abs64(RelocKind.Abs64Cluster, 2)
    s.CallShim(1)
    s.CallStub(2)
    s.CallCode(3, 0)
    s.enc.PushImm32(RelocKind.Imm32CodeObject, 0x11)
    s.enc.MovRM(Width.W64, Gpr.Rax, Mem.Rip(abs))
    s.enc.Ret()
    s.enc.Finish() else {}
    return s
}

// CheckKind is the kind of CheckReach's failure, or none when it passed.
CheckKind(code_len: int, base: u64, relocs: []Reloc, targets: []u64, r: &Reach): ?layout.CompileErrorKind {
    return match CheckReach(code_len, base, relocs, targets, r) {
        ok(_) { none }
        err(x) { some(x.kind) }
    }
}

// RelocateKind is the kind of Relocate's failure, or none when it passed.
RelocateKind(code: mut []u8, base: u64, relocs: []Reloc, targets: []u64, r: &Reach): ?layout.CompileErrorKind {
    return match Relocate(code, base, relocs, targets, r) {
        ok(_) { none }
        err(x) { some(x.kind) }
    }
}

// Is is true when k is some(want).
Is(k: ?layout.CompileErrorKind, want: layout.CompileErrorKind): bool {
    return (k else { return false }) == want
}

// R32 is Rel32's value, or 1 << 40 when it has none.
R32(field: u64, target: u64): i64 {
    return i64(Rel32(field, target) else { return 1 << 40 })
}

// ReachKind is the kind of CheckReach's failure, or none when it passed.
ReachKind(s: &Asm, targets: []u64, far: bool): ?layout.CompileErrorKind {
    r := Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: far)
    return CheckKind(s.enc.Bytes().Len(), ChunkAt + 0x100, s.enc.Relocs(), targets, &r)
}

// Targets lists, in RelocCode's record order, a shim slot before the chunk, a stub in another chunk of the region,
// the direct call's target, the descriptor's value and the table's address.
Targets(code: u64): [5]u64 {
    return [ChunkAt - 0x1000, ChunkAt - 0x2_0000, code, 0x11, 0x1234_5678_9ABC]
}

test "masm_x64 J7: the reach check over synthetic addresses, in both modes (L-197, L-253)" (sys: &System) {
    a := sys.arena
    s := RelocCode(a)
    Assert(s.enc.Failure() == Fault.Finished && s.enc.Relocs().Len() == 5)
    // A direct call into the same chunk is in reach in both modes.
    inside := Targets(ChunkAt + 0x8000)
    Assert(ReachKind(&s, inside[..], false).IsNone() && ReachKind(&s, inside[..], true).IsNone())
    // Into another chunk of the region: in reach, except in far mode, where only the own chunk is; the
    // stub and the shim slot, outside the chunk too, keep the rel32 rule there.
    other := Targets(ChunkAt + ChunkLen)
    Assert(ReachKind(&s, other[..], false).IsNone())
    Assert((ReachKind(&s, other[..], true) else { layout.CompileErrorKind.Verify }) == layout.CompileErrorKind.Reach)
    before := Targets(ChunkAt - 1)
    Assert((ReachKind(&s, before[..], true) else { layout.CompileErrorKind.Verify }) == layout.CompileErrorKind.Reach)
    last := Targets(ChunkAt + ChunkLen - 1)
    Assert(ReachKind(&s, last[..], true).IsNone())
    // Out of rel32 reach is refused in both modes, for each rel32 kind.
    for i in 0..3 {
        for far in [false, true] {
            var t := Targets(ChunkAt + 0x8000)
            t[i] = ChunkAt + 0x1_0000_0000
            Assert((ReachKind(&s, t[..], far) else { layout.CompileErrorKind.Verify }) == layout.CompileErrorKind.Reach)
        }
    }
    // A list of the wrong length, or a site outside the code, is a compiler bug.
    Assert((ReachKind(&s, inside[0..4], false) else { layout.CompileErrorKind.Verify }) == layout.CompileErrorKind.Internal)
    // The length is the whole object's: the code's alone leaves the Abs64 site, in the pool, outside it.
    Assert(Is(CheckKind(s.enc.CodeLen(), ChunkAt + 0x100, s.enc.Relocs(), inside[..], &Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: false)), layout.CompileErrorKind.Internal))
    bad := [Reloc(kind: RelocKind.CodeRel32, at: 1000, arg: 0, aux: 0)]
    one := [ChunkAt]
    r := Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: false)
    Assert(Is(CheckKind(8, ChunkAt, bad[..], one[..], &r), layout.CompileErrorKind.Internal))
}

test "masm_x64 J7: CheckReach takes each rel32 site at exactly -2^31 and 2^31 - 1 and refuses one byte further" (sys: &System) {
    a := sys.arena
    s := RelocCode(a)
    rs := s.enc.Relocs()
    base := ChunkAt + 0x100
    // The three rel32 sites (ShimSlot, SharedStub, CodeRel32), each measured from its field's end.
    dists := [0x7FFF_FFFF, 0x8000_0000, -0x8000_0000, -0x8000_0001]
    fits := [true, false, true, false]
    for i in 0..3 {
        end := base + u64(rs[i].at) + 4
        for far in [false, true] {
            // In far mode a CodeRel32 target outside the chunk is out of reach at any distance.
            near_only := far && rs[i].kind == RelocKind.CodeRel32
            for j in 0..4 {
                var t := Targets(ChunkAt + 0x8000)
                t[i] = end +% Trunc[u64](dists[j])
                k := ReachKind(&s, t[..], far)
                Assert(if fits[j] && !near_only { k.IsNone() } else { Is(k, layout.CompileErrorKind.Reach) })
            }
        }
    }
}

test "masm_x64 J7: Rel32 measures from the field's end and wraps as the processor does" {
    f: u64 = 0x1000
    Assert(R32(f, f + 4) == 0)
    Assert(R32(f, f + 4 + 0x7FFF_FFFF) == 0x7FFF_FFFF && R32(f, f + 4 + 0x8000_0000) == 1 << 40)
    Assert(R32(f + 0x8000_0000, f + 4) == -0x8000_0000 && R32(f + 0x8000_0001, f + 4) == 1 << 40)
    Assert(R32(0xFFFF_FFFF_FFFF_FFF0, 0x10) == 0x1C && R32(0, 0xFFFF_FFFF_FFFF_FFF0) == -0x14)
    Assert(R32(0x8000_0000_0000_0000, 0) == 1 << 40)
}
test "masm_x64 3.7: Relocate fills every kind, or writes nothing when a check fails" (sys: &System) {
    a := sys.arena
    var s := RelocCode(a)
    base := ChunkAt + 0x100
    t := Targets(ChunkAt + 0x8000)
    r := Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: true)
    var code := List[u8].New(a)
    for b in s.enc.Bytes() {
        try code.Push(b)
    }
    // Out of reach in far mode: nothing written.
    far := Targets(ChunkAt + ChunkLen)
    Assert(Is(RelocateKind(code.ItemsMut(), base, s.enc.Relocs(), far[..], &r), layout.CompileErrorKind.Reach))
    // An Imm32 value past 32 bits: nothing written.
    var wide := t
    wide[3] = 0x1_0000_0000
    Assert(Is(RelocateKind(code.ItemsMut(), base, s.enc.Relocs(), wide[..], &r), layout.CompileErrorKind.Internal))
    for i in 0..code.Len() {
        Assert(code.Items()[i] == s.enc.Bytes()[i])
    }
    Relocate(code.ItemsMut(), base, s.enc.Relocs(), t[..], &r) else {
        Assert(false)
    }
    c := code.Items()
    // Each rel32 reaches its target from the end of its field; the push keeps its value; the entry holds the address.
    Assert(base + 6 +% Trunc[u64](Le32At(c, 2)) == t[0])
    Assert(base + 11 +% Trunc[u64](Le32At(c, 7)) == t[1])
    Assert(base + 16 +% Trunc[u64](Le32At(c, 12)) == t[2])
    Assert(Le32At(c, 17) == 0x11)
    rs := s.enc.Relocs()
    Assert(rs[4].kind == RelocKind.Abs64Cluster && Le64At(c, Cast[int](rs[4].at)) == t[4])
}

test "masm_x64 L-424: non-code-object Imm32 targets take 2^31 - 1 and refuse 2^31 without writing" (sys: &System) {
    a := sys.arena
    r := Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: false)
    for k in [RelocKind.Imm32Shape, RelocKind.Imm32Atom, RelocKind.Imm32PublicRef, RelocKind.Imm32Function] {
        var s := Asm.New(a)
        s.CallStub(3)
        s.enc.MovImm32(k, Gpr.Rax, 1)
        Assert(Fin(mut s.enc) && s.enc.Relocs().Len() == 2)
        var code := List[u8].New(a)
        for b in s.enc.Bytes() {
            try code.Push(b)
        }
        rs := s.enc.Relocs()
        // The first site's valid target would change its field, so a failed second site must leave it unpatched too.
        wide := [ChunkAt + 0x400, 0x8000_0000]
        Assert(Is(RelocateKind(code.ItemsMut(), ChunkAt, rs, wide[..], &r), layout.CompileErrorKind.Internal))
        for i in 0..code.Len() {
            Assert(code.Items()[i] == s.enc.Bytes()[i])
        }
        fit := [wide[0], 0x7FFF_FFFF]
        try Relocate(code.ItemsMut(), ChunkAt, rs, fit[..], &r)
        Assert(Le32At(code.Items(), Cast[int](rs[1].at)) == 0x7FFF_FFFF)
    }
}

test "masm_x64 3.7, 8.6: an Imm32CodeObject site takes a new index in bits 27..0 and keeps the kind in bits 31..28" (sys: &System) {
    a := sys.arena
    var s := Asm.New(a)
    // A Helios descriptor (kind 2, index 5) and the dependency test's displacement (index 5, nibble zero).
    s.enc.PushImm32(RelocKind.Imm32CodeObject, 0x2000_0005)
    s.enc.AluMSite(RelocKind.Imm32CodeObject, AluOp.Cmp, Width.W8, Gpr.Rax, 5, 1)
    s.enc.Ret()
    Assert(Fin(mut s.enc) && s.enc.Relocs().Len() == 2)
    var code := List[u8].New(a)
    for b in s.enc.Bytes() {
        try code.Push(b)
    }
    r := Reach(chunk: ChunkAt, chunk_len: ChunkLen, far: false)
    // An index past 28 bits is refused before anything is written.
    wide := [u64(layout.DescriptorIndexMask) + 1, 0x123]
    Assert(Is(RelocateKind(code.ItemsMut(), ChunkAt, s.enc.Relocs(), wide[..], &r), layout.CompileErrorKind.Internal))
    for i in 0..code.Len() {
        Assert(code.Items()[i] == s.enc.Bytes()[i])
    }
    // Relocated (saved code's load): the descriptor to index 0x123 is still kind 2, and the displacement takes the
    // 28-bit maximum.
    t := [u64(0x123), u64(layout.DescriptorIndexMask)]
    Relocate(code.ItemsMut(), ChunkAt, s.enc.Relocs(), t[..], &r) else {
        Assert(false)
    }
    c := code.Items()
    Assert(Le32At(c, 1) == 0x2000_0123 && c[0] == 0x68)
    Assert(Le32At(c, 7) == Cast[int](layout.DescriptorIndexMask) && c[11] == 1)
}
