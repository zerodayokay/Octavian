// Why: Tests RIP-relative displacements, 32-byte constant-pool alignment/deduplication, `Abs64` slots, and jump-table dispatch.
// What: Unit tests for `Const64`/`Const128`/`Const256`, bit-pattern sharing (`+0.0` vs `-0.0` and distinct NaNs), `Abs64*`, `JumpTable`, and `Switch` bounds checking.
// How: Checks exact little-endian pool bytes, `0xCC` padding, relocation emission, and jump-table target updates across branch relaxation.

Le64At(code: []u8, at: int): u64 {
    var u: u64 = 0
    for i in 0..8 {
        u |= u64(code[at + i]) << Cast[u64](i * 8)
    }
    return u
}

test "masm_x64 3.3: a RIP-relative displacement is measured from the end of the instruction, after its immediate" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    var l := e.NewLabel()
    e.Lea(Width.W64, Gpr.Rax, Mem.Rip(l))
    e.Ret()
    e.Bind(l)
    Assert(Fin(mut e) && Done(&e, b"\x48\x8D\x05\x01\x00\x00\x00\xC3"))
    // An imm32 after the disp32: the end is 4 bytes past the field.
    e = Enc.New(a)
    l = e.NewLabel()
    e.AluMI(AluOp.Cmp, Width.W32, Mem.Rip(l), 0x1234_5678)
    e.Ret()
    e.Bind(l)
    Assert(Fin(mut e) && Done(&e, b"\x81\x3D\x01\x00\x00\x00\x78\x56\x34\x12\xC3"))
    // An imm8 after it: 1 byte past; and a backward target.
    e = Enc.New(a)
    l = e.NewLabel()
    e.Bind(l)
    e.AluMI(AluOp.Cmp, Width.W64, Mem.Rip(l), 1)
    Assert(Fin(mut e) && Done(&e, b"\x48\x83\x3D\xF8\xFF\xFF\xFF\x01"))
    // Relaxation grows a branch between an instruction with a trailing imm32 and its RIP target.
    e = Enc.New(a)
    l = e.NewLabel()
    e.AluMI(AluOp.Cmp, Width.W32, Mem.Rip(l), 0x1234_5678)
    e.JmpRelax(l)
    e.Nop(128)
    e.Bind(l)
    e.Ret()
    Assert(Fin(mut e))
    Assert(e.Bytes()[10] == 0xE9 && Le32At(e.Bytes(), 2) == 5 + 128)
    // The operand's own displacement is an offset from the target; a lock prefix is taken as for any memory form.
    e = Enc.New(a)
    l = e.NewLabel()
    var m := Mem.Rip(l)
    m.disp = DispWord
    e.Lock()
    e.AluMR(AluOp.Add, Width.W64, m, Gpr.Rcx)
    e.Bind(l)
    Assert(Fin(mut e) && Done(&e, b"\xF0\x48\x01\x0D\x08\x00\x00\x00"))
    // No absolute form: a base-less operand with an index, or with no target, is refused, and so is a foreign label.
    e = Enc.New(a)
    var bad := Mem.Rip(l)
    bad.index = some(Gpr.Rcx)
    e.MovRM(Width.W64, Gpr.Rax, bad)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(Label(id: 3)))
    Assert(Refused(&e, Fault.BadForm))
}

test "masm_x64 3.6: the pool follows the code at 32 bytes, int3 between, equal constants sharing a slot" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    c1 := e.Const64(0x1122_3344_5566_7788)
    c2 := e.Const64(0x1122_3344_5566_7788)
    c3 := e.Const64(1)
    e.Ret()
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(c1))
    e.MovRM(Width.W64, Gpr.Rcx, Mem.Rip(c3))
    Assert(Fin(mut e))
    b := e.Bytes()
    Assert(e.CodeLen() == 15 && b.Len() == 48)
    Assert(Off(&e, c3) == 32 && Off(&e, c1) == 40 && Off(&e, c2) == 40)
    Assert(Le32At(b, 4) == 40 - 8 && Le32At(b, 11) == 32 - 15)
    Assert(Le64At(b, 32) == 1 && Le64At(b, 40) == 0x1122_3344_5566_7788)
    for i in 15..32 {
        Assert(b[i] == 0xCC)
    }
    // 32-byte entries first, then 16, then 8: each aligned to its size.
    e = Enc.New(a)
    k8 := e.Const64(5)
    k16 := e.Const128(6, 7)
    k32 := e.Const256([8, 9, 10, 11])
    e.Ret()
    Assert(Fin(mut e) && Off(&e, k32) == 32 && Off(&e, k16) == 64 && Off(&e, k8) == 80 && e.Bytes().Len() == 88)
    Assert(Le64At(e.Bytes(), 32) == 8 && Le64At(e.Bytes(), 56) == 11 && Le64At(e.Bytes(), 72) == 7)
    // No pool, no padding.
    e = Enc.New(a)
    e.Ret()
    Assert(Fin(mut e) && Done(&e, b"\xC3"))
}

test "masm_x64 3.6: entries are shared by bit pattern alone: 0.0 and -0.0, and NaNs of other payloads, are distinct" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    zero := e.Const64(0)
    neg_zero := e.Const64(0x8000_0000_0000_0000)
    qnan := e.Const64(0x7FF8_0000_0000_0000)
    qnan_payload := e.Const64(0x7FF8_0000_0000_0001)
    canonical := e.Const64(0xFFF8_0000_0000_0000)
    qnan_again := e.Const64(0x7FF8_0000_0000_0000)
    // A 16-byte entry whose low half is 0.0's bits is an entry of its own.
    wide := e.Const128(0, 0)
    e.Ret()
    Assert(Fin(mut e))
    // The 16-byte entry first at 32, then the 8-byte ones by their bits; the repeated NaN shares its slot.
    Assert(Off(&e, wide) == 32 && Off(&e, zero) == 48 && Off(&e, qnan) == 56 && Off(&e, qnan_payload) == 64)
    Assert(Off(&e, neg_zero) == 72 && Off(&e, canonical) == 80 && Off(&e, qnan_again) == 56 && e.Bytes().Len() == 88)
    b := e.Bytes()
    Assert(Le64At(b, 48) == 0 && Le64At(b, 56) == 0x7FF8_0000_0000_0000 && Le64At(b, 64) == 0x7FF8_0000_0000_0001)
    Assert(Le64At(b, 72) == 0x8000_0000_0000_0000 && Le64At(b, 80) == 0xFFF8_0000_0000_0000)
}

test "masm_x64 3.6: a pool load after a branch relaxation makes long reaches the pool at its final place" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    far := e.NewLabel()
    c := e.Const64(0x4009_21FB_5444_2D18)
    e.JmpRelax(far)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(c))
    e.Nop(200)
    e.Bind(far)
    e.Ret()
    Assert(Fin(mut e) && e.sites.moved)
    b := e.Bytes()
    // jmp rel32 (5), the load at 5 (7), 200 nops, ret: 213 bytes of code, so the pool starts at 224, int3 before it.
    Assert(e.CodeLen() == 213 && Off(&e, c) == 224 && b.Len() == 232 && b[0] == 0xE9 && BranchTarget(b, 0) == 212)
    Assert(b[5] == 0x48 && b[6] == 0x8B && b[7] == 0x05 && 12 + Le32At(b, 8) == 224 && Le64At(b, 224) == 0x4009_21FB_5444_2D18)
    for i in 213..224 {
        Assert(b[i] == 0xCC)
    }
}

test "masm_x64 3.7: an Abs64 entry is its own slot, zero until installation, with a relocation record" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    r1 := e.Abs64(RelocKind.Abs64Record, 3)
    r2 := e.Abs64(RelocKind.Abs64Record, 3)
    k := e.Abs64(RelocKind.Abs64Cluster, 3)
    c := e.Const64(3)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(r1))
    Assert(Fin(mut e))
    Assert(Off(&e, r1) == Off(&e, r2) && Off(&e, r1) != Off(&e, k) && Off(&e, c) != Off(&e, r1) && Off(&e, c) != Off(&e, k))
    Assert(Le64At(e.Bytes(), Off(&e, r1)) == 0 && Le64At(e.Bytes(), Off(&e, k)) == 0 && Le64At(e.Bytes(), Off(&e, c)) == 3)
    rs := e.Relocs()
    Assert(rs.Len() == 2)
    for r in rs {
        Assert(r.arg == 3 && r.aux == 0)
        if r.kind == RelocKind.Abs64Record {
            Assert(Cast[int](r.at) == Off(&e, r1))
        } else {
            Assert(r.kind == RelocKind.Abs64Cluster && Cast[int](r.at) == Off(&e, k))
        }
    }
    e = Enc.New(a)
    _ = e.Abs64(RelocKind.ShimSlot, 1)
    Assert(Refused(&e, Fault.BadForm))
}

test "masm_x64 3.6: a jump table holds each target's offset from the table; its dispatch checks all 64 bits" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    t0 := e.NewLabel()
    t1 := e.NewLabel()
    t2 := e.NewLabel()
    dflt := e.NewLabel()
    ts := [t0, t1, t2]
    _ = e.Switch(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, ts[..], dflt)
    e.Bind(t0)
    e.Ret()
    e.Bind(t1)
    e.Int3()
    e.Ret()
    e.Bind(t2)
    e.Ret()
    e.Bind(dflt)
    e.Ud2()
    Assert(Fin(mut e))
    // cmp rax, 3 (REX.W: all 64 bits); jae dflt; lea rcx, [rip + table]; movsxd rdx, [rcx + rax*4]; add rdx, rcx;
    // jmp rdx; the targets; then the table at 32.
    want := b"\x48\x83\xF8\x03\x0F\x83\x14\x00\x00\x00\x48\x8D\x0D\x0F\x00\x00\x00\x48\x63\x14\x81\x48\x01\xCA\xFF\xE2\xC3\xCC\xC3\xC3\x0F\x0B\xFA\xFF\xFF\xFF\xFB\xFF\xFF\xFF\xFD\xFF\xFF\xFF"
    Assert(Done(&e, want) && e.CodeLen() == 32)
    // More than 127 targets take the imm32 compare.
    e = Enc.New(a)
    var many := List[Label].New(a)
    t := e.NewLabel()
    for _ in 0..200 {
        try many.Push(t)
    }
    _ = e.Switch(Gpr.R8, Gpr.Rcx, Gpr.R8, many.Items(), t)
    e.Bind(t)
    Assert(Fin(mut e))
    Assert(e.Bytes()[0] == 0x49 && e.Bytes()[1] == 0x81 && e.Bytes()[2] == 0xF8 && Le32At(e.Bytes(), 3) == 200)
    // A base that is the index, a target register that is the base, and an empty table are refused.
    e = Enc.New(a)
    _ = e.Switch(Gpr.Rax, Gpr.Rax, Gpr.Rdx, ts[0..1], t0)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    var l := e.NewLabel()
    _ = e.Switch(Gpr.Rax, Gpr.Rcx, Gpr.Rcx, many.Items()[0..1], l)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    l = e.NewLabel()
    _ = e.Switch(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, many.Items()[0..0], l)
    Assert(Refused(&e, Fault.BadForm))
}

test "masm_x64 3.6: jump-table entries follow their targets when relaxation moves code" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    t0 := e.NewLabel()
    t1 := e.NewLabel()
    far := e.NewLabel()
    ts := [t0, t1]
    table := e.JumpTable(ts[..])
    e.Bind(t0)
    e.JmpRelax(far)
    e.Bind(t1)
    e.Nop(200)
    e.Bind(far)
    e.Ret()
    Assert(Fin(mut e) && e.sites.moved && Off(&e, t1) == 5)
    tb := Off(&e, table)
    Assert(tb % 4 == 0 && tb >= e.CodeLen())
    Assert(Le32At(e.Bytes(), tb) == Off(&e, t0) - tb && Le32At(e.Bytes(), tb + 4) == Off(&e, t1) - tb)
}
