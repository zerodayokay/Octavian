// Why: Disassembles every relocation-site form and `CallL` via `llvm-objdump` to verify instruction bytes and unrelocated targets.
// What: `SiteForms`, `SiteCalls`, and the relocation-sites disassembly test.
// How: Sweeps `MovImm32`, `AluRImm32`, `AluMImm32`, `MovMImm32`, `AluMSite`, `PushImm32`, `CallShim`, `CallStub`, `JmpStub`, `CallCode`, and `CallL` over all registers and widths.

const SiteImms: [3]i32 = [1, -1, 0x7FFF_FFFF]

// The sample immediates after AluMSite's disp32: an imm8 one, a negative one and one past imm8.
const SiteTails: [3]i32 = [1, -2, 1000]

// SiteMem is the operand AluMSite builds, for the listing: `[base + v]`.
SiteMem(base: Gpr, v: i32): Mem {
    return Mem.Plus(base, v)
}

// SiteForms emits every site form into s and its intended line into l, each at the address the form starts at (no item
// moves any of them).
SiteForms(s: mut Asm, l: mut Listing, ms: []Mem): OutOfMemory!void {
    for i in 0..16 {
        r := RegAt(i)
        for v in SiteImms {
            try l.Loc(s.enc.Offset())
            s.enc.MovImm32(RelocKind.Imm32Atom, r, Trunc[u32](v))
            try l.Mn("mov")
            try l.Reg(Width.W32, r)
            try l.Imm(FullImm(Width.W32, v))
            try l.End()
            for w in [Width.W32, Width.W64] {
                for k in 0..8 {
                    try l.Loc(s.enc.Offset())
                    s.enc.AluRImm32(RelocKind.Imm32Shape, AluAt(k), w, r, v)
                    try l.Mn(AluNames[k])
                    try l.Reg(w, r)
                    try l.Imm(FullImm(w, v))
                    try l.End()
                }
                m := ms[(i * 3 + Cast[int](u8(w))) % ms.Len()]
                try l.Loc(s.enc.Offset())
                s.enc.AluMImm32(RelocKind.Imm32Shape, AluAt(i % 8), w, m, v)
                try l.Mn(AluNames[i % 8])
                try l.Mem(true, w, &m)
                try l.Imm(FullImm(w, v))
                try l.End()
                try l.Loc(s.enc.Offset())
                s.enc.MovMImm32(RelocKind.Imm32Shape, w, m, v)
                try l.Mn("mov")
                try l.Mem(true, w, &m)
                try l.Imm(FullImm(w, v))
                try l.End()
            }
        }
        for w in AllWidths {
            for t in SiteTails {
                if !FitsImm(w, t) {
                    continue
                }
                m := SiteMem(r, 0x123)
                try l.Loc(s.enc.Offset())
                s.enc.AluMSite(RelocKind.Imm32CodeObject, AluAt((i + 7) % 8), w, r, 0x123, t)
                try l.Mn(AluNames[(i + 7) % 8])
                try l.Mem(true, w, &m)
                try l.Imm(AluImm(w, t))
                try l.End()
            }
        }
    }
    try SiteCalls(s, l)
}

// SiteCalls emits the push and the rel32 sites: each reaches the end of its own instruction until relocated.
SiteCalls(s: mut Asm, l: mut Listing): OutOfMemory!void {
    for v in SiteImms {
        try l.Loc(s.enc.Offset())
        s.enc.PushImm32(RelocKind.Imm32CodeObject, v)
        try l.Mn("push")
        try l.Imm(i64(v))
        try l.End()
    }
    at := s.enc.Offset()
    s.CallShim(1)
    try l.Loc(at)
    try l.Mn("call")
    try l.Rip("qword ptr ", 0)
    try l.Target(at + 6)
    try l.Branch(s.enc.Offset(), "call", "", s.enc.Offset() + 5)
    s.CallStub(2)
    try l.Branch(s.enc.Offset(), "jmp", "", s.enc.Offset() + 5)
    s.enc.JmpStub(3)
    try l.Branch(s.enc.Offset(), "call", "", s.enc.Offset() + 5)
    s.CallCode(4, 0)
    // CallL to a label before it and to one after it.
    top := s.enc.NewLabel()
    s.enc.Bind(top)
    try l.Branch(s.enc.Offset(), "call", "", s.enc.Offset())
    s.CallL(top)
    after := s.enc.NewLabel()
    try l.Branch(s.enc.Offset(), "call", "", s.enc.Offset() + 5)
    s.CallL(after)
    s.enc.Bind(after)
    try l.Loc(s.enc.Offset())
    try l.Line("ret")
    s.enc.Ret()
}

test "masm_x64 3.12: every relocation site's form and CallL disassemble to their intended instruction (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var s := Asm.New(a)
    var l := NewListing(a)
    mems := try SampleMems(a)
    try SiteForms(mut s, mut l, mems.Items())
    Assert(Fin(mut s.enc) && s.enc.Relocs().Len() > 0)
    k := try Disagree(sys, "sites", s.enc.Bytes()[0..s.enc.CodeLen()], &l)
    if k == -1 {
        Assert(!ObjdumpRequired(sys))
        return
    }
    sys.Print("masm_x64 sites disasm: {n} instructions compared, {b} differ\n", (n: l.lines, b: k)) else {}
    Assert(k == 0)
}
