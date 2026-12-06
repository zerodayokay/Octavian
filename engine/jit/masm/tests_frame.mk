// Why: Verifies `Frame` emits shortest-encoding prologues/epilogues, valid `Descriptor` words, 16-byte stack alignment, and descending 4 KiB guard-page probes.
// What: `PushedDescriptor`, `Disp`, `TemplateLines`, `FrameCode`, and tests for frame disassembly, descriptor bitfields, prologue/tail refusals, `AdjustSp` alignment, and large-frame page probing.
// How: Constructs expected assembly listings independently from `layout` constants, verifies `llvm-objdump`/`llvm-mc` parity, and executes page-probe loops in `CallMach`.

import layout
import masm_x64

// The pushed descriptor's imm32 in code at the prologue's push (after `push rbp; mov rbp, rsp`, 4 bytes in).
const PushAt: int = 4

// PushedDescriptor is the imm32 of the `68 id` at PushAt in code, or none when that is not a 5-byte push.
PushedDescriptor(code: []u8): ?u32 {
    if code.Len() < PushAt + 5 || code[PushAt] != 0x68 {
        return none
    }
    return some(Trunc[u32](Le32(code, PushAt + 1)))
}

// Disp is `[base + d]` as llvm-objdump prints it: `[r15 + 0x20]`, `[r15 - 0x10]`, `[rbp]`.
Disp(a: &Arena, base: str, d: int): OutOfMemory!str from a {
    if d == 0 {
        return try a.Fmt("[{base}]", (base))
    }
    h := try HexStr(a, i64(if d < 0 { -d } else { d }))
    sign := if d < 0 { "-" } else { "+" }
    return try a.Fmt("[{base} {sign} {h}]", (base, sign, h))
}

// TemplateLines is the template for a frame of fs bytes (at most a page, so no probe) with descriptor desc, the
// epilogue and both slow paths, as llvm-objdump prints them, the branches to the finished g's labels.
TemplateLines(a: &Arena, g: &Glint, desc: u32, fs: int): OutOfMemory!List[str] from a {
    native := try Disp(a, "r15", layout.CxNativeLimit)
    depth := try Disp(a, "r15", layout.CxJsDepth)
    limit := try Disp(a, "r15", layout.CxJsDepthLimit)
    frame := try Disp(a, "rbp", layout.FrameCallerRbp)
    epilogue := [try a.Fmt("dec\tdword ptr {depth}", (depth)), try a.Fmt("lea\trsp, {frame}", (frame)), "pop\trbp", "ret"]
    var want := List[str].New(a)
    for l in [
        "push\trbp", "mov\trbp, rsp", try a.Fmt("push\t{d}", (d: try HexStr(a, i64(desc)))),
        try a.Fmt("lea\trax, {m}", (m: try Disp(a, "rsp", -fs))), try a.Fmt("cmp\trax, qword ptr {native}", (native)),
        try BranchText(a, "jb", At(g, g.frame.limit_label)),
        try a.Fmt("sub\trsp, {d}", (d: try HexStr(a, i64(fs)))), try a.Fmt("mov\teax, dword ptr {depth}", (depth)), "inc\teax",
        try a.Fmt("mov\tdword ptr {depth}, eax", (depth)), try a.Fmt("cmp\teax, dword ptr {limit}", (limit)),
        try BranchText(a, "ja", At(g, g.frame.depth_label)),
    ] {
        try want.Push(l)
    }
    // The epilogue, at Exit.
    for l in epilogue {
        try want.Push(l)
    }
    // limit_slow and depth_slow with their shim calls (`tests_call_slow.mk`).
    try CallSlowLines(a, mut want, g, fs)
    return want
}

test "masm 3.9: the prologue, the epilogue and both slow paths decode as 3.9's template, each the shortest form (llvm-objdump, llvm-mc)" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.Prologue(5, 24)
    g.Tail()
    try Fin(mut g)
    code := Code(&g)
    desc := Descriptor(layout.FrameKindGlint, 5) else {
        Assert(false)
        return
    }
    // The frame is made by its first three instructions, the descriptor by a 5-byte `push imm32` of kind Glint.
    Assert(HasBytes(code, 0, b"\x55\x48\x89\xE5\x68\x05\x00\x00\x10"))
    // The depth pair at 32 and 36 takes disp8: `mov eax, [r15 + 0x20]` is 41 8B 47 20.
    Assert(HasBytes(code, 28, b"\x41\x8B\x47\x20\xFF\xC0\x41\x89\x47\x20\x41\x3B\x47\x24"))
    // limit_slow resumes at the rsp lowering, after the 24 bytes of push, mov, push imm32, lea, cmp and jb rel32.
    Assert(At(&g, g.frame.resume_label) == 1 + 3 + 5 + 5 + 4 + 6)
    Assert(At(&g, g.frame.exit_label) < At(&g, g.frame.limit_label) && At(&g, g.frame.limit_label) < At(&g, g.frame.depth_label))
    // The descriptor push is an Imm32CodeObject site whose record holds the index; a fresh install
    // relocating the record to its own `arg` succeeds and leaves the code as it is, the kind included.
    // The slow paths add three ShimSlot sites and the EnterRay SharedStub site.
    rs := g.Relocs()
    Assert(rs.Len() == 5 && rs[0].kind == masm_x64.RelocKind.Imm32CodeObject && rs[0].at == 5 && rs[0].arg == 5)
    var copy := List[u8].New(a)
    for b in g.Bytes() {
        try copy.Push(b)
    }
    targets := [u64(rs[0].arg)]
    r := masm_x64.Reach(chunk: 0x1000_0000, chunk_len: 0x1_0000, far: false)
    masm_x64.Relocate(copy.ItemsMut(), 0x1000_0000, rs[0..1], targets[..], &r) else {
        Assert(false)
    }
    for i in 0..copy.Len() {
        Assert(copy.Items()[i] == g.Bytes()[i])
    }
    want := try TemplateLines(a, &g, desc, 24)
    // jmp limit_resume is a backward branch in reach: rel8 (Glint's one pass).
    rejoin := At(&g, Label(id: g.frame.exit_label.id + 4)) - 2
    Assert(code[rejoin] == 0xEB)
    Assert(try McSame(sys, code, want.Items()))
    // The listing without llvm-objdump's `# target` comments on the RIP-relative lines.
    lines := try CallListing(sys, code, 0, code.Len())
    got := lines else {
        return
    }
    Assert(SameListing(sys, got.Items(), want.Items()))
}

// FrameCode is a finished frame of kind k for code object i: the prologue (frame size 8) and the shared tail.
FrameCode(a: &Arena, k: u32, i: u32): masm_x64.Asm {
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(k)
    f.Prologue(mut code, i, 8)
    f.Tail(mut code)
    code.enc.Finish() else {}
    return code
}

test "masm J16: every pushed descriptor has bit 31 clear and an assigned kind; kinds 0 and 7 are refused" (sys: &System) {
    a := sys.arena
    indexes := [0, 1, 127, 128, 0x7FFF, 0x0FFF_FFFF]
    for kind in 1..7 {
        for index in indexes {
            k := Cast[u32](kind)
            i := Cast[u32](index)
            d := Descriptor(k, i) else {
                Assert(false)
                return
            }
            Assert(d & 0x8000_0000 == 0)
            Assert(d & layout.DescriptorIndexMask == i)
            Assert((d >> 28) & layout.DescriptorKindMask == k)
            code := FrameCode(a, k, i)
            Assert(code.enc.Failure() == Fault.Finished)
            pushed := PushedDescriptor(code.enc.Bytes()) else {
                Assert(false)
                return
            }
            Assert(pushed == d && pushed & 0x8000_0000 == 0)
        }
    }
    // Kind 0 is no frame, 7 is reserved, and 8 does not fit.
    Assert(Descriptor(layout.FrameKindGlint, 0x1000_0000).IsNone())
    for k in [layout.FrameKindInvalid, layout.DescriptorKindMask, 8] {
        Assert(Descriptor(k, 1).IsNone())
        code := FrameCode(a, k, 0)
        Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == 0)
    }
    var g := Glint.New(a)
    g.Prologue(0x1000_0000, 8)
    Assert(Refused(&g, Fault.BadForm))
    // Glint's frames are kind Glint: a zeroed slot (kind 0) is never one.
    g = Glint.New(a)
    g.Prologue(0, 8)
    g.Tail()
    try Fin(mut g)
    code := Code(&g)
    pushed := PushedDescriptor(code) else {
        Assert(false)
        return
    }
    Assert(pushed >> 28 == layout.FrameKindGlint)
}

test "masm 3.9: a tail before the prologue, or a second prologue, is refused with nothing emitted" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.Tail()
    Assert(Refused(&g, Fault.BadForm))
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut code, 1, 8)
    at := code.enc.Offset()
    f.Prologue(mut code, 1, 8)
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == at)
}

test "masm J12: the body's rsp is 16-aligned; a frame size that is not 8 mod 16 is refused" (sys: &System) {
    a := sys.arena
    for fs in [8, 24, 40, 4104, 65544] {
        var g := Glint.New(a)
        g.Prologue(3, fs)
        Assert(g.Failure() == Fault.None)
        Assert(g.SpOffset() == fs + 8 && g.SpOffset() % 16 == 0)
        g.AdjustSp(-32)
        Assert(g.SpOffset() % 16 == 0)
        g.AdjustSp(32)
        Assert(g.SpOffset() == fs + 8)
    }
    for fs in [0, 16, 23, -8, 0x7FFF_FFF8] {
        var g := Glint.New(a)
        g.Prologue(3, fs)
        Assert(Refused(&g, Fault.BadForm))
    }
}

test "masm J17: an rsp adjustment over 4 KiB outside the probe helper is refused at emit time" (sys: &System) {
    a := sys.arena
    for bytes in [-0x8000_0000_0000_0000, -4097, -8192, -65536, 4097] {
        var g := Glint.New(a)
        g.AdjustSp(bytes)
        Assert(Refused(&g, Fault.BadForm))
        Assert(g.SpOffset() == 0)
    }
    var g := Glint.New(a)
    g.AdjustSp(-4096)
    Assert(Emitted(&g, b"\x48\x81\xEC\x00\x10\x00\x00"))
    g = Glint.New(a)
    g.AdjustSp(-8)
    Assert(Emitted(&g, b"\x48\x83\xEC\x08"))
    g = Glint.New(a)
    g.AdjustSp(8)
    Assert(Emitted(&g, b"\x48\x83\xC4\x08"))
    Assert(g.SpOffset() == -8)
    // Two lowerings that each fit a page cannot together step over one: the second is refused.
    g = Glint.New(a)
    g.AdjustSp(-4096)
    g.AdjustSp(-8)
    Assert(g.Failure() == Fault.BadForm && g.Offset() == 7)
    g.AdjustSp(8)
    Assert(g.SpOffset() == 4096 && g.Offset() == 7)
    // A prologue's frame counts: 4088 bytes below rbp - 8 are untouched, so at most 8 more may follow; raising rsp
    // gives the room back.
    g = Glint.New(a)
    g.Prologue(1, 4088)
    g.AdjustSp(-8)
    Assert(g.Failure() == Fault.None)
    g.AdjustSp(16)
    g.AdjustSp(-16)
    Assert(g.Failure() == Fault.None)
    at := g.Offset()
    g.AdjustSp(-16)
    Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
    // The 64 KiB probe touches the exact frame bottom, giving one page of additional room.
    g = Glint.New(a)
    g.Prologue(1, 65544)
    g.AdjustSp(-4088)
    Assert(g.Failure() == Fault.None)
    g.AdjustSp(-8)
    Assert(g.Failure() == Fault.None)
    g.AdjustSp(-8)
    Assert(g.Failure() == Fault.BadForm)
}

test "masm J17: compact prologue reads each stack page in descending order before adjusting rsp" (sys: &System) {
    for fs in [8, 4088, 4104, 8200, 65544, 0x7FFF_FFE8] {
        var g := Glint.New(sys.arena)
        g.Prologue(9, fs)
        g.Tail()
        try Fin(mut g)
        code := Code(&g)
        ends := g.frame.Win64Unwind()
        Assert(ends.push_rbp == 1 && ends.set_rbp == 4 && ends.descriptor == 9 && ends.allocation < 256)
        resume := At(&g, g.frame.resume_label)
        var pc := resume
        old_rsp: u64 = 0x1_0000_0008
        var cpu := NewCpu()
        cpu.r[0] = old_rsp - Cast[u64](fs)
        cpu.r[4] = old_rsp
        cpu.r[11] = 0xA1B2_C3D4
        var touched := 0
        var bottom := false
        for pc < ends.allocation {
            if HasBytes(code, pc, b"\x85\x04\x04") {
                operand := cpu.ModRm(code, pc + 1, 0)
                touched += 1
                Assert(operand.rm.addr == old_rsp - Cast[u64](touched * 4096))
                Assert(operand.rm.addr >= old_rsp - Cast[u64](fs))
                pc = operand.pc
            } else if HasBytes(code, pc, b"\x85\x00") {
                operand := cpu.ModRm(code, pc + 1, 0)
                Assert(!bottom && touched == fs / 4096 && operand.rm.addr == old_rsp - Cast[u64](fs))
                bottom = true
                pc = operand.pc
            } else if !cpu.Step(code, mut pc) {
                Assert(false)
                return
            }
            if pc < ends.allocation {
                Assert(cpu.r[4] == old_rsp)
            }
        }
        Assert(pc == ends.allocation && cpu.r[4] == old_rsp - Cast[u64](fs))
        Assert(cpu.r[0] == cpu.r[4])
        Assert(cpu.r[11] == 0xA1B2_C3D4 && touched == fs / 4096 && bottom == (fs > 4096))
        if fs == 65544 {
            got := try CallListing(sys, code, resume, ends.allocation) else { return }
            Assert(SameListing(sys, got.Items(), [
                "mov\trax, -0x1000", "test\tdword ptr [rsp + rax], eax", "sub\trax, 0x1000",
                "cmp\trax, -0x10000", try BranchText(sys.arena, "jge", 7),
                "lea\trax, [rsp - 0x10008]", "test\tdword ptr [rax], eax", "sub\trsp, 0x10008",
            ][..]))
        }
    }
}
