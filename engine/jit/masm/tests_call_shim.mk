// Why: Verifies `CallShim`, `SentinelTest`, `Glint.Defer`, `Glint.EmitDeferred`, and `Glint.CallGeneric` enforce ABI alignment, exit-record placement, and sentinel checks.
// What: Disassembly helpers (`CallStrip`, `CallListing`, `CallChecked`, `CallShimLines`, `CallPlant`) and tests for planted shim effects, frozen `ShimId` invariants, alignment refusals, and deferred generic paths.
// How: Checks `llvm-objdump` and `llvm-mc` listings of emitted call sequences across all `ShimEffects` combinations and validates emit-time `Fault.BadForm` refusals.

import layout
import masm_x64

// CallStrip is a listing line without llvm-objdump's trailing `# target` comment.
CallStrip(l: str): str from l {
    b := l.AsBytes()
    var n := b.Len()
    for i in 0..b.Len() {
        if b[i] == 35 {
            n = i
            break
        }
    }
    for n > 0 && (b[n - 1] == 32 || b[n - 1] == 9) {
        n -= 1
    }
    return str.From(b[0..n]) else { "" }
}

// CallBytes is a copy of b in a.
CallBytes(a: &Arena, b: []u8): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    for x in b {
        try out.Push(x)
    }
    return out.Done()[..]
}

// CallListing is llvm-objdump's listing of code[from..to], the comments stripped, or none where no llvm-objdump
// exists (Disasm fails instead under OCT_REQUIRE_LLVM_OBJDUMP=1).
CallListing(sys: &System, code: []u8, from: int, to: int): Failed!?List[str] from sys {
    a := sys.arena
    lines := try Disasm(sys, code[from..to])
    got := lines else {
        return none
    }
    var out := List[str].New(a)
    for l in got.Items() {
        try out.Push(CallStrip(l))
    }
    return some(out)
}

// CallChecked is true when code[from..to] disassembles to want and each non-branch line is llvm-mc's encoding.
CallChecked(sys: &System, code: []u8, from: int, to: int, want: []str): Failed!bool {
    if !(try McSame(sys, code[from..to], want)) {
        return false
    }
    got := try CallListing(sys, code, from, to)
    lines := got else {
        return true
    }
    return SameListing(sys, lines.Items(), want)
}

// CallR15 is `[r15 + d]` as llvm-objdump prints it.
CallR15(a: &Arena, d: int): OutOfMemory!str from a {
    return try Disp(a, "r15", d)
}

// CallShimLines is the shim call sequence as llvm-objdump prints it, for a call starting at `from` whose exit record
// (if any) stores the return pc `ret` and whose sentinel test (if any) jumps to `sentinel`, all offsets from `from`.
CallShimLines(a: &Arena, eff: ShimEffects, lumen: bool, ret: int, sentinel: int): OutOfMemory!List[str] from a {
    var want := List[str].New(a)
    if eff.NeedsExitRecord() {
        try want.Push(try a.Fmt("mov\tqword ptr {m}, rbp", (m: try CallR15(a, layout.CxExitFp))))
        // The lea's disp32 reaches ret from the lea's end, 4 + 7 bytes in.
        try want.Push(try a.Fmt("lea\trax, [rip + {d}]", (d: try HexStr(a, i64(ret - 11)))))
        try want.Push(try a.Fmt("mov\tqword ptr {m}, rax", (m: try CallR15(a, layout.CxExitPc))))
        if lumen {
            try want.Push(try a.Fmt("mov\trax, qword ptr {m}", (m: try Disp(a, "rbp", layout.GlintLumenOffset))))
            try want.Push(try a.Fmt("mov\tqword ptr {m}, rax", (m: try CallR15(a, layout.CxLumenFp))))
        }
    }
    try want.Push("mov\trcx, r15")
    try want.Push("call\tqword ptr [rip]")
    if eff.may_throw {
        try want.Push("cmp\trax, -0x2")
        try want.Push(try BranchText(a, "jae", sentinel))
    }
    return want
}

// The bytes that open the exit record, `mov [r15 + exit_fp], rbp`, and the sentinel test's compare.
const CallExitBytes: [4]u8 = [0x49, 0x89, 0x6F, 0x30]
const CallSentinelBytes: [4]u8 = [0x48, 0x83, 0xF8, 0xFE]

// CallPlanted is the code of a frame of `kind` whose body is one call of a shim planted with effects eff: its bytes,
// where the call starts and ends, the return label's offset and the sentinel's.
struct CallPlanted {
    code: []u8
    from: int
    to: int
    ret: int
    sentinel: int
}

// CallPlant emits the planted call in a frame of kind `kind` (Glint through `Glint`'s frame, Helios through a bare
// `Frame`) and finishes it.
CallPlant(a: &Arena, kind: u32, eff: ShimEffects): OutOfMemory!CallPlanted from a {
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(kind)
    f.Prologue(mut code, 1, CallFrameSize)
    s := code.enc.NewLabel()
    from := code.enc.Offset()
    sentinel := if eff.may_throw { some(s) } else { none }
    ret := f.CallShimWith(mut code, ShimId.Exit, eff, sentinel)
    to := code.enc.Offset()
    code.enc.Bind(s)
    code.enc.Ud2()
    f.Tail(mut code)
    code.enc.Finish() else {}
    r := code.enc.LabelOffset(ret) else { -1 }
    t := code.enc.LabelOffset(s) else { -1 }
    return CallPlanted(code: try CallBytes(a, code.enc.Bytes()[0..code.enc.CodeLen()]), from: from, to: to, ret: r, sentinel: t)
}

test "masm J14: on a planted shim of each effect, the exit record precedes exactly the may-collect calls and the sentinel test follows exactly the may-throw ones" (sys: &System) {
    a := sys.arena
    for bits in 0..8 {
        eff := ShimEffects(may_collect: (bits & 1) != 0, may_throw: (bits & 2) != 0, may_run_script: (bits & 4) != 0)
        for kind in [layout.FrameKindGlint, layout.FrameKindHelios] {
            p := try CallPlant(a, kind, eff)
            Assert(p.ret == p.to - (if eff.may_throw { 10 } else { 0 }))
            Assert(HasBytes(p.code, p.from, CallExitBytes[..]) == eff.NeedsExitRecord())
            // The call ends at ret; the sentinel test, when there is one, is the next instruction.
            Assert(HasBytes(p.code, p.ret - 6, b"\xFF\x15\x00\x00\x00\x00"))
            Assert(HasBytes(p.code, p.ret, CallSentinelBytes[..]) == eff.may_throw)
            glint := kind == layout.FrameKindGlint
            want := try CallShimLines(a, eff, glint, p.ret - p.from, p.sentinel - p.from)
            Assert(try CallChecked(sys, p.code, p.from, p.to, want.Items()))
        }
    }
    // A sentinel given to a shim that cannot throw, or missing for one that may, is refused with nothing emitted.
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut code, 1, CallFrameSize)
    at := code.enc.Offset()
    l := code.enc.NewLabel()
    _ = f.CallShim(mut code, ShimId.BarrierSlow, some(l))
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == at)
    var g := Glint.New(a)
    g.Prologue(1, CallFrameSize)
    at2 := g.Offset()
    _ = g.CallShim(ShimId.GenericOp, none)
    Assert(g.Failure() == Fault.BadForm && g.Offset() == at2)
}

test "masm J14: the frozen effects table: script implies throw implies collect; only the barrier's slow path has none" (sys: &System) {
    _ = sys
    var n := 0
    for id in [ShimId.Interrupt, ShimId.StackRangeError, ShimId.DepthRangeError, ShimId.FramePush, ShimId.TierCheck, ShimId.BarrierSlow, ShimId.AllocSlow, ShimId.GenericOp, ShimId.Validate, ShimId.OsrLookup, ShimId.Exit, ShimId.ResumeBaseline, ShimId.RunRay, ShimId.CallNative, ShimId.IcMiss, ShimId.IcInterpret] {
        Assert(Cast[int](id.Slot()) == n)
        n += 1
        e := id.Effects()
        Assert(!e.may_run_script || e.may_throw)
        Assert(!e.may_throw || e.may_collect)
        Assert(e.may_collect == (id != ShimId.BarrierSlow))
    }
    Assert(n == ShimCount)
    Assert(ShimId.GenericOp.Effects().may_run_script && ShimId.RunRay.Effects().may_run_script)
    // A host interrupt's function runs script inside the agent.
    Assert(ShimId.Interrupt.Effects().may_run_script)
    Assert(ShimId.FramePush.Effects().may_throw && !ShimId.FramePush.Effects().may_run_script)
    Assert(ShimId.TierCheck.Effects().may_throw && !ShimId.TierCheck.Effects().may_run_script)
    Assert(!ShimId.Validate.Effects().may_throw)
}

test "masm J12: a call emitted at an unaligned static depth, or before the prologue, is refused at emit time" (sys: &System) {
    a := sys.arena
    s := Label(id: 0)
    var g := Glint.New(a)
    _ = g.CallShim(ShimId.TierCheck, some(g.Exit()))
    Assert(Refused(&g, Fault.BadForm))
    for adj in [-8, -24, 8] {
        g = Glint.New(a)
        g.Prologue(1, CallFrameSize)
        g.AdjustSp(adj)
        at := g.Offset()
        Assert(g.SpOffset() % 16 != 0)
        _ = g.CallShim(ShimId.TierCheck, some(g.Exit()))
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
        g = Glint.New(a)
        g.Prologue(1, CallFrameSize)
        g.AdjustSp(adj)
        c := JsCall(callee: Mem.Plus(Gpr.Rbx, 64), this: Mem.Plus(Gpr.Rbx, 56), args: Mem.Plus(Gpr.Rbx, 72), argc: 0, new_target: none, return_state: Gpr.Rbp, save: Mem.Plus(Gpr.Rbp, -64), sentinel: g.NewLabel())
        _ = g.CallJs(&c)
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
        g = Glint.New(a)
        g.Prologue(1, CallFrameSize)
        g.AdjustSp(adj)
        _ = g.CallGeneric(3, &Operands.New(0, s))
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
    }
    // At the body's depth, and 16 lower, the call is emitted.
    for adj in [0, -16] {
        g = Glint.New(a)
        g.Prologue(1, CallFrameSize)
        g.AdjustSp(adj)
        _ = g.CallShim(ShimId.TierCheck, some(g.Exit()))
        Assert(g.Failure() == Fault.None)
    }
}

test "masm J12: aligned body calls with no shadow space below the fixed slots are refused" (sys: &System) {
    a := sys.arena
    for call in 0..3 {
        var g := Glint.New(a)
        g.Prologue(1, CallFrameSize)
        g.AdjustSp(CallAlign)
        Assert(g.SpOffset() % CallAlign == 0)
        sentinel := g.NewLabel()
        at := g.Offset()
        match call {
            0 { _ = g.CallShim(ShimId.TierCheck, some(sentinel)) }
            1 { _ = g.CallGeneric(3, &Operands.New(0, sentinel)) }
            _ { _ = g.CallJs(&CallGlintJs(0, sentinel)) }
        }
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
    }
}

test "masm R11: a deferred generic path is placed out of line by EmitDeferred, and CallGeneric passes the op and the offset" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.Prologue(1, CallFrameSize)
    exc := g.NewLabel()
    var ops := Operands.New(0x1234, exc)
    ops.cell[1] = Trunc[i32](layout.LumenArgs)
    Assert(ops.ic_site.IsNone() && ops.imm[4] == 0)
    d := g.Defer(7, &ops)
    g.TestCellHigh(ops.cell[1], 0xFFF9_0000, d.entry)
    g.Bind(d.resume)
    body_end := g.Offset()
    g.EmitDeferred()
    slow_end := g.Offset()
    // A second drain places nothing: the queue is empty.
    g.EmitDeferred()
    Assert(g.Offset() == slow_end)
    g.Bind(exc)
    g.Tail()
    try Fin(mut g)
    code := Code(&g)
    // The fast path is the guard alone: the slow path follows the body.
    Assert(At(&g, d.entry) == body_end && At(&g, d.resume) == body_end)
    var want := List[str].New(a)
    try want.Push("mov\tedx, 0x7")
    try want.Push("mov\tr8d, 0x1234")
    // The arguments (5 + 6 bytes), then the sequence, whose ret is 4 + 7 + 4 + 8 + 3 + 6 bytes after its start.
    call := try CallShimLines(a, ShimId.GenericOp.Effects(), true, 4 + 7 + 4 + 8 + 3 + 6, At(&g, exc) - body_end)
    for l in call.Items() {
        try want.Push(l)
    }
    try want.Push(try BranchText(a, "jmp", At(&g, d.resume) - body_end))
    Assert(try CallChecked(sys, code, body_end, slow_end, want.Items()))
}
