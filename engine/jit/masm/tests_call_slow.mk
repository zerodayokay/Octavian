// Why: Verifies frame prologue slow paths (`limit_slow`, `depth_slow`) maintain stack alignment, publish exit records, handle `InterruptStep` detours to `EnterRay`, and probe/report `RangeError`.
// What: `CallSlowLines`, `CallSlowCode`, `CallSlowBuild`, `CallSlowMach`, `CallLeft`, and tests for `limit_slow`, `depth_slow`, large-frame underflow, and reserved descriptor kind refusal.
// How: Emulates `limit_slow` and `depth_slow` in `CallMach` across poke, `STEP`, sentinel, and `stack_limit` boundaries and checks `llvm-objdump` listings.

import layout
import oct_heap.word
import masm_x64

// The caller's rbp and return address the test plants above the frame.
const CallCallerRbp: u64 = 0x0123_4567
const CallReturnAddr: u64 = 0x0BAD_C0DE

// The exit record and call of a prologue slow path with no lumen_fp store, as llvm-objdump prints it (24 bytes
// from the record's start to the return address).
CallSlowShimLines(a: &Arena into w, w: mut List[str], sentinel: ?int): OutOfMemory!void {
    eff := ShimEffects(may_collect: true, may_throw: sentinel.IsSome(), may_run_script: false)
    lines := try CallShimLines(a, eff, false, 4 + 7 + 4 + 3 + 6, sentinel else { 0 })
    for l in lines.Items() {
        try w.Push(l)
    }
}

// CallSlowLines pushes the finished g's `limit_slow` and `depth_slow` for a frame of fs bytes as llvm-objdump
// prints them, the comments stripped (CallStrip), onto w.
CallSlowLines(a: &Arena into w, w: mut List[str], g: &Glint, fs: int): OutOfMemory!void {
    native := try Disp(a, "r15", layout.CxNativeLimit)
    stack := try Disp(a, "r15", layout.CxStackLimit)
    depth := try Disp(a, "r15", layout.CxJsDepth)
    // LimitSlow's own labels follow the prologue's four: real, leave, step.
    real := masm_x64.Label(id: g.frame.exit_label.id + 1)
    leave := masm_x64.Label(id: g.frame.exit_label.id + 2)
    step := masm_x64.Label(id: g.frame.exit_label.id + 3)
    range := masm_x64.Label(id: g.frame.exit_label.id + 4)
    tail := ["lea\trsp, [rbp]", "pop\trbp", "ret"]
    try w.Push(try a.Fmt("sub\trsp, {k}", (k: try HexStr(a, i64(ShimShadowBytes + layout.FrameWordBytes)))))
    try w.Push(try a.Fmt("cmp\tqword ptr {native}, -0x1", (native)))
    try w.Push(try BranchText(a, "jne", At(g, real)))
    try CallSlowShimLines(a, w, some(At(g, leave)))
    try w.Push(try a.Fmt("cmp\trax, {k}", (k: try HexStr(a, i64(InterruptStep)))))
    try w.Push(try BranchText(a, "je", At(g, step)))
    try w.Push(try a.Fmt("lea\trax, {m}", (m: try Disp(a, "rbp", layout.FrameDescriptor - fs))))
    try w.Push(try a.Fmt("cmp\trax, qword ptr {stack}", (stack)))
    try w.Push(try BranchText(a, "jb", At(g, range)))
    try w.Push("add\trsp, 0x28")
    try w.Push(try BranchText(a, "jmp", At(g, g.frame.resume_label)))
    try CallSlowShimLines(a, w, none)
    for l in tail {
        try w.Push(l)
    }
    // STEP exit: the frame torn down, then the SharedStub jmp, unrelocated, to the end of its instruction.
    try w.Push(tail[0])
    try w.Push(tail[1])
    try w.Push(try BranchText(a, "jmp", At(g, g.frame.depth_label)))
    // depth_slow.
    try w.Push(try a.Fmt("dec\tdword ptr {depth}", (depth)))
    try w.Push(try a.Fmt("sub\trsp, {k}", (k: try HexStr(a, i64(ShimShadowBytes)))))
    try CallSlowShimLines(a, w, none)
    for l in tail {
        try w.Push(l)
    }
}

// CallSlowCode is a finished frame of `kind` (prologue and tail): its code and the slow paths' offsets.
struct CallSlowCode {
    code: []u8
    limit: int
    resume: int
    depth: int
    stub: int
}

CallSlowBuild(a: &Arena, kind: u32, size: int, body_adjust: int): OutOfMemory!CallSlowCode from a {
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(kind)
    f.Prologue(mut code, 5, size)
    f.AdjustSp(mut code, body_adjust)
    f.Tail(mut code)
    code.enc.Finish() else {}
    var stub := -1
    for r in code.enc.Relocs() {
        if r.kind == masm_x64.RelocKind.SharedStub && r.arg == SharedStubId.EnterRay.Id() {
            // The site is the jmp's rel32; the jmp starts one byte before it.
            stub = Cast[int](r.at) - 1
        }
    }
    limit := code.enc.LabelOffset(f.limit_label) else { -1 }
    resume := code.enc.LabelOffset(f.resume_label) else { -1 }
    depth := code.enc.LabelOffset(f.depth_label) else { -1 }
    return CallSlowCode(code: try CallBytes(a, code.enc.Bytes()[0..code.enc.CodeLen()]), limit: limit, resume: resume, depth: depth, stub: stub)
}

// CallSlowMach is the machine at limit_slow: rsp at rbp - 8, the caller's rbp and return address above rbp, the
// poke word and stack_limit as given.
CallSlowMach(a: &Arena, native_limit: u64, stack_limit: u64): OutOfMemory!CallMach from a {
    var m := try CallMachNew(a)
    m.Put(CallRbp, CallCallerRbp)
    m.Put(CallRbp + 8, CallReturnAddr)
    m.Put(CallAt(CallCx, layout.CxNativeLimit), native_limit)
    m.Put(CallCx + Cast[u64](layout.CxStackLimit), stack_limit)
    m.cpu.r[15] = CallCx
    m.cpu.r[5] = CallRbp
    m.cpu.r[4] = CallRbp - 8
    return m
}

// CallLeft is true when m left the frame by the short tail with rax = v: rbp the caller's, rsp above the return
// address.
CallLeft(m: &CallMach, v: u64): bool {
    return m.stop == CallStop.Cpu && m.cpu.halt == Halt.Ret && m.cpu.r[0] == v && m.cpu.r[5] == CallCallerRbp && m.cpu.r[4] == CallRbp + 8
}

test "masm 3.9, J44: limit_slow on the emulator: an aligned interrupt call, STEP's exit to EnterRay, a sentinel's leave, the resume and the RangeError" (sys: &System) {
    a := sys.arena
    b := try CallSlowBuild(a, layout.FrameKindGlint, CallFrameSize, 0)
    Assert(b.stub > b.limit && b.stub < b.depth)
    lowest := CallRbp - 8 - Cast[u64](CallFrameSize)
    for answer in [Cast[u64](InterruptStep), Cast[u64](InterruptContinue), word.Term, word.Exc] {
        var m := try CallSlowMach(a, 0xFFFF_FFFF_FFFF_FFFF, 0)
        m.Run(b.code, b.limit, b.stub)
        // The interrupt shim's call: rsp 16-aligned with its shadow space inside the reserve (rbp - 48), the exit
        // record naming this frame and the return address, cx in rcx.
        Assert(m.stop == CallStop.Call && m.cpu.r[4] == CallRbp - 48 && m.cpu.r[4] % 16 == 0)
        Assert(m.Word(CallCx + Cast[u64](layout.CxExitFp)) == CallRbp && m.Word(CallCx + Cast[u64](layout.CxExitPc)) == Cast[u64](m.at))
        Assert(Reg(&m.cpu, Gpr.Rcx) == CallCx && m.Word(CallCx + Cast[u64](layout.CxLumenFp)) == 0)
        cont := answer == Cast[u64](InterruptContinue)
        m.Resume(b.code, answer, if cont { b.resume } else { b.stub })
        if answer == Cast[u64](InterruptStep) {
            // Torn down to the caller's return address, then the jmp to EnterRay.
            Assert(m.stop == CallStop.Stop && m.cpu.r[5] == CallCallerRbp && m.cpu.r[4] == CallRbp + 8)
        } else if answer == Cast[u64](InterruptContinue) {
            // stack_limit 0 is below the frame: the prologue resumes with rax its lowest address.
            Assert(m.stop == CallStop.Stop && m.at == b.resume && m.cpu.r[0] == lowest && m.cpu.r[4] == CallRbp - 8)
        } else {
            Assert(CallLeft(&m, answer))
        }
    }
    // Not poked, but below stack_limit: the RangeError shim, aligned, and its EXC goes back by the short tail.
    var m := try CallSlowMach(a, lowest + 0x100, lowest + 8)
    m.Run(b.code, b.limit, b.stub)
    Assert(m.stop == CallStop.Call && m.cpu.r[4] % 16 == 0 && m.Word(CallCx + Cast[u64](layout.CxExitFp)) == CallRbp)
    m.Resume(b.code, word.Exc, b.stub)
    Assert(CallLeft(&m, word.Exc))
    // A stub frame (an adapter's) has no STEP exit: no EnterRay site, and the answer 1 goes on to the limit check.
    s := try CallSlowBuild(a, layout.FrameKindStub, CallFrameSize, 0)
    Assert(s.stub == -1)
    var n := try CallSlowMach(a, 0xFFFF_FFFF_FFFF_FFFF, 0)
    n.Run(s.code, s.limit, s.resume)
    n.Resume(s.code, Cast[u64](InterruptStep), s.resume)
    Assert(n.stop == CallStop.Stop)

    // A large frame at the exact real limit rejoins before the probe, with the original rsp restored.
    size := 4104
    l := try CallSlowBuild(a, layout.FrameKindGlint, size, 0)
    bottom := CallRbp - 8 - Cast[u64](size)
    var p := try CallSlowMach(a, bottom + 8, bottom)
    p.Run(l.code, l.limit, l.resume)
    Assert(p.stop == CallStop.Stop && p.cpu.r[0] == bottom && p.cpu.r[4] == CallRbp - 8)
    p.Run(l.code, l.resume, l.depth)
    Assert(p.stop == CallStop.Stop && p.cpu.r[4] == bottom)
}

test "masm 3.9: a frame larger than the current stack address reaches RangeError without probing" (sys: &System) {
    a := sys.arena
    b := try CallSlowBuild(a, layout.FrameKindGlint, 0x7FFF_FFE8, 0)
    Assert(b.resume > 0 && b.stub > b.limit)
    for native_limit in [CallRbp - 4096, 0xFFFF_FFFF_FFFF_FFFF] {
        var m := try CallSlowMach(a, native_limit, CallRbp - 4096)
        m.cpu.r[5] = CallCallerRbp
        m.cpu.r[4] = CallRbp + 8
        m.Run(b.code, 0, b.resume)
        Assert(m.stop == CallStop.Call && m.cpu.r[4] == CallRbp - 48)
        if native_limit == 0xFFFF_FFFF_FFFF_FFFF {
            m.Resume(b.code, Cast[u64](InterruptContinue), b.resume)
            Assert(m.stop == CallStop.Call && m.cpu.r[4] == CallRbp - 48)
        }
        m.Resume(b.code, word.Exc, b.resume)
        Assert(CallLeft(&m, word.Exc))
    }
}

test "masm 3.9: depth_slow on the emulator takes the increment back, calls the RangeError shim aligned, and leaves with its EXC" (sys: &System) {
    a := sys.arena
    // The branch was emitted before this body-only adjustment changed the emitter's static depth.
    b := try CallSlowBuild(a, layout.FrameKindHelios, CallFrameSize, -8)
    Assert(b.depth >= 0)
    var m := try CallSlowMach(a, 0, 0)
    body := CallRbp - 8 - Cast[u64](CallFrameSize)
    m.cpu.r[4] = body
    m.Store(CallCx + Cast[u64](layout.CxJsDepth), 5, 4)
    m.Run(b.code, b.depth, -1)
    Assert(m.stop == CallStop.Call && m.cpu.r[4] == body - 32 && m.cpu.r[4] % 16 == 0)
    Assert(m.Load(CallCx + Cast[u64](layout.CxJsDepth), 4) == 4)
    Assert(m.Word(CallCx + Cast[u64](layout.CxExitFp)) == CallRbp)
    m.Resume(b.code, word.Exc, -1)
    Assert(CallLeft(&m, word.Exc))
}

test "masm J17: depth_slow touches the frame bottom before a near-page frame's shadow space and return address" (sys: &System) {
    for size in [4056, 4072, 4088, 4104] {
        a := sys.arena
        b := try CallSlowBuild(a, layout.FrameKindHelios, size, 0)
        Assert(b.depth >= 0)
        // DEC is followed by the guard touch only when the frame and shim call pay more than a page together.
        Assert(HasBytes(b.code, b.depth, b"\x41\xFF\x4F\x20"))
        Assert(HasBytes(b.code, b.depth + 4, b"\x85\x04\x24") == (size == 4072 || size == 4088))
        var m := try CallSlowMach(a, 0, 0)
        body := CallRbp - 8 - Cast[u64](size)
        m.cpu.r[4] = body
        m.Store(CallCx + Cast[u64](layout.CxJsDepth), 5, 4)
        m.Run(b.code, b.depth, -1)
        Assert(m.stop == CallStop.Call && m.cpu.r[4] == body - 32 && m.cpu.r[4] % 16 == 0)
        m.Resume(b.code, word.Exc, -1)
        Assert(CallLeft(&m, word.Exc))
    }
}

test "masm R4: descriptor kind 7, the spare kind, is refused at emission" (sys: &System) {
    a := sys.arena
    Assert(Descriptor(7, 0).IsNone() && Descriptor(7, 5).IsNone())
    Assert(Descriptor(layout.FrameKindWasm, 5).IsSome())
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(7)
    f.Prologue(mut code, 0, 8)
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == 0)
}
