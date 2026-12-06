// Why: Verifies Win64 Helios default-entry cold tails root the closure outside Win64 shadow space, balance `js_depth` across `STEP`/`TERM`/`EXC`, and touch guard pages before `RangeError`.
// What: `HeliosColdTestCode`, `HeliosColdTestBuild`, `HeliosColdTestMach`, `HeliosColdTestRoots`, `HeliosColdTestAtCall`, `HeliosColdTestMove`, and cold-path emulation/disassembly tests.
// How: Simulates moving-GC closure relocation at every cold shim call in `CallMach` and checks hot-path home reloading, unwind bounds, and undersized/wrong-mode refusals.

import layout
import oct_heap.word
import oct_platform.cpu
import masm_x64

struct HeliosColdTestCode {
    code: []u8
    prefix: FrameUnwind
    resume: int
    hot: int
    limit: int
    depth: int
    step: int
    calls: [3]int
}

HeliosColdTestBuild(a: &Arena, size: int, osr: bool): (layout.CompileError | OutOfMemory)!HeliosColdTestCode from a {
    var code := HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var f := if osr { Frame.NewHeliosOsr() } else { Frame.New(layout.FrameKindHelios) }
    f.PrologueHeliosDefault(mut code, 5, size)
    f.LoadHeliosDefaultHomes(mut code)
    hot := code.enc.NewLabel()
    code.enc.Bind(hot)
    pcs := f.TailHeliosDefault(mut code) else { fail layout.CompileError.Internal() }
    try code.enc.Finish()
    var calls: [3]int = [-1; 3]
    for i, label in pcs {
        calls[i] = code.enc.LabelOffset(label) else { fail layout.CompileError.Internal() }
    }
    var step := -1
    for r in code.enc.Relocs() {
        if r.kind == masm_x64.RelocKind.SharedStub && r.arg == SharedStubId.EnterRay.Id() {
            step = int(r.at) - 1
        }
    }
    return HeliosColdTestCode(
        code: try CallBytes(a, code.enc.Bytes()[0..code.enc.CodeLen()]), prefix: f.Win64Unwind(),
        resume: code.enc.LabelOffset(f.resume_label) else { fail layout.CompileError.Internal() },
        hot: code.enc.LabelOffset(hot) else { fail layout.CompileError.Internal() },
        limit: code.enc.LabelOffset(f.limit_label) else { fail layout.CompileError.Internal() },
        depth: code.enc.LabelOffset(f.depth_label) else { fail layout.CompileError.Internal() },
        step: step, calls: calls,
    )
}

const HeliosColdTestFpOff: u64 = 0x200
const HeliosColdTestFrame: u64 = CallVmBase + HeliosColdTestFpOff
const HeliosColdTestVmSp: u64 = HeliosColdTestFpOff + u64(layout.LumenHeaderBytes + 2 * layout.LumenCellBytes)
const HeliosColdTestTag: u64 = (1 << layout.LumenArgsOnlyBit) | 7
const HeliosColdTestDepth: int = 5

HeliosColdTestMach(a: &Arena, native: u64, real: u64, depth_limit: int, closure: u64): OutOfMemory!CallMach from a {
    var m := try CallSlowMach(a, native, real)
    // Start at the code object's first instruction, before the native prologue's pushes.
    m.cpu.r[4] = CallRbp + u64(layout.FrameWordBytes)
    m.cpu.r[5] = CallCallerRbp
    m.cpu.r[3] = HeliosColdTestFrame
    m.Put(CallAt(CallCx, layout.CxVmBase), CallVmBase)
    m.Put(CallAt(CallCx, layout.CxLumenFp), HeliosColdTestFpOff)
    m.Put(CallAt(CallCx, layout.CxVmSp), HeliosColdTestVmSp)
    m.Store(CallAt(CallCx, layout.CxJsDepth), u64(HeliosColdTestDepth), 4)
    m.Store(CallAt(CallCx, layout.CxJsDepthLimit), Trunc[u64](depth_limit), 4)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCallerVmSp), CallCallerFp)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCodeRecord), HeliosColdTestTag)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenReturnState), 19)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenArgc), 1)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCallerRealm), CallRealm)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCallee), closure)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenNewTarget), word.Undefined)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenThis), word.False)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenArgs), word.Null)
    // The reserved cell beyond argc is outside the args-only root range.
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenArgs + layout.LumenCellBytes), 0xFEED)
    return m
}

HeliosColdTestRoots(m: &CallMach, closure: u64): bool {
    return m.Word(CallAt(CallRbp, layout.HeliosLumenOffset)) == HeliosColdTestFpOff &&
        m.Word(CallAt(CallRbp, layout.HeliosClosure)) == closure &&
        m.Word(CallAt(CallCx, layout.CxLumenFp)) == HeliosColdTestFpOff &&
        m.Word(CallAt(CallCx, layout.CxVmSp)) == HeliosColdTestVmSp &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallerVmSp)) == CallCallerFp &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCodeRecord)) == HeliosColdTestTag &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenReturnState)) == 19 &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgc)) == 1 &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallerRealm)) == CallRealm &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenCallee)) == closure &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenNewTarget)) == word.Undefined &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenThis)) == word.False &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgs)) == word.Null &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgs + layout.LumenCellBytes)) == 0xFEED
}

HeliosColdTestAtCall(m: &CallMach, pc: int, depth: u64, closure: u64): bool {
    rsp := m.cpu.r[4]
    return m.stop == CallStop.Call && m.at == pc && rsp == CallRbp - depth && rsp % 16 == 0 &&
        rsp + u64(ShimShadowBytes) <= CallAt(CallRbp, layout.HeliosClosure) &&
        m.Word(CallAt(CallCx, layout.CxExitFp)) == CallRbp && m.Word(CallAt(CallCx, layout.CxExitPc)) == Trunc[u64](pc) &&
        Reg(&m.cpu, Gpr.Rax) == Trunc[u64](pc) && Reg(&m.cpu, Gpr.Rcx) == CallCx && HeliosColdTestRoots(m, closure)
}

// Play a collecting Win64 shim: overwrite every shadow word, and rewrite both copies of the closure as a root
// scan would. The live Lumen frame's address remains the same. A later shim must see the relocated slot.
HeliosColdTestMove(m: mut CallMach, closure: u64) {
    for i in 0..(ShimShadowBytes / layout.FrameWordBytes) {
        m.Put(m.cpu.r[4] + Trunc[u64](i * layout.FrameWordBytes), 0xDEAD_0000 + Trunc[u64](i))
    }
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCallee), closure)
    m.Put(CallAt(CallRbp, layout.HeliosClosure), closure)
}

test "A STEP at Helios OSR entry returns control with the original full frame and depth" (sys: &System) {
    b := try HeliosColdTestBuild(sys.arena, CallFrameSize, true)
    closure := word.EncodeObject(7).Must()
    var m := try HeliosColdTestMach(sys.arena, word.Term, CallAt(CallRbp, layout.FrameDescriptor - CallFrameSize), 10, closure)
    m.Put(CallAt(HeliosColdTestFrame, layout.LumenCodeRecord), 7)
    m.Run(b.code, 0, b.hot)
    Assert(m.stop == CallStop.Call && m.at == b.calls[0])
    m.Resume(b.code, u64(InterruptStep), -1)
    Assert(CallLeft(&m, word.Fallback) && m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
    Assert(m.Word(CallAt(HeliosColdTestFrame, layout.LumenCodeRecord)) == 7 &&
        m.Word(CallAt(HeliosColdTestFrame, layout.LumenArgs + layout.LumenCellBytes)) == 0xFEED)
}

test "HX20 default cold J43: limit shims root the closure outside Win64 home space and balance STEP, TERM and EXC" (sys: &System) {
    a := sys.arena
    size := CallFrameSize
    b := try HeliosColdTestBuild(a, size, false)
    closure := word.EncodeObject(7).Must()
    moved := word.EncodeObject(9).Must()
    moved_again := word.EncodeObject(11).Must()
    lowest := CallAt(CallRbp, layout.FrameDescriptor - size)
    depth_addr := CallAt(CallCx, layout.CxJsDepth)
    for reply in [u64(InterruptStep), word.Term, word.Exc] {
        var m := try HeliosColdTestMach(a, 0xFFFF_FFFF_FFFF_FFFF, lowest, 10, closure)
        m.Run(b.code, 0, b.hot)
        Assert(HeliosColdTestAtCall(&m, b.calls[0], 64, closure))
        HeliosColdTestMove(mut m, moved)
        Assert(HeliosColdTestRoots(&m, moved) && m.Load(depth_addr, 4) == u64(HeliosColdTestDepth))
        m.Resume(b.code, reply, b.step)
        if reply == u64(InterruptStep) {
            Assert(m.stop == CallStop.Stop && m.at == b.step && m.cpu.r[5] == CallCallerRbp && m.cpu.r[4] == CallRbp + u64(layout.FrameWordBytes))
            Assert(m.Word(m.cpu.r[4]) == CallReturnAddr)
        } else {
            Assert(CallLeft(&m, reply))
        }
        Assert(m.Load(depth_addr, 4) == u64(HeliosColdTestDepth) && HeliosColdTestRoots(&m, moved))
    }
    for poked in [false, true] {
        // Both a direct stack limit and a failed recheck after a moving interrupt reach the same range-call PC.
        native := if poked { 0xFFFF_FFFF_FFFF_FFFF } else { lowest + 8 }
        var m := try HeliosColdTestMach(a, native, lowest + 8, 10, closure)
        m.Run(b.code, 0, b.hot)
        if poked {
            Assert(HeliosColdTestAtCall(&m, b.calls[0], 64, closure))
            HeliosColdTestMove(mut m, moved)
            m.Resume(b.code, u64(InterruptContinue), b.hot)
        }
        Assert(HeliosColdTestAtCall(&m, b.calls[1], 64, if poked { moved } else { closure }))
        HeliosColdTestMove(mut m, moved_again)
        m.Resume(b.code, word.Exc, b.hot)
        Assert(CallLeft(&m, word.Exc) && m.Word(m.cpu.r[4]) == CallReturnAddr)
        Assert(HeliosColdTestRoots(&m, moved_again) && m.Load(depth_addr, 4) == u64(HeliosColdTestDepth))
    }
    var m := try HeliosColdTestMach(a, 0xFFFF_FFFF_FFFF_FFFF, lowest, 10, closure)
    m.Run(b.code, 0, b.hot)
    Assert(HeliosColdTestAtCall(&m, b.calls[0], 64, closure))
    HeliosColdTestMove(mut m, moved)
    m.Resume(b.code, u64(InterruptContinue), b.resume)
    Assert(m.stop == CallStop.Stop && m.at == b.resume && m.cpu.r[4] == CallAt(CallRbp, layout.FrameDescriptor))
    // At rejoin deliberately poison the temporary cold homes. The hot entry rebuilds both from the Lumen frame.
    m.Put(CallAt(CallRbp, layout.HeliosLumenOffset), 0)
    m.Put(CallAt(CallRbp, layout.HeliosClosure), closure)
    m.Run(b.code, b.resume, b.hot)
    Assert(m.stop == CallStop.Stop && m.at == b.hot && m.cpu.r[4] == lowest && HeliosColdTestRoots(&m, moved))
    Assert(m.Load(depth_addr, 4) == u64(HeliosColdTestDepth + 1))
    m.Run(b.code, b.hot, -1)
    Assert(CallLeft(&m, moved) && m.Load(depth_addr, 4) == u64(HeliosColdTestDepth))
}

test "HX20 default cold J43: a moving interrupt rejoins into a separately rooted depth shim" (sys: &System) {
    a := sys.arena
    size := 4088
    b := try HeliosColdTestBuild(a, size, false)
    lowest := CallAt(CallRbp, layout.FrameDescriptor - size)
    closure := word.EncodeObject(7).Must()
    moved := word.EncodeObject(9).Must()
    moved_again := word.EncodeObject(11).Must()
    var m := try HeliosColdTestMach(a, 0xFFFF_FFFF_FFFF_FFFF, lowest, HeliosColdTestDepth, closure)
    m.Run(b.code, 0, b.hot)
    Assert(HeliosColdTestAtCall(&m, b.calls[0], 64, closure))
    HeliosColdTestMove(mut m, moved)
    m.Resume(b.code, u64(InterruptContinue), b.resume)
    Assert(m.stop == CallStop.Stop && m.at == b.resume && m.cpu.r[4] == CallAt(CallRbp, layout.FrameDescriptor))
    // The early reservation has been released. The later call must initialize its own homes.
    m.Put(CallAt(CallRbp, layout.HeliosLumenOffset), 0)
    m.Put(CallAt(CallRbp, layout.HeliosClosure), closure)
    m.Run(b.code, b.resume, b.hot)
    Assert(HeliosColdTestAtCall(&m, b.calls[2], Trunc[u64](size + layout.FrameWordBytes + ShimShadowBytes), moved))
    HeliosColdTestMove(mut m, moved_again)
    m.Resume(b.code, word.Term, -1)
    Assert(CallLeft(&m, word.Term) && m.Word(m.cpu.r[4]) == CallReturnAddr)
    Assert(HeliosColdTestRoots(&m, moved_again) && m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
}

test "HX20 default cold J16 and J17: shared prefix and depth guard touch precede rooted RangeError (llvm-objdump)" (sys: &System) {
    a := sys.arena
    closure := word.EncodeObject(7).Must()
    for size in [24, 4056, 4072, 4088, 4104] {
        b := try HeliosColdTestBuild(a, size, false)
        Assert(HasBytes(b.code, 0, b"\x55\x48\x89\xE5\x68\x05\x00\x00\x20"))
        Assert(b.prefix.push_rbp == 1 && b.prefix.set_rbp == 4 && b.prefix.descriptor == 9 && b.prefix.stack_bytes == size)
        Assert(b.prefix.allocation > b.resume && b.prefix.allocation < b.hot)
        touch := size == 4072 || size == 4088
        Assert(HasBytes(b.code, b.depth, b"\x41\xFF\x4F\x20"))
        Assert(HasBytes(b.code, b.depth + 4, b"\x85\x04\x24") == touch)
        lowest := CallAt(CallRbp, layout.FrameDescriptor - size)
        var m := try HeliosColdTestMach(a, lowest, lowest, HeliosColdTestDepth, closure)
        m.Run(b.code, 0, b.hot)
        Assert(HeliosColdTestAtCall(&m, b.calls[2], Trunc[u64](size + layout.FrameWordBytes + ShimShadowBytes), closure))
        Assert(m.Load(CallAt(CallCx, layout.CxJsDepth), 4) == u64(HeliosColdTestDepth))
        m.Resume(b.code, word.Exc, -1)
        Assert(CallLeft(&m, word.Exc))

        if size != 4088 {
            continue
        }
        homes := ["mov\trax, rbx", "sub\trax, qword ptr [r15 + 0x28]", "mov\tqword ptr [rbp - 0x10], rax",
            "mov\trax, qword ptr [rbx + 0x28]", "mov\tqword ptr [rbp - 0x18], rax"]
        limit := try CallListing(sys, b.code, b.limit, b.limit + 23)
        if lines := limit {
            want := ["sub\trsp, 0x38", homes[0], homes[1], homes[2], homes[3], homes[4]]
            Assert(SameListing(sys, lines.Items(), want[..]))
        }
        depth := try CallListing(sys, b.code, b.depth, b.depth + 30)
        if lines := depth {
            want := ["dec\tdword ptr [r15 + 0x20]", "test\tdword ptr [rsp], eax", "sub\trsp, 0x20",
                homes[0], homes[1], homes[2], homes[3], homes[4]]
            Assert(SameListing(sys, lines.Items(), want[..]))
        }
    }
    // The prospective subtraction underflows at this emulator address. Do not run the large-frame probe, but
    // still publish a rooted stack RangeError call entirely inside the early reserve.
    b := try HeliosColdTestBuild(a, 0x7FFF_FFE8, false)
    moved := word.EncodeObject(9).Must()
    real := CallRbp - 4096
    for native in [real, 0xFFFF_FFFF_FFFF_FFFF] {
        var m := try HeliosColdTestMach(a, native, real, 10, closure)
        m.Run(b.code, 0, b.hot)
        if native != real {
            Assert(HeliosColdTestAtCall(&m, b.calls[0], 64, closure))
            HeliosColdTestMove(mut m, moved)
            m.Resume(b.code, u64(InterruptContinue), b.hot)
        }
        Assert(HeliosColdTestAtCall(&m, b.calls[1], 64, if native == real { closure } else { moved }))
        m.Resume(b.code, word.Exc, b.hot)
        Assert(CallLeft(&m, word.Exc) && m.Word(m.cpu.r[4]) == CallReturnAddr)
    }
}

test "HX20 default cold refuses undersized or wrong-mode prologues and tails" (sys: &System) {
    a := sys.arena
    for k in [layout.FrameKindHelios, layout.FrameKindGlint] {
        var code := masm_x64.Asm.New(a)
        var f := Frame.New(k)
        f.PrologueHeliosDefault(mut code, 1, if k == layout.FrameKindGlint { 24 } else { 8 })
        Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == 0)
    }
    for witness in [false, true] {
        var code := masm_x64.Asm.New(a)
        var f := Frame.New(layout.FrameKindHelios)
        f.PrologueHeliosDefault(mut code, 1, 24)
        at := code.enc.Offset()
        if witness {
            f.TailWitness(mut code)
        } else {
            f.Tail(mut code)
        }
        Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == at)
    }
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut code, 1, 24)
    at := code.enc.Offset()
    Assert(f.TailHeliosDefault(mut code).IsNone())
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == at)
}
