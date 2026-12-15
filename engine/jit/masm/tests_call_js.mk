// Why: Verifies `CallJs`, `EmitJsPushSlow`, and agent-local `tier_budget` overlay dispatch match expected disassembly, shortest encodings, stack alignment, and runtime behavior.
// What: Fixture helpers (`CallJsLines`, `CallJsBuild`, `CallJsMach`, `CallFrameWritten`) and tests for Glint/Helios JS call listings, argument/frame refusals, VM stack retries, and overlay dispatch.
// How: Compares `llvm-objdump` and `llvm-mc` output against expected listings from layout constants and executes call, slow-path, and overlay paths in `CallMach`.

import layout
import oct_heap.word
import masm_x64

// The test's memory map inside the emulator's window: the Cx (r15), the cage (r14), the code table, the VM stack's
// base, the realm record, and the native frame's base (rbp).
const CallCx: u64 = CallMemBase + 0x1000
const CallCage: u64 = CallMemBase + 0x2000
const CallTable: u64 = CallMemBase + 0x3000
const CallVmBase: u64 = CallMemBase + 0x4000
const CallRealm: u64 = CallMemBase + 0x5000
const CallBudget: u64 = CallMemBase + 0x6000
const CallRbp: u64 = CallMemBase + 0xF000
const CallCalleeRealm: u64 = CallRealm + 0x1000
const CallOverlayAddr: u64 = 0xCAFE_0000

// The test frame's size: Glint's fixed slots and one scratch slot (rbp - 16 to rbp - 64) and the 32 bytes
// of shadow space at its bottom.
const CallFrameSize: int = 56 + ShimShadowBytes

// The callee: cage index 4, function index 3 with A = 2 and R = 5, entry address 0xC0DE_0000.
const CallClosureIndex: u64 = 4
const CallFnIndex: u64 = 3
const CallA: u64 = 2
const CallR: u64 = 5
const CallEntryAddr: u64 = 0xC0DE_0000

// The caller's Lumen frame at VM offset 0x100, the VM top at 0x200.
const CallCallerFp: u64 = 0x100
const CallTop: u64 = 0x200
const CallSitePc: u32 = 0x1234

// The Glint caller's operands: the closure in its register 0, `this`, the arguments from register 1; its save slot.
CallGlintJs(argc: int, sentinel: Label): JsCall {
    return JsCall(
        callee: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenArgs)), this: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenThis)),
        args: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenArgs + layout.LumenCellBytes)), argc: argc, new_target: none,
        call_pc: CallSitePc, save: Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintScratch)), sentinel: sentinel,
    )
}

// CallQword is `qword ptr [base + d]`.
CallQword(a: &Arena, base: str, d: int): OutOfMemory!str from a {
    return try a.Fmt("qword ptr {m}", (m: try Disp(a, base, d)))
}

// CallJsLines is the default JS call sequence for a frame of `kind` as llvm-objdump prints it, the branches to `slow`,
// `overlay_hit` (right before `call rcx`), and `sentinel` (offsets in the listing).
CallJsLines(a: &Arena, glint: bool, callee: int, this: int, args: int, argc: int, nt: ?int, save: int, slow: int, overlay_hit: int, sentinel: int): OutOfMemory!List[str] from a {
    var w := List[str].New(a)
    try w.Push(try a.Fmt("mov\tr10, {m}", (m: try CallQword(a, "rbx", callee))))
    try w.Push("mov\teax, r10d")
    try w.Push(try a.Fmt("mov\teax, dword ptr [r14 + 8*rax + {d}]", (d: try HexStr(a, i64(layout.ClosureFunctionIndex)))))
    try w.Push(try a.Fmt("and\teax, {k}", (k: try HexStr(a, i64(layout.DescriptorIndexMask)))))
    try w.Push("mov\tr8d, eax")
    try w.Push(try a.Fmt("shl\tr8, {k}", (k: try HexStr(a, i64(layout.CodeEntryShift)))))
    try w.Push(try a.Fmt("add\tr8, {m}", (m: try CallQword(a, "r15", layout.CxCodeTable))))
    try w.Push(try a.Fmt("movzx\tecx, word ptr {m}", (m: try Disp(a, "r8", layout.CodeEntryArity))))
    if argc > 0 {
        try w.Push(try a.Fmt("mov\tedx, {k}", (k: try HexStr(a, i64(argc)))))
        try w.Push("cmp\tecx, edx")
        try w.Push("cmovb\tecx, edx")
    }
    try w.Push(try a.Fmt("movzx\tedx, word ptr {m}", (m: try Disp(a, "r8", layout.CodeEntryRegs))))
    try w.Push("add\tecx, edx")
    try w.Push(try a.Fmt("mov\tr9, {m}", (m: try CallQword(a, "r15", layout.CxVmSp))))
    try w.Push(try a.Fmt("lea\trdx, [r9 + 8*rcx + {d}]", (d: try HexStr(a, i64(layout.LumenHeaderBytes)))))
    try w.Push(try a.Fmt("cmp\trdx, {m}", (m: try CallQword(a, "r15", layout.CxVmLimit))))
    try w.Push(try BranchText(a, "ja", slow))
    try w.Push(try a.Fmt("mov\tr11, {m}", (m: try CallQword(a, "r15", layout.CxVmBase))))
    try w.Push("add\tr11, r9")
    try CallCopyLines(a, mut w, "r15", layout.CxLumenFp, layout.LumenCallerVmSp)
    try w.Push(try a.Fmt("mov\tdword ptr {m}, eax", (m: try Disp(a, "r11", layout.LumenCodeRecord))))
    try w.Push(try a.Fmt("mov\tdword ptr {m}, 0x2", (m: try Disp(a, "r11", layout.LumenCodeRecord + layout.ValueHighHalf))))
    try w.Push(try a.Fmt("mov\t{m}, {pc}", (m: try CallQword(a, "r11", layout.LumenReturnState), pc: try HexStr(a, i64(CallSitePc)))))
    try w.Push(try a.Fmt("mov\t{m}, {k}", (m: try CallQword(a, "r11", layout.LumenArgc), k: try HexStr(a, i64(argc)))))
    try CallCopyLines(a, mut w, "r15", layout.CxRealm, layout.LumenCallerRealm)
    try w.Push(try a.Fmt("mov\t{m}, r10", (m: try CallQword(a, "r11", layout.LumenCallee))))
    if d := nt {
        try CallCopyLines(a, mut w, "rbx", d, layout.LumenNewTarget)
    } else {
        try w.Push(try a.Fmt("movabs\trcx, {k}", (k: try HexStr(a, Trunc[i64](word.Undefined)))))
        try w.Push(try a.Fmt("mov\t{m}, rcx", (m: try CallQword(a, "r11", layout.LumenNewTarget))))
    }
    try CallCopyLines(a, mut w, "rbx", this, layout.LumenThis)
    for i in 0..argc {
        try CallCopyLines(a, mut w, "rbx", args + 8 * i, layout.LumenArgs + 8 * i)
    }
    try w.Push(try a.Fmt("mov\t{m}, rdx", (m: try CallQword(a, "r15", layout.CxVmSp))))
    try w.Push(try a.Fmt("mov\t{m}, r9", (m: try CallQword(a, "r15", layout.CxLumenFp))))
    try w.Push(try a.Fmt("mov\t{m}, r9", (m: try CallQword(a, "rbp", save))))
    try w.Push("mov\trbx, r11")
    // Bounded overlay load + test + short branch + fallback load + indirect call.
    fallback := overlay_hit - 4
    try w.Push(try a.Fmt("mov\trcx, {m}", (m: try CallQword(a, "r15", layout.CxTierBudget))))
    try w.Push("test\trcx, rcx")
    try w.Push(try BranchText(a, "je", fallback))
    try w.Push("cmp\teax, dword ptr [rcx - 0x40]")
    try w.Push(try BranchText(a, "jae", fallback))
    try w.Push(try a.Fmt("shl\trax, {k}", (k: try HexStr(a, i64(layout.BudgetEntryShift)))))
    try w.Push(try a.Fmt("mov\trcx, qword ptr [rcx + rax + {d}]", (d: try HexStr(a, i64(layout.BudgetOverlay)))))
    try w.Push("test\trcx, rcx")
    try w.Push(try BranchText(a, "jne", overlay_hit))
    try w.Push(try a.Fmt("mov\trcx, {m}", (m: try CallQword(a, "r8", layout.CodeEntryAddr))))
    try w.Push("call\trcx")
    // The pop.
    try w.Push(try a.Fmt("mov\trcx, {m}", (m: try CallQword(a, "rbp", save))))
    try w.Push(try a.Fmt("mov\trdx, {m}", (m: try CallQword(a, "r15", layout.CxVmBase))))
    try w.Push(try a.Fmt("mov\tr8, qword ptr [rdx + rcx + {d}]", (d: try HexStr(a, i64(layout.LumenCallerRealm)))))
    try w.Push(try a.Fmt("mov\t{m}, r8", (m: try CallQword(a, "r15", layout.CxRealm))))
    try w.Push(try a.Fmt("mov\t{m}, rcx", (m: try CallQword(a, "r15", layout.CxVmSp))))
    try w.Push(try a.Fmt("mov\trcx, {m}", (m: try CallQword(a, "rbp", layout.GlintLumenOffset))))
    if !glint {
        try w.Push(try a.Fmt("btr\trcx, {k}", (k: try HexStr(a, i64(layout.HeliosNotOwnLumenBit)))))
    }
    try w.Push(try a.Fmt("mov\t{m}, rcx", (m: try CallQword(a, "r15", layout.CxLumenFp))))
    if glint {
        try w.Push("lea\trbx, [rdx + rcx]")
    }
    try w.Push("cmp\trax, -0x2")
    try w.Push(try BranchText(a, "jae", sentinel))
    return w
}

// CallCopyLines is the copy of the word at [base + from] into the callee's cell at d, through rcx.
CallCopyLines(a: &Arena into w, w: mut List[str], base: str, from: int, d: int): OutOfMemory!void {
    try w.Push(try a.Fmt("mov\trcx, {m}", (m: try CallQword(a, base, from))))
    try w.Push(try a.Fmt("mov\t{m}, rcx", (m: try CallQword(a, "r11", d))))
}

test "masm 3.8: the JS default-form call decodes as 3.8's sequence in a Glint and a Helios frame, each the shortest form (llvm-objdump, llvm-mc)" (sys: &System) {
    a := sys.arena
    // Glint: two arguments, [[Call]].
    var g := Glint.New(a)
    g.Prologue(1, CallFrameSize)
    exc := g.NewLabel()
    c := CallGlintJs(2, exc)
    from := g.Offset()
    ret := g.CallJs(&c)
    to := g.Offset()
    retry := g.slow.Items()[0].resume
    entry := g.slow.Items()[0].entry
    g.EmitDeferred()
    g.Marked(exc)
    g.Tail()
    try Fin(mut g)
    code := Code(&g)
    Assert(At(&g, retry) == from && At(&g, ret) < to)
    args := layout.LumenArgs + layout.LumenCellBytes
    want := try CallJsLines(a, true, layout.LumenArgs, layout.LumenThis, args, 2, none, layout.GlintScratch, At(&g, entry) - from, At(&g, ret) - from - 2, At(&g, exc) - from)
    Assert(try CallChecked(sys, code, from, to, want.Items()))
    // Helios: no argument, `new_target` from a cell, the pop's bit 63 cleared and no rbx reload; the slow path placed
    // by the caller.
    var hc := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut hc, 1, CallFrameSize + CallAlign)
    s := hc.enc.NewLabel()
    hj := JsCall(
        callee: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenCallee)), this: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenThis)),
        args: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenArgs)), argc: 0, new_target: some(Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenNewTarget))),
        call_pc: CallSitePc, save: Mem.Plus(Gpr.Rbp, Trunc[i32](layout.HeliosFastArg4)), sentinel: s,
    )
    hfrom := hc.enc.Offset()
    site := f.CallJs(mut hc, &hj)
    hto := hc.enc.Offset()
    hc.enc.Ud2()
    f.EmitJsPushSlow(mut hc, &site.slow)
    hc.enc.Bind(s)
    hc.enc.Ud2()
    f.Tail(mut hc)
    hc.enc.Finish() else {
        Assert(false)
        return
    }
    hcode := hc.enc.Bytes()[0..hc.enc.CodeLen()]
    hslow := hc.enc.LabelOffset(site.slow.entry) else { -1 }
    hret := hc.enc.LabelOffset(site.ret) else { -1 }
    hs := hc.enc.LabelOffset(s) else { -1 }
    hwant := try CallJsLines(a, false, layout.LumenCallee, layout.LumenThis, layout.LumenArgs, 0, some(layout.LumenNewTarget), layout.HeliosFastArg4, hslow - hfrom, hret - hfrom - 2, hs - hfrom)
    Assert(try CallChecked(sys, hcode, hfrom, hto, hwant.Items()))
    var m := try CallJsMach(a, 0, CallNeeded(0))
    caller := CallVmBase + CallCallerFp
    m.Put(caller + Cast[u64](layout.LumenCallee), CallClosureWord())
    m.Put(caller + Cast[u64](layout.LumenNewTarget), CallClosureWord())
    m.Put(CallAt(CallRbp, layout.HeliosLumenOffset), CallCallerFp | (1 << 63))
    m.cpu.r[4] -= Cast[u64](CallAlign)
    m.Run(hcode, hfrom, hs)
    Assert(m.stop == CallStop.Call && m.target == CallEntryAddr)
    Assert(m.Word(CallVmBase + CallTop + Cast[u64](layout.LumenNewTarget)) == CallClosureWord())
    m.cpu.r[3] = 0xDEAD
    m.Put(CallCx + Cast[u64](layout.CxRealm), CallCalleeRealm)
    m.Resume(hcode, 42, hs)
    Assert(m.stop == CallStop.Cpu && m.cpu.halt == Halt.Trap && m.cpu.r[0] == 42)
    Assert(m.Word(CallCx + Cast[u64](layout.CxLumenFp)) == CallCallerFp)
    Assert(m.Word(CallCx + Cast[u64](layout.CxRealm)) == CallRealm)
    Assert(m.cpu.r[3] == 0xDEAD && m.cpu.r[5] == CallRbp && m.cpu.r[14] == CallCage && m.cpu.r[15] == CallCx)
}

test "masm 3.8: a JS call's source, save slot, argument count or frame kind that the sequence cannot use is refused" (sys: &System) {
    a := sys.arena
    for k in 0..10 {
        var g := Glint.New(a)
        g.Prologue(1, CallFrameSize)
        var c := CallGlintJs(1, g.NewLabel())
        match k {
            0 { c.callee = Mem.Plus(Gpr.R9, 0) }
            1 { c.args = Mem.Indexed(Gpr.Rbx, Gpr.Rcx, Scale.S8, 0) }
            2 { c.save = Mem.Plus(Gpr.Rbx, 64) }
            3 { c.argc = -1 }
            4 { c.argc = JsCallMaxArgs + 1 }
            5 { c.new_target = some(Mem.Plus(Gpr.Rdx, 0)) }
            6 {
                c.argc = 2
                c.args.disp = 0x7FFF_FFF8
            }
            7 { c.save.disp = Trunc[i32](layout.GlintIcTable) }
            8 { c.save.disp -= Trunc[i32](CallAlign) }
            _ { c.save.disp -= 1 }
        }
        at := g.Offset()
        _ = g.CallJs(&c)
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
    }
    // A frame kind that makes no JS call (a stub frame), and a call before the prologue.
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindStub)
    f.Prologue(mut code, 1, CallFrameSize)
    at := code.enc.Offset()
    sl := code.enc.NewLabel()
    _ = f.CallJs(mut code, &CallGlintJs(0, sl))
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == at)
    var g := Glint.New(a)
    gl := g.NewLabel()
    _ = g.CallJs(&CallGlintJs(0, gl))
    Assert(Refused(&g, Fault.BadForm))
}

// CallJsCode is a finished Glint frame whose body is one CallJs with argc arguments: the code, the retry offset (the
// sequence's start) and the sentinel's.
struct CallJsCode {
    code: []u8
    retry: int
    sentinel: int
}

CallJsBuild(a: &Arena, argc: int): Failed!CallJsCode from a {
    var g := Glint.New(a)
    g.Prologue(1, CallFrameSize)
    exc := g.NewLabel()
    c := CallGlintJs(argc, exc)
    _ = g.CallJs(&c)
    retry := g.slow.Items()[0].resume
    // The fall-through marker, the out-of-line slow path, then the sentinel target.
    g.code.enc.Ud2()
    g.EmitDeferred()
    g.Marked(exc)
    g.Tail()
    try Fin(mut g)
    return CallJsCode(code: try CallBytes(a, Code(&g)), retry: At(&g, retry), sentinel: At(&g, exc))
}

// CallJsMach is the machine and memory at the call: the Cx, the closure and its function entry, the caller's frame
// with the closure in register 0, `this` and the arguments 0xA0 + i, and the native frame whose Lumen slot holds the
// caller's offset.
CallJsMach(a: &Arena, argc: int, vm_limit: u64): OutOfMemory!CallMach from a {
    var m := try CallMachNew(a)
    m.Put(CallCx + Cast[u64](layout.CxVmSp), CallTop)
    m.Put(CallCx + Cast[u64](layout.CxVmLimit), vm_limit)
    m.Put(CallCx + Cast[u64](layout.CxVmBase), CallVmBase)
    m.Put(CallCx + Cast[u64](layout.CxCodeTable), CallTable)
    m.Put(CallCx + Cast[u64](layout.CxTierBudget), CallBudget)
    m.Store(CallBudget - 64, 16, 4)
    m.Put(CallCx + Cast[u64](layout.CxLumenFp), CallCallerFp)
    m.Put(CallCx + Cast[u64](layout.CxRealm), CallRealm)
    m.Store(CallCage + CallClosureIndex * 8 + Cast[u64](layout.ClosureFunctionIndex), CallFnIndex, 4)
    entry := CallTable + CallFnIndex * Cast[u64](layout.CodeEntryBytes)
    m.Store(entry + Cast[u64](layout.CodeEntryArity), CallA, 2)
    m.Store(entry + Cast[u64](layout.CodeEntryRegs), CallR, 2)
    m.Put(entry + Cast[u64](layout.CodeEntryAddr), CallEntryAddr)
    caller := CallVmBase + CallCallerFp
    m.Put(caller + Cast[u64](layout.LumenArgs), CallClosureWord())
    m.Put(caller + Cast[u64](layout.LumenThis), 0xB0)
    for i in 0..argc {
        m.Put(caller + Cast[u64](layout.LumenArgs + 8 + 8 * i), 0xA0 + Cast[u64](i))
    }
    m.Put(CallAt(CallRbp, layout.GlintLumenOffset), CallCallerFp)
    m.cpu.r[15] = CallCx
    m.cpu.r[14] = CallCage
    m.cpu.r[3] = caller
    m.cpu.r[5] = CallRbp
    m.cpu.r[4] = CallRbp - 8 - Cast[u64](CallFrameSize)
    return m
}

// CallAt is base + d for a d of either sign.
CallAt(base: u64, d: int): u64 {
    return base +% Trunc[u64](Cast[i64](d))
}

// CallClosureWord is the callee's value word: an object reference to cage index CallClosureIndex.
CallClosureWord(): u64 {
    return (u64(word.HiObject) << 32) | CallClosureIndex
}

// CallNeeded is the new vm_sp of a call with argc arguments: vm_sp + 8 (8 + R + max(argc, A)).
CallNeeded(argc: int): u64 {
    n := Cast[u64](argc)
    return CallTop + 8 * (8 + CallR + (if n > CallA { n } else { CallA }))
}

// CallFrameWritten is true when the callee frame at CallTop holds the expected cells for argc arguments and the Cx and the
// save slot the push's values.
CallFrameWritten(m: &CallMach, argc: int): bool {
    f := CallVmBase + CallTop
    var ok := m.Word(f + Cast[u64](layout.LumenCallerVmSp)) == CallCallerFp
    ok = ok && m.Word(f + Cast[u64](layout.LumenCodeRecord)) == (CallFnIndex | (1 << 33))
    ok = ok && m.Word(f + Cast[u64](layout.LumenReturnState)) == u64(CallSitePc)
    ok = ok && m.Word(f + Cast[u64](layout.LumenArgc)) == Cast[u64](argc)
    ok = ok && m.Word(f + Cast[u64](layout.LumenCallerRealm)) == CallRealm
    ok = ok && m.Word(f + Cast[u64](layout.LumenCallee)) == CallClosureWord()
    ok = ok && m.Word(f + Cast[u64](layout.LumenNewTarget)) == word.Undefined
    ok = ok && m.Word(f + Cast[u64](layout.LumenThis)) == 0xB0
    for i in 0..argc {
        ok = ok && m.Word(f + Cast[u64](layout.LumenArgs + 8 * i)) == 0xA0 + Cast[u64](i)
    }
    // The cell past the last argument is untouched (the callee's prologue fills it).
    ok = ok && m.Word(f + Cast[u64](layout.LumenArgs + 8 * argc)) == 0
    ok = ok && m.Word(CallCx + Cast[u64](layout.CxVmSp)) == CallNeeded(argc)
    ok = ok && m.Word(CallCx + Cast[u64](layout.CxLumenFp)) == CallTop
    ok = ok && m.Word(CallAt(CallRbp, layout.GlintScratch)) == CallTop
    return ok && Reg(&m.cpu, Gpr.Rbx) == f
}

test "masm 3.8: the emulator runs the full-frame reservation for argc below, equal to and above A, the cells, the aligned call and the pop" (sys: &System) {
    a := sys.arena
    for argc in [1, 2, 3] {
        b := try CallJsBuild(a, argc)
        var m := try CallJsMach(a, argc, 0x1000)
        m.Run(b.code, b.retry, b.sentinel)
        Assert(m.stop == CallStop.Call && m.target == CallEntryAddr)
        // rsp is 16-aligned at the call.
        Assert(m.cpu.r[4] % 16 == 0)
        Assert(CallFrameWritten(&m, argc))
        // The callee ran: it clobbered rbx, left vm_sp and lumen_fp anywhere. The pop puts them back.
        m.cpu.r[3] = 0xDEAD
        m.Put(CallCx + Cast[u64](layout.CxVmSp), 0x999)
        m.Put(CallCx + Cast[u64](layout.CxLumenFp), 0x777)
        m.Put(CallCx + Cast[u64](layout.CxRealm), CallCalleeRealm)
        m.Resume(b.code, 42, b.sentinel)
        Assert(m.stop == CallStop.Cpu && m.cpu.halt == Halt.Trap && m.cpu.r[0] == 42)
        Assert(m.Word(CallCx + Cast[u64](layout.CxVmSp)) == CallTop)
        Assert(m.Word(CallCx + Cast[u64](layout.CxLumenFp)) == CallCallerFp)
        Assert(m.Word(CallCx + Cast[u64](layout.CxRealm)) == CallRealm)
        Assert(Reg(&m.cpu, Gpr.Rbx) == CallVmBase + CallCallerFp)
        // Both sentinels restore the realm before branching into the caller.
        for sentinel in [word.Exc, word.Term] {
            var e := try CallJsMach(a, argc, 0x1000)
            e.Run(b.code, b.retry, b.sentinel)
            e.Put(CallCx + Cast[u64](layout.CxRealm), CallCalleeRealm)
            e.Resume(b.code, sentinel, b.sentinel)
            Assert(e.stop == CallStop.Stop && e.Word(CallCx + Cast[u64](layout.CxVmSp)) == CallTop)
            Assert(e.Word(CallCx + Cast[u64](layout.CxRealm)) == CallRealm)
            Assert(Reg(&e.cpu, Gpr.Rbx) == CallVmBase + CallCallerFp)
        }
    }
}

test "masm 3.8: a reservation over vm_limit calls the frame-push shim with the needed vm_sp and its exit record, then retries" (sys: &System) {
    a := sys.arena
    argc := 3
    b := try CallJsBuild(a, argc)
    var m := try CallJsMach(a, argc, CallNeeded(argc) - 8)
    m.Run(b.code, b.retry, b.sentinel)
    // The FramePush shim's call, out of line: argument 0 cx, argument 1 the needed vm_sp; the exit record names this
    // frame and the call's return address; Glint's Lumen offset is stored.
    Assert(m.stop == CallStop.Call && m.target != CallEntryAddr)
    Assert(m.at > b.retry && m.at < b.sentinel && m.cpu.r[4] % 16 == 0)
    Assert(Reg(&m.cpu, Gpr.Rcx) == CallCx && Reg(&m.cpu, Gpr.Rdx) == CallNeeded(argc))
    Assert(m.Word(CallCx + Cast[u64](layout.CxExitFp)) == CallRbp)
    Assert(m.Word(CallCx + Cast[u64](layout.CxExitPc)) == Cast[u64](m.at))
    Assert(m.Word(CallCx + Cast[u64](layout.CxLumenFp)) == CallCallerFp)
    // Nothing of the callee's frame is written yet.
    Assert(m.Word(CallVmBase + CallTop + Cast[u64](layout.LumenCallee)) == 0)
    // The shim commits the next block: the retry reloads every source and reaches the call.
    m.Put(CallCx + Cast[u64](layout.CxVmLimit), 0x1000)
    m.Resume(b.code, 0, b.sentinel)
    Assert(m.stop == CallStop.Call && m.target == CallEntryAddr && CallFrameWritten(&m, argc))
    // At the reservation's end the shim answers EXC, which goes to the call's sentinel target.
    var e := try CallJsMach(a, argc, CallNeeded(argc) - 8)
    e.Run(b.code, b.retry, b.sentinel)
    e.Resume(b.code, word.Exc, b.sentinel)
    Assert(e.stop == CallStop.Stop && e.at == b.sentinel)
}

test "L6-15 masm 3.8 L-248: agent-local overlay hits when nonzero, falls back on 0/null/OOB, and adds 10 instructions (+30 bytes) in Glint and Helios" (sys: &System) {
    a := sys.arena
    // 1. Measure overlay-dispatch instruction delta in Glint (disassembled by llvm-objdump).
    var g := Glint.New(a)
    g.Prologue(1, CallFrameSize)
    g_exc := g.NewLabel()
    g_from := g.Offset()
    g_ret := g.CallJs(&CallGlintJs(0, g_exc))
    g_to := g.Offset()
    g.EmitDeferred()
    g.Marked(g_exc)
    g.Tail()
    try Fin(mut g)
    g_code := Code(&g)
    g_listing := try CallListing(sys, g_code, g_from, g_to)
    if g_lines := g_listing {
        // Bounded overlay dispatch replaces 1 instruction (`call [r8+8]`, 4B) with 11 instructions (34B):
        // delta = +10 instructions (+30 bytes).
        var found_overlay := false
        for i in 0..(g_lines.Items().Len() - 10) {
            if g_lines[i] == "mov\trcx, qword ptr [r15 + 0x40]" &&
                g_lines[i + 1] == "test\trcx, rcx" &&
                g_lines[i + 2].StartsWith("je\t") &&
                g_lines[i + 3] == "cmp\teax, dword ptr [rcx - 0x40]" &&
                g_lines[i + 4].StartsWith("jae\t") &&
                g_lines[i + 5] == "shl\trax, 0x4" &&
                g_lines[i + 6] == "mov\trcx, qword ptr [rcx + rax + 0x8]" &&
                g_lines[i + 7] == "test\trcx, rcx" &&
                g_lines[i + 8].StartsWith("jne\t") &&
                g_lines[i + 9] == "mov\trcx, qword ptr [r8 + 0x8]" &&
                g_lines[i + 10] == "call\trcx" {
                found_overlay = true
                break
            }
        }
        Assert(found_overlay)
    } else {
        Assert(!masm_x64.ObjdumpRequired(sys))
    }
    _ = g_ret

    // 2. Emulator verification of overlay hit vs fallback (0, null tier_budget, fn_index >= committed) in Glint & Helios.
    budget_off := CallBudget + CallFnIndex * Cast[u64](layout.BudgetEntryBytes) + Cast[u64](layout.BudgetOverlay)
    b := try CallJsBuild(a, 1)
    var m_zero := try CallJsMach(a, 1, 0x1000)
    m_zero.Put(budget_off, 0)
    m_zero.Run(b.code, b.retry, b.sentinel)
    Assert(m_zero.stop == CallStop.Call && m_zero.target == CallEntryAddr)

    // Null cx.tier_budget falls back cleanly without dereferencing low addresses.
    var m_null := try CallJsMach(a, 1, 0x1000)
    m_null.Put(CallCx + Cast[u64](layout.CxTierBudget), 0)
    m_null.Run(b.code, b.retry, b.sentinel)
    Assert(m_null.stop == CallStop.Call && m_null.target == CallEntryAddr)

    // fn_index >= [cx.tier_budget - 64] committed count falls back cleanly even if uncommitted memory holds nonzero.
    var m_oob := try CallJsMach(a, 1, 0x1000)
    m_oob.Store(CallBudget - 64, 2, 4)
    m_oob.Put(budget_off, CallOverlayAddr)
    m_oob.Run(b.code, b.retry, b.sentinel)
    Assert(m_oob.stop == CallStop.Call && m_oob.target == CallEntryAddr)

    var m_ov := try CallJsMach(a, 1, 0x1000)
    m_ov.Put(budget_off, CallOverlayAddr)
    m_ov.Run(b.code, b.retry, b.sentinel)
    Assert(m_ov.stop == CallStop.Call && m_ov.target == CallOverlayAddr)
    Assert(CallFrameWritten(&m_ov, 1))
    m_ov.Resume(b.code, 99, b.sentinel)
    Assert(m_ov.stop == CallStop.Cpu && m_ov.cpu.halt == Halt.Trap && m_ov.cpu.r[0] == 99)

    // Helios frame with non-zero overlay word.
    var hc := masm_x64.Asm.New(a)
    var hf := Frame.New(layout.FrameKindHelios)
    hf.Prologue(mut hc, 1, CallFrameSize + CallAlign)
    hs := hc.enc.NewLabel()
    hj := JsCall(
        callee: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenCallee)),
        this: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenThis)),
        args: Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenArgs)),
        argc: 0,
        new_target: none,
        call_pc: CallSitePc,
        save: Mem.Plus(Gpr.Rbp, Trunc[i32](layout.HeliosFastArg4)),
        sentinel: hs,
    )
    hfrom := hc.enc.Offset()
    hsite := hf.CallJs(mut hc, &hj)
    hc.enc.Ud2()
    hf.EmitJsPushSlow(mut hc, &hsite.slow)
    hc.enc.Bind(hs)
    hc.enc.Ud2()
    hf.Tail(mut hc)
    hc.enc.Finish() else {
        Assert(false)
        return
    }
    hcode := hc.enc.Bytes()[0..hc.enc.CodeLen()]
    h_stop := hc.enc.LabelOffset(hs) else { -1 }
    var hm := try CallJsMach(a, 0, CallNeeded(0))
    caller := CallVmBase + CallCallerFp
    hm.Put(caller + Cast[u64](layout.LumenCallee), CallClosureWord())
    hm.Put(CallAt(CallRbp, layout.HeliosLumenOffset), CallCallerFp | (1 << 63))
    hm.cpu.r[4] -= Cast[u64](CallAlign)
    hm.Put(budget_off, CallOverlayAddr)
    hm.Run(hcode, hfrom, h_stop)
    Assert(hm.stop == CallStop.Call && hm.target == CallOverlayAddr)
    hm.Resume(hcode, 77, h_stop)
    Assert(hm.stop == CallStop.Cpu && hm.cpu.halt == Halt.Trap && hm.cpu.r[0] == 77)
}
