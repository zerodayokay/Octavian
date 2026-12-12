// Why: Verifies `EmitEntryAdapter`, `EmitEnterRayWithUnwind`, and `EmitEnterNativeWithUnwind` maintain depth ownership, Win64 stack alignment, and tracked cold PC boundaries.
// What: Tests for adapter result/depth ownership, prologue slow-path alignment, and `EnterRaySites.Resolve` cold PC verification.
// How: Executes assembled adapter code in `CallMach` and inspects emulated registers, stack words, and `Cx` state at every reachable shim call.

import layout
import oct_heap.word
import masm_x64

AdpMachine(a: &Arena, native_limit: u64, depth_limit: u32): OutOfMemory!CallMach from a {
    var m := try CallMachNew(a)
    m.cpu.r[4] = CallRbp + 8
    m.cpu.r[5] = CallCallerRbp
    m.cpu.r[15] = CallCx
    m.Put(CallRbp + 8, CallReturnAddr)
    m.Put(CallAt(CallCx, layout.CxLumenFp), CallCallerFp)
    m.Put(CallAt(CallCx, layout.CxNativeLimit), native_limit)
    m.Store(CallAt(CallCx, layout.CxJsDepth), 5, 4)
    m.Store(CallAt(CallCx, layout.CxJsDepthLimit), u64(depth_limit), 4)
    return m
}

AdpShimReturn(code: &masm_x64.Asm, shim: ShimId): ?int {
    var pc: ?int = none
    for site in code.enc.Relocs() {
        if site.kind == masm_x64.RelocKind.ShimSlot && site.arg == shim.Slot() {
            if pc.IsSome() {
                return none
            }
            pc = some(Cast[int](site.at) + site.kind.Width())
        }
    }
    return pc
}

test "J45 adapter returns its result and assigns depth ownership exactly once" (sys: &System) {
    depth := CallAt(CallCx, layout.CxJsDepth)
    for shim in [ShimId.RunRay, ShimId.CallNative] {
        var code := masm_x64.Asm.New(sys.arena)
        ret := Frame.EmitEntryAdapter(mut code, shim, ShimAbi.Win64)
        try code.enc.Finish()
        pc := code.enc.LabelOffset(ret).Must()
        Assert(AdpShimReturn(&code, shim).Must() == pc)
        for answer in [word.True, word.Exc, word.Term] {
            var m := try AdpMachine(sys.arena, 0, 16)
            m.Run(code.enc.Bytes(), 0, -1)
            Assert(m.stop == CallStop.Call && m.at == pc)
            Assert(m.cpu.r[4] % 16 == 0 && m.cpu.r[4] + Cast[u64](ShimShadowBytes) <= CallAt(CallRbp, layout.FrameDescriptor))
            Assert(Reg(&m.cpu, Gpr.Rcx) == CallCx && Reg(&m.cpu, Gpr.Rdx) == CallCallerFp)
            Assert(m.Word(CallAt(CallCx, layout.CxExitFp)) == CallRbp)
            Assert(m.Word(CallAt(CallCx, layout.CxExitPc)) == Cast[u64](pc))
            Assert(m.Load(CallAt(CallRbp, layout.FrameDescriptor), 4) == u64(Descriptor(layout.FrameKindStub, 0).Must()))
            Assert(m.Load(depth, 4) == 6)
            if shim == ShimId.RunRay {
                // The prepared Ray frame is popped by the shim, including its depth count.
                m.Store(depth, 5, 4)
            }
            m.Resume(code.enc.Bytes(), answer, -1)
            Assert(CallLeft(&m, answer) && m.Load(depth, 4) == 5)
        }
    }
}

test "J45 adapter prologue slow paths retain alignment and leave uncounted frames" (sys: &System) {
    depth := CallAt(CallCx, layout.CxJsDepth)
    for shim in [ShimId.RunRay, ShimId.CallNative] {
        var code := masm_x64.Asm.New(sys.arena)
        ret := Frame.EmitEntryAdapter(mut code, shim, ShimAbi.Win64)
        try code.enc.Finish()
        body := code.enc.LabelOffset(ret).Must()
        for limit in [ShimId.Interrupt, ShimId.StackRangeError, ShimId.DepthRangeError] {
            native_limit: u64 = if limit == ShimId.Interrupt { 0xFFFF_FFFF_FFFF_FFFF } else if limit == ShimId.StackRangeError { CallRbp } else { 0 }
            var m := try AdpMachine(sys.arena, native_limit, if limit == ShimId.DepthRangeError { 5 } else { 16 })
            if limit == ShimId.StackRangeError {
                m.Put(CallAt(CallCx, layout.CxStackLimit), CallRbp)
            }
            pc := AdpShimReturn(&code, limit).Must()
            m.Run(code.enc.Bytes(), 0, -1)
            Assert(m.stop == CallStop.Call && m.at == pc && m.cpu.r[4] % 16 == 0 && m.Load(depth, 4) == 5)
            Assert(Reg(&m.cpu, Gpr.Rcx) == CallCx && m.Word(CallAt(CallCx, layout.CxExitFp)) == CallRbp)
            Assert(m.Word(CallAt(CallCx, layout.CxExitPc)) == Cast[u64](pc))
            ans := if limit == ShimId.Interrupt { word.Term } else { word.Exc }
            m.Resume(code.enc.Bytes(), ans, -1)
            Assert(CallLeft(&m, ans) && m.Load(depth, 4) == 5)
        }
        var step := try AdpMachine(sys.arena, 0xFFFF_FFFF_FFFF_FFFF, 16)
        step.Run(code.enc.Bytes(), 0, -1)
        Assert(step.at == AdpShimReturn(&code, ShimId.Interrupt).Must())
        step.Resume(code.enc.Bytes(), Cast[u64](InterruptStep), -1)
        Assert(step.stop == CallStop.Call && step.at == body && step.Load(depth, 4) == 6)
        Assert(Reg(&step.cpu, Gpr.Rdx) == CallCallerFp)
    }
}

test "L-450 EnterRay tracked PCs agree with the emulated stack state for each reachable shim" (sys: &System) {
    var code := masm_x64.Asm.New(sys.arena)
    code.enc.Ret()
    sites := Frame.EmitEnterRayWithUnwind(mut code, ShimAbi.Win64)
    Assert(sites.Resolve(&code).IsNone())
    try code.enc.Finish()
    ray := sites.Resolve(&code).Must()
    Assert(ray.start == 1 && ray.end == code.enc.CodeLen())
    body_depth := layout.FrameWordBytes + ray.primary.stack_bytes
    limit_depth := layout.FrameWordBytes + ray.cold.limit_stack_bytes
    poke: u64 = 0xFFFF_FFFF_FFFF_FFFF
    for case in [
        (shim: ShimId.RunRay, limit: u64(0), js_limit: u32(16), depth: body_depth),
        (shim: ShimId.Interrupt, limit: poke, js_limit: u32(16), depth: limit_depth),
        (shim: ShimId.StackRangeError, limit: CallRbp, js_limit: u32(16), depth: limit_depth),
        (shim: ShimId.DepthRangeError, limit: u64(0), js_limit: u32(5), depth: body_depth + ray.cold.depth_stack_bytes),
    ] {
        var machine := try AdpMachine(sys.arena, case.limit, case.js_limit)
        if case.shim == ShimId.StackRangeError {
            machine.Put(CallAt(CallCx, layout.CxStackLimit), CallRbp)
        }
        pc := AdpShimReturn(&code, case.shim).Must()
        machine.Run(code.enc.Bytes(), ray.start, -1)
        Assert(machine.stop == CallStop.Call && machine.at == pc)
        Assert(machine.Word(CallAt(CallCx, layout.CxExitPc)) == Cast[u64](pc))
        Assert(machine.cpu.r[4] == CallRbp - Cast[u64](case.depth))
    }
    Assert(ray.shim_return_pcs[0] + ray.start == AdpShimReturn(&code, ShimId.RunRay).Must())
    Assert(ray.shim_return_pcs[1] + ray.start == AdpShimReturn(&code, ShimId.Interrupt).Must())
    Assert(ray.shim_return_pcs[2] + ray.start == AdpShimReturn(&code, ShimId.StackRangeError).Must())
    Assert(ray.shim_return_pcs[3] + ray.start == AdpShimReturn(&code, ShimId.DepthRangeError).Must())

    var machine := try AdpMachine(sys.arena, poke, 16)
    bytes := code.enc.Bytes()
    restored := ray.start + ray.cold.limit_restored
    allocation := ray.start + ray.primary.allocation
    resume := allocation - 4
    depth := CallAt(CallCx, layout.CxJsDepth)
    machine.Run(bytes, ray.start, -1)
    Assert(machine.stop == CallStop.Call && machine.at == ray.start + ray.shim_return_pcs[1])
    machine.Resume(bytes, word.Undefined, restored)
    Assert(machine.stop == CallStop.Stop && Reg(&machine.cpu, Gpr.Rsp) == CallAt(CallRbp, layout.FrameDescriptor))
    machine.Run(bytes, restored, resume)
    Assert(machine.stop == CallStop.Stop && Reg(&machine.cpu, Gpr.Rsp) == CallAt(CallRbp, layout.FrameDescriptor))
    machine.Run(bytes, resume, allocation)
    Assert(machine.stop == CallStop.Stop && Reg(&machine.cpu, Gpr.Rsp) == CallRbp - Cast[u64](body_depth))
    Assert(machine.Load(depth, 4) == 5)
}
