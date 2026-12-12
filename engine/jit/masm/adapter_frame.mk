// Why: Calling from compiled code into Ray or native builtins/hosts requires a Win64 adapter frame with an args-only Lumen frame and tracked unwind/spill-map boundaries.
// What: `Frame.EmitEntryAdapter`, `EnterRayUnwind`, `EnterRaySites`, `Frame.EmitEnterRayWithUnwind`, `Frame.EmitEnterNativeWithUnwind`, and `EnterRaySites.Resolve`.
// How: Emits the shared JS prologue over a stub frame, pushes the args-only Lumen frame, routes through `ShimId` (`RunRay` or `CallNative`), and labels cold stack transitions for resolution after finalization.

import layout
import masm_x64

/// Emits an adapter with the shared JS prologue and an args-only Lumen frame (12 §3.8–3.9), calling its shim under
/// `abi`. The returned label is the shim's return pc. The installer must bind this and both prologue slow paths to
/// empty native stack maps before generated entry. The descriptor index is a per-copy relocation.
export Frame.EmitEntryAdapter(code: mut masm_x64.Asm, shim: ShimId, abi: ShimAbi): Label {
    var frame := Frame.New(layout.FrameKindStub)
    frame.SetAbi(abi)
    ret := frame.EmitAdapterBody(code, shim)
    if code.enc.Failure() == Fault.None {
        _ = frame.ColdTail(code, false)
    }
    return ret
}

Frame.EmitAdapterBody(mut self, code: mut masm_x64.Asm, shim: ShimId): Label {
    if shim != ShimId.RunRay && shim != ShimId.CallNative {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    self.Prologue(code, 0, ShimShadowBytes + FrameResidue)
    if !self.CallBodyReady(self.SpOffset()) {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    // The generated caller published this offset at the args-only push. Slow paths can clobber volatile registers.
    a1 := self.ShimArg(1) else {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    code.enc.MovRM(Width.W64, a1, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)))
    // Value, EXC and TERM propagate unchanged. Each result takes the same tail and its sole depth owner.
    ret := CallShimSeq(code, self.abi, self.SpOffset(), shim, shim.Effects(), none, none)
    code.enc.Bind(self.Exit())
    if shim == ShimId.RunRay {
        ShortTail(mut code.enc)
    } else {
        self.Epilogue(mut code.enc)
    }
    return ret
}

/// EnterRay's finalized extent and per-frame offsets in the staged image.
export struct EnterRayUnwind {
    /// The adapter's start in the enclosing assembly.
    export start: int
    /// Exclusive end of the adapter in the enclosing assembly, including both of its cold paths.
    export end: int
    /// Primary prologue operation ends relative to the adapter start.
    export primary: FrameUnwind
    /// Relative cold boundaries. The STEP interval is empty, at depth_start.
    export cold: FrameColdUnwind
    /// Relative empty spill-map PCs for RunRay, Interrupt, StackRangeError and DepthRangeError in emission order.
    export shim_return_pcs: [4]int
}

/// Labels of a tracked EnterRay emission, for resolution after Finish in the same assembler.
export struct EnterRaySites {
    /// The entry label for the frozen SharedStubId table.
    export start: Label
    end: Label
    frame: Frame
    cold: FrameColdSites
    body_return: Label
}

/// Emits EnterRay with the same code forms as EmitEntryAdapter under `abi` and labels its cold stack transitions.
export Frame.EmitEnterRayWithUnwind(code: mut masm_x64.Asm, abi: ShimAbi): EnterRaySites {
    start := ColdSite(mut code.enc, true)
    var frame := Frame.New(layout.FrameKindStub)
    frame.SetAbi(abi)
    body_return := frame.EmitAdapterBody(code, ShimId.RunRay)
    cold := frame.ColdTail(code, true)
    end := ColdSite(mut code.enc, true)
    return EnterRaySites(start: start, end: end, frame: frame, cold: cold, body_return: body_return)
}

/// Emits EnterNative under `abi` with `Epilogue` (`dec [r15 + CxJsDepth]`) and labels its cold stack transitions
/// (`O16`).
export Frame.EmitEnterNativeWithUnwind(code: mut masm_x64.Asm, abi: ShimAbi): EnterRaySites {
    start := ColdSite(mut code.enc, true)
    var frame := Frame.New(layout.FrameKindStub)
    frame.SetAbi(abi)
    body_return := frame.EmitAdapterBody(code, ShimId.CallNative)
    cold := frame.ColdTail(code, true)
    end := ColdSite(mut code.enc, true)
    return EnterRaySites(start: start, end: end, frame: frame, cold: cold, body_return: body_return)
}

/// Resolves EnterRay metadata after successful finalization of the assembler that emitted these labels.
export EnterRaySites.Resolve(&self, code: &masm_x64.Asm): ?EnterRayUnwind {
    start := code.enc.LabelOffset(self.start) else { return none }
    end := code.enc.LabelOffset(self.end) else { return none }
    limit_start := code.enc.LabelOffset(self.frame.limit_label) else { return none }
    depth_start := code.enc.LabelOffset(self.frame.depth_label) else { return none }
    limit := self.cold.limit
    depth := self.cold.depth
    cold := FrameColdUnwind(
        limit_start: limit_start - start,
        limit_allocated: (code.enc.LabelOffset(limit.allocated) else { return none }) - start,
        limit_restored: (code.enc.LabelOffset(limit.restored) else { return none }) - start,
        limit_range: (code.enc.LabelOffset(limit.range) else { return none }) - start,
        limit_leave: (code.enc.LabelOffset(limit.leave) else { return none }) - start,
        limit_step: depth_start - start,
        depth_start: depth_start - start,
        depth_allocated: (code.enc.LabelOffset(depth.allocated) else { return none }) - start,
        depth_leave: (code.enc.LabelOffset(depth.leave) else { return none }) - start,
        limit_stack_bytes: CallSlowReserve,
        depth_stack_bytes: ShimShadowBytes,
    )
    body_return := code.enc.LabelOffset(self.body_return) else { return none }
    interrupt_return := code.enc.LabelOffset(limit.interrupt_return) else { return none }
    range_return := code.enc.LabelOffset(limit.range_return) else { return none }
    return some(EnterRayUnwind(start: start, end: end, primary: self.frame.Win64Unwind(), cold: cold,
        shim_return_pcs: [body_return - start, interrupt_return - start, range_return - start, cold.depth_leave]))
}
