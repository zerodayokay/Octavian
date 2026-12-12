// Why: Every JIT tier must share one walkable native frame layout, stack/depth limit checks, Windows 4 KiB guard-page probing, and cold slow-path teardown.
// What: `FrameUnwind`, `FrameColdUnwind`, `FrameColdSites`, `Descriptor`, `Frame`, `Frame.New`, `Frame.Free`, `Frame.Prologue`, `Frame.PrologueHeliosDefault`, `Frame.LoadHeliosDefaultHomes`, `Frame.Win64Unwind`, `Frame.AdjustSp`, `Frame.SpOffset`, `Frame.Exit`, `Frame.Tail`, `Frame.TailHeliosDefault`, `Frame.FinishHeliosDefaultWithUnwind`, `Frame.TailWitness`, and `Frame.DetourEnterRay`.
// How: Emits `push rbp; mov rbp, rsp; push descriptor` followed by native stack-limit checks, page-by-page probing, and `js_depth` guards; places `limit_slow` and `depth_slow` out of line and rejects writes to `rsp` or pinned registers.

import layout
import masm_x64
import oct_heap.word

// Shared native frame prologue (`Frame.Prologue`):
//     push  rbp                           ; [rbp+0] = caller's rbp
//     mov   rbp, rsp                      ; [rbp+8] = return address
//     push  descriptor                    ; push imm32 (Imm32CodeObject); [rbp-8] = the descriptor, bit 31 clear
//     (compute rsp - frame_size in rax; for a large frame, branch to limit_slow on unsigned underflow)
//     cmp   rax, [r15 + native_limit]     ; all ones after a poke
//     jb    limit_slow
//   limit_resume:
//     (probe each 4 KiB page below rsp in order, in a loop using only rax, when frame_size > 4096)
//     sub   rsp, frame_size
//     mov   eax, [r15 + js_depth]         ; js_depth and js_depth_limit take disp8
//     inc   eax
//     mov   [r15 + js_depth], eax
//     cmp   eax, [r15 + js_depth_limit]
//     ja    depth_slow
// Stack alignment: the caller's `call` leaves rsp at 8 mod 16, `push rbp` makes rbp 16-aligned, and the descriptor
// push leaves rsp at rbp - 8, so the body's rsp, rbp - 8 - frame_size, is 16-aligned exactly when frame_size is 8
// mod 16; the prologue refuses any other size, so every call the body emits starts from an aligned rsp.
// Walkability: the frame-pointer link and descriptor are complete before either slow path can publish an exit record.
// A native unwind inside the prologue uses the unwind-code offsets of the completed steps.
// Helios's encoder enables the one-way frame guard; its default entry uses the same prefix and initializes its native
// homes before any exit record can expose the frame to a collector.

// The page a prologue must touch page by page past (the Windows guard page, 4 KiB).
const ProbePage: int = 4096

// The largest frame: rbp - 8 - frame_size must stay a disp32 from rbp.
const MaxFrame: int = 0x7FFF_FFFF + layout.FrameDescriptor

// The frame size's residue mod 16 that leaves the body's rsp 16-aligned (the two pushes, above).
const FrameAlign: int = 16
const FrameResidue: int = 8

/// Instruction ends for the four Win64 unwind operations of a shared frame, relative to the start of its prologue.
export struct FrameUnwind {
    /// The fixed allocation below the descriptor word.
    export stack_bytes: int
    /// End of the push of the caller's rbp.
    export push_rbp: int
    /// End of the assignment of the frame base.
    export set_rbp: int
    /// End of the descriptor push, an eight-byte allocation.
    export descriptor: int
    /// End of the fixed stack allocation after the probe, also the end of the Win64 prologue.
    export allocation: int
}

/// Final instruction boundaries of a tracked frame's cold tail. The primary Win64 range ends at `limit_start`.
export struct FrameColdUnwind {
    /// Entry with only the descriptor below rbp.
    export limit_start: int
    /// The limit reserve is live after the subtraction and again at the alternative RangeError entry.
    export limit_allocated: int
    /// Start of the jump back to the primary prologue, with the limit reserve removed.
    export limit_restored: int
    /// Alternative branch entry for StackRangeError, with the reserve live.
    export limit_range: int
    /// Normal limit-slow epilogue, beginning at `lea rsp, [rbp]`.
    export limit_leave: int
    /// STEP teardown before the tail jump to EnterRay, beginning at `lea rsp, [rbp]`.
    export limit_step: int
    /// Entry with the descriptor and the primary frame allocation already live.
    export depth_start: int
    /// The additional depth-slow reserve is live after this subtraction.
    export depth_allocated: int
    /// Depth-slow epilogue, beginning at `lea rsp, [rbp]`.
    export depth_leave: int
    /// Additional bytes below the descriptor on the limit path.
    export limit_stack_bytes: int
    /// Additional bytes below the primary allocation on the depth path.
    export depth_stack_bytes: int
}

struct LimitSites {
    allocated: Label
    interrupt_return: Label
    restored: Label
    range: Label
    range_return: Label
    leave: Label
    step: Label
}

struct DepthSites {
    allocated: Label
    leave: Label
}

/// Cold instruction labels returned while emitting a tracked Glint tail. Resolve after Finish.
export struct FrameColdSites {
    limit: LimitSites
    depth: DepthSites
}

/// The frame descriptor word: the code-object index in bits 27..0, the frame kind (a
/// `layout.FrameKind*`) in bits 30..28 and bit 31 zero, so `push imm32` leaves the stack word's upper half zero and
/// the walker reads the low 32 bits. None when the index does not fit its field or the kind is outside the
/// assigned range: 0 is no frame and 7 is reserved. O(1).
export Descriptor(kind: u32, index: u32): ?u32 {
    if index > layout.DescriptorIndexMask || kind == layout.FrameKindInvalid || kind > layout.FrameKindWasm {
        return none
    }
    return some((kind << Trunc[u32](layout.DescriptorKindShift)) | index)
}

/// The frame of one code object, as it is emitted: its kind, its size, the static stack depth,
/// the probe span, and the shared tail's labels. The only emitter of a frame for every tier; it writes rsp and
/// rbp, and nothing else does. O(1) state; no allocation.
export struct Frame {
    // The frame kind its descriptors carry (`layout.FrameKind*`).
    kind: u32
    // rbp - rsp once the prologue has run: the static stack depth.
    sp_off: int
    // The bytes the prologue lowers rsp by below the descriptor word; 0 until the prologue (which refuses 0).
    frame_size: int
    // This activation was entered with rbx pointing at a caller-owned args-only Lumen frame.
    helios_default: bool
    osr: bool
    // The C calling convention of every shim call this frame emits (CT2 route 2): Win64 unless the tier set it.
    abi: ShimAbi
    unwind: FrameUnwind
    // How far rsp sits below the lowest address the code has touched: `AdjustSp` refuses to take it past a page.
    unprobed: int
    // The shared tail's labels, made by the prologue.
    limit_label: masm_x64.Label
    resume_label: masm_x64.Label
    depth_label: masm_x64.Label
    exit_label: masm_x64.Label
}

/// A frame of `kind` (a `layout.FrameKind*`: Glint's emitter passes `FrameKindGlint`, Helios's `FrameKindHelios`)
/// before its prologue. A kind that names no frame is refused by `Prologue`. O(1).
export Frame.New(kind: u32): Frame {
    unset := masm_x64.Label(id: 0)
    return Frame(kind: kind, sp_off: 0, frame_size: 0, helios_default: false, osr: false, abi: ShimAbi.Win64,
        unwind: FrameUnwind(stack_bytes: 0, push_rbp: 0, set_rbp: 0, descriptor: 0, allocation: 0),
        unprobed: 0, limit_label: unset, resume_label: unset, depth_label: unset, exit_label: unset)
}

/// OSR borrows an initialized Lumen frame. A declined prologue returns control to its loop header.
export Frame.NewHeliosOsr(): Frame {
    var f := Frame.New(layout.FrameKindHelios)
    f.osr = true
    return f
}

/// Sets the C calling convention of this frame's shim calls (CT2 route 2); `oct_jit.rt` passes the host's. O(1).
export Frame.SetAbi(mut self, abi: ShimAbi) {
    self.abi = abi
}

/// The C calling convention of this frame's shim calls. O(1).
export Frame.Abi(&self): ShimAbi {
    return self.abi
}

/// Argument register i of this frame's shim calls (`ShimArgFor` under the frame's ABI). O(1).
export Frame.ShimArg(&self, i: int): ?Gpr {
    return ShimArgFor(self.abi, i)
}

// Writable is true for a register a value macro may write: not rsp and none of the pinned rbx, rbp, r14 and r15.
Writable(r: Gpr): bool {
    return r != Gpr.Rsp && !masm_x64.IsPinned(r)
}

/// Checks that a macro emitting into code may write r, refusing with `PinnedWrite` (code's sticky fault) when it
/// may not: rsp and the pinned rbx, rbp, r14 and r15 (the pinned table of masm.mk). Every tier's value macros
/// check their destinations and scratch registers here. O(1).
export Frame.Free(&self, code: mut masm_x64.Asm, r: Gpr): bool {
    if Writable(r) {
        return true
    }
    code.enc.Refuse(Fault.PinnedWrite)
    return false
}

/// Emits the shared prologue above into code for code object `index`, lowering rsp by `frame_size` bytes below the
/// descriptor word, and makes the shared tail's labels (`Tail` binds them). The descriptor is pushed as an
/// `Imm32CodeObject` site. A descriptor field that does not fit or a kind that names no frame, a
/// frame_size that is negative, too large or not 8 mod 16, or a second prologue of this frame, is refused
/// (`BadForm`). Emits a bounded sequence regardless of the frame size.
export Frame.Prologue(mut self, code: mut masm_x64.Asm, index: u32, frame_size: int) {
    if code.enc.Failure() != Fault.None {
        return
    }
    if self.frame_size != 0 {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    desc := Descriptor(self.kind, index) else {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    if frame_size < 0 || frame_size > MaxFrame || frame_size % FrameAlign != FrameResidue {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    self.frame_size = frame_size
    self.limit_label = code.enc.NewLabel()
    self.resume_label = code.enc.NewLabel()
    self.depth_label = code.enc.NewLabel()
    self.exit_label = code.enc.NewLabel()
    // Make the frame: the caller's rbp, the frame base, the descriptor.
    start := code.enc.Offset()
    code.enc.PushR(Gpr.Rbp)
    push_rbp := code.enc.Offset() - start
    code.enc.FrameSetBase(self.kind == layout.FrameKindHelios)
    set_rbp := code.enc.Offset() - start
    // The descriptor's bit 31 is zero (Descriptor), so the cast keeps its value.
    code.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))
    descriptor := code.enc.Offset() - start
    // The native limit check: rax is the frame's lowest address, compared before rsp moves.
    if frame_size > ProbePage {
        // A large frame can exceed the absolute rsp of a low-address task stack. Check the borrow before
        // comparing with the limit, since the wrapped result would otherwise look above every real limit.
        code.enc.MovRR(Width.W64, Gpr.Rax, Gpr.Rsp)
        code.enc.AluRI(AluOp.Sub, Width.W64, Gpr.Rax, Trunc[i32](frame_size))
        code.enc.Jcc(Cond.B, self.limit_label)
    } else {
        // The live task stack is above the limit-check reserve, which is at least one page.
        code.enc.Lea(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rsp, -Trunc[i32](frame_size)))
    }
    code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxNativeLimit)))
    code.enc.Jcc(Cond.B, self.limit_label)
    code.enc.Bind(self.resume_label)
    self.LowerSp(mut code.enc)
    self.unwind = FrameUnwind(stack_bytes: frame_size, push_rbp: push_rbp, set_rbp: set_rbp, descriptor: descriptor,
        allocation: code.enc.Offset() - start)
    // The JS depth count and its limit, compared in memory so an embedder can set the limit.
    depth := Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth))
    code.enc.MovRM(Width.W32, Gpr.Rax, depth)
    code.enc.StepR(masm_x64.StepOp.Inc, Width.W32, Gpr.Rax)
    code.enc.MovMR(Width.W32, depth, Gpr.Rax)
    code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepthLimit)))
    code.enc.Jcc(Cond.A, self.depth_label)
    self.sp_off = layout.FrameWordBytes + frame_size
    // For a large frame the final address has been read; for a small one only rbp - 8 was pushed.
    self.unprobed = if frame_size > ProbePage { 0 } else { frame_size }
}

/// Win64 default Helios entry prefix. The caller has already initialized an args-only Lumen frame
/// and published its offset, with rbx naming its stable VM-stack address. Only the default tail may close it.
/// On the hot path the checked entry loads its homes after the dependency test.
export Frame.PrologueHeliosDefault(mut self, code: mut masm_x64.Asm, index: u32, frame_size: int) {
    if self.kind != layout.FrameKindHelios || frame_size < layout.FrameDescriptor - layout.HeliosClosure {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    self.Prologue(code, index, frame_size)
    if code.enc.Failure() == Fault.None {
        self.helios_default = true
    }
}

/// Initializes the two native homes on the default entry's hot path after dependency validation.
/// Re-read the caller-owned frame because a prologue or dependency shim may have moved the closure.
/// Clobbers rax and the flags.
export Frame.LoadHeliosDefaultHomes(&self, code: mut masm_x64.Asm) {
    if !self.helios_default || self.sp_off < -layout.HeliosClosure {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    HeliosDefaultHomes(mut code.enc)
}

// rbx is a VM-stack address, not a movable heap address. Do not alter any args-only cell.
HeliosDefaultHomes(e: mut masm_x64.Enc) {
    e.MovRR(Width.W64, Gpr.Rax, Gpr.Rbx)
    e.AluRM(AluOp.Sub, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmBase)))
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.HeliosLumenOffset)), Gpr.Rax)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenCallee)))
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.HeliosClosure)), Gpr.Rax)
}

/// Returns the unwind operation offsets of the emitted prologue. Use after successful emission.
export Frame.Win64Unwind(&self): FrameUnwind {
    return self.unwind
}

// The compact probe walks signed offsets from -4096 through the last full page without moving rsp or
// touching another register. Win64 therefore sees the same stack at every PC before the final sub
// and the offset of that instruction fits in the unwind code for the full supported frame range.
Frame.LowerSp(&self, e: mut masm_x64.Enc) {
    if self.frame_size > ProbePage {
        probe := e.NewLabel()
        e.MovRI(Width.W64, Gpr.Rax, -Trunc[i32](ProbePage))
        e.Bind(probe)
        touch := Mem.Indexed(Gpr.Rsp, Gpr.Rax, masm_x64.Scale.S1, Trunc[i32](layout.StackProbeAddressBias))
        e.TestMR(Width.W32, touch, Gpr.Rax)
        e.AluRI(AluOp.Sub, Width.W64, Gpr.Rax, Trunc[i32](ProbePage))
        last := self.frame_size - self.frame_size % ProbePage
        e.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, -Trunc[i32](last))
        e.JccShort(Cond.Ge, probe)
        // A partial page at the bottom can cross a guard too, depending on the original rsp's page offset.
        e.Lea(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rsp, -Trunc[i32](self.frame_size)))
        e.TestMR(Width.W32, Mem.At(Gpr.Rax), Gpr.Rax)
    }
    e.FrameAdjustSp(true, Trunc[i32](self.frame_size))
}

/// Moves rsp by `bytes` (negative lowers it): `sub rsp, n` or `add rsp, n`, tracked in the static stack depth.
/// A lowering that would leave rsp more than 4 KiB below the lowest address the code has touched (the prologue's
/// last probe or rsp itself) is refused (`BadForm`) and emits nothing: such a lowering must touch each page, which
/// only the prologue's probe does. A nonzero adjustment clobbers the flags. O(1).
export Frame.AdjustSp(mut self, code: mut masm_x64.Asm, bytes: int) {
    if bytes > ProbePage || bytes < self.unprobed - ProbePage {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    if bytes < 0 {
        code.enc.FrameAdjustSp(true, Trunc[i32](-bytes))
    } else if bytes > 0 {
        code.enc.FrameAdjustSp(false, Trunc[i32](bytes))
    }
    if code.enc.Failure() == Fault.None {
        self.sp_off -= bytes
        self.unprobed = if self.unprobed > bytes { self.unprobed - bytes } else { 0 }
    }
}

/// rbp - rsp at this point of the body: the static stack depth; rsp is 16-aligned exactly when it is 0 mod 16.
/// O(1).
export Frame.SpOffset(&self): int {
    return self.sp_off
}

/// The label a return or the sentinel path jumps to with the result word in rax: the epilogue `Tail` binds.
/// O(1).
export Frame.Exit(&self): masm_x64.Label {
    return self.exit_label
}

// Frame.Epilogue is the epilogue: `dec dword [r15 + js_depth]; lea rsp, [rbp + 0]; pop rbp; ret`,
// the documented shape of a Windows x64 epilogue. rax, the result word or a sentinel, is kept.
Frame.Epilogue(&self, e: mut masm_x64.Enc) {
    e.StepM(masm_x64.StepOp.Dec, Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth)))
    ShortTail(e)
}

// ShortTail leaves the frame without a js_depth decrement: `lea rsp, [rbp + 0]; pop rbp; ret`, using
// the frame base's disp8 0 form.
ShortTail(e: mut masm_x64.Enc) {
    CallTearDown(e)
    e.Ret()
}

/// The shared tail of a code object: the epilogue at `Exit`, then `limit_slow` and
/// `depth_slow`, out of line so the prologue's fast path falls through. Call once, after the body; before the
/// prologue, whose labels it binds, it is refused (`BadForm`). O(1).
export Frame.Tail(&self, code: mut masm_x64.Asm) {
    if self.helios_default {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    _ = self.TailSites(code, false)
}

/// Finishes a Win64 default Helios frame and returns the Interrupt, StackRangeError and DepthRangeError shim's
/// return labels, in emission order. Resolve after `Finish`, and record each PC with a closure-only stack map.
/// No argument values have been loaded yet. This does not provide publication or Win64 unwind registration.
export Frame.TailHeliosDefault(&self, code: mut masm_x64.Asm): ?[3]Label {
    sites := self.TailHeliosDefaultSites(code, false) else { return none }
    return some(HeliosDefaultReturns(&sites))
}

Frame.TailHeliosDefaultSites(&self, code: mut masm_x64.Asm, track: bool): ?FrameColdSites {
    if !self.helios_default {
        code.enc.Refuse(Fault.BadForm)
        return none
    }
    sites := self.TailSites(code, track) else { return none }
    if code.enc.Failure() != Fault.None {
        return none
    }
    return some(sites)
}

HeliosDefaultReturns(sites: &FrameColdSites): [3]Label {
    // DepthRangeError returns directly into the epilogue, so its leave label is the call's return address.
    return [sites.limit.interrupt_return, sites.limit.range_return, sites.depth.leave]
}

/// Closes and finalizes the Win64 default witness in one encoder, then resolves its unwind markers and shim PCs.
export Frame.FinishHeliosDefaultWithUnwind(&self, code: mut masm_x64.Asm): layout.CompileError!(cold: FrameColdUnwind, returns: [3]int) {
    sites := self.TailHeliosDefaultSites(code, true) else { fail layout.CompileError.Verify() }
    try code.enc.Finish()
    cold := self.HeliosDefaultCold(&code.enc, &sites) else { fail layout.CompileError.Verify() }
    var returns: [3]int = [0; 3]
    for i, label in HeliosDefaultReturns(&sites) {
        returns[i] = code.enc.LabelOffset(label) else { fail layout.CompileError.Verify() }
    }
    return (cold: cold, returns: returns)
}

Frame.HeliosDefaultCold(&self, e: &masm_x64.Enc, sites: &FrameColdSites): ?FrameColdUnwind {
    return some(FrameColdUnwind(
        limit_start: e.LabelOffset(self.limit_label) else { return none },
        limit_allocated: e.LabelOffset(sites.limit.allocated) else { return none },
        limit_restored: e.LabelOffset(sites.limit.restored) else { return none },
        limit_range: e.LabelOffset(sites.limit.range) else { return none },
        limit_leave: e.LabelOffset(sites.limit.leave) else { return none },
        limit_step: e.LabelOffset(sites.limit.step) else { return none },
        depth_start: e.LabelOffset(self.depth_label) else { return none },
        depth_allocated: e.LabelOffset(sites.depth.allocated) else { return none },
        depth_leave: e.LabelOffset(sites.depth.leave) else { return none },
        limit_stack_bytes: HeliosLimitReserve, depth_stack_bytes: ShimShadowBytes,
    ))
}

/// Finishes the staged Helios code witness with diagnostic TERM tails. The witness has no callable cold shims.
export Frame.TailWitness(&self, code: mut masm_x64.Asm) {
    if self.frame_size == 0 || self.kind != layout.FrameKindHelios || self.helios_default {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    code.enc.Bind(self.exit_label)
    self.Epilogue(mut code.enc)
    code.enc.Bind(self.limit_label)
    // TERM is -1, sign-extended. The limit path branched before incrementing js_depth.
    code.enc.MovRI(Width.W64, Gpr.Rax, -1)
    ShortTail(mut code.enc)
    code.enc.Bind(self.depth_label)
    code.enc.MovRI(Width.W64, Gpr.Rax, -1)
    self.Epilogue(mut code.enc)
}

Frame.TailSites(&self, code: mut masm_x64.Asm, track: bool): ?FrameColdSites {
    if self.frame_size == 0 {
        code.enc.Refuse(Fault.BadForm)
        return none
    }
    code.enc.Bind(self.exit_label)
    self.Epilogue(mut code.enc)
    return some(self.ColdTail(code, track))
}

Frame.ColdTail(&self, code: mut masm_x64.Asm, track: bool): FrameColdSites {
    limit := self.LimitSlow(code, track)
    depth := self.DepthSlow(code, track)
    return FrameColdSites(limit: limit, depth: depth)
}

// Only the witness requests extra labels. Existing branch and call labels cover the other boundaries.
ColdSite(e: mut masm_x64.Enc, track: bool): Label {
    if !track {
        return Label(id: 0)
    }
    at := e.NewLabel()
    e.Bind(at)
    return at
}

// Frame.LimitSlow is `limit_slow`, entered from the prologue's limit check with rsp at rbp - 8 and js_depth
// not yet incremented. It first reserves its shims' shadow space and alignment inside the reserve under
// `stack_limit`. On a poke (`native_limit` all ones) it calls the interrupt shim: a sentinel answer
// leaves by the short tail (no increment was made); `STEP`, in a JS frame, exits in place to Ray at offset 0.
// Then the frame's lowest address is re-checked against the real limit, `stack_limit`, never poked: at
// or above it releases its reservation and the prologue resumes at the probe or rsp lowering;
// below it the RangeError shim, and the short tail with its `EXC` in rax.
//   limit_slow:
//     sub   rsp, reserve               ; 40 normally, 56 with default Helios (shadow below the closure)
//     (default Helios: initialize the Lumen offset and closure homes)
//     cmp   qword [r15 + native_limit], -1
//     jne   real
//     (the interrupt shim call, its exit record)
//     cmp   rax, -2
//     jae   leave
//     cmp   rax, STEP                  ; Glint and Helios frames only
//     je    step
//   real:
//     lea   rax, [rbp - 8 - frame_size]
//     (for a large frame, branch to range if rax wrapped above rbp)
//     cmp   rax, [r15 + stack_limit]
//     jb    range
//     add   rsp, reserve
//     jmp   limit_resume
//   range:
//     (the RangeError shim call, its exit record; it answers only a sentinel, which goes back as it is)
//   leave:
//     lea   rsp, [rbp + 0]; pop rbp; ret
//   step:
//     lea   rsp, [rbp + 0]; pop rbp    ; the frame torn down: the caller's return address on top
//     jmp   EnterRay                   ; SharedStub site: Ray runs the args-only frame from offset 0
Frame.LimitSlow(&self, code: mut masm_x64.Asm, track: bool): LimitSites {
    real := code.enc.NewLabel()
    leave := code.enc.NewLabel()
    step := code.enc.NewLabel()
    range := code.enc.NewLabel()
    js := self.kind == layout.FrameKindGlint || self.kind == layout.FrameKindHelios
    reserve := if self.helios_default { HeliosLimitReserve } else { CallSlowReserve }
    code.enc.Bind(self.limit_label)
    code.enc.FrameAdjustSp(true, Trunc[i32](reserve))
    allocated := ColdSite(mut code.enc, track)
    if self.helios_default {
        HeliosDefaultHomes(mut code.enc)
    }
    depth := layout.FrameWordBytes + reserve
    code.enc.AluMI(AluOp.Cmp, Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxNativeLimit)), -1)
    code.enc.Jcc(Cond.Ne, real)
    interrupt_return := self.ShimCall(code, depth, ShimId.Interrupt, some(leave))
    if js {
        code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, InterruptStep)
        code.enc.Jcc(Cond.E, step)
    }
    code.enc.Bind(real)
    lowest := Trunc[i32](layout.FrameDescriptor - self.frame_size)
    code.enc.Lea(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbp, lowest))
    if self.frame_size > ProbePage {
        code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rbp)
        code.enc.JccShort(Cond.A, range)
    }
    code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxStackLimit)))
    code.enc.JccShort(Cond.B, range)
    code.enc.FrameAdjustSp(false, Trunc[i32](reserve))
    restored := ColdSite(mut code.enc, track)
    code.enc.Jmp(self.resume_label)
    code.enc.Bind(range)
    range_return := self.ShimCall(code, depth, ShimId.StackRangeError, none)
    code.enc.Bind(leave)
    ShortTail(mut code.enc)
    if js {
        code.enc.Bind(step)
        if self.osr {
            code.enc.MovRI(Width.W64, Gpr.Rax, Trunc[i32](word.Fallback))
            ShortTail(mut code.enc)
        } else {
            CallTearDown(mut code.enc)
            code.enc.JmpStub(SharedStubId.EnterRay.Id())
        }
    }
    return LimitSites(allocated: allocated, interrupt_return: interrupt_return, restored: restored,
        range: range, range_return: range_return, leave: leave, step: step)
}

// The bytes `limit_slow` lowers rsp by from rbp - 8: the shadow space and 8 for alignment, so rsp is rbp - 48.
const CallSlowReserve: int = ShimShadowBytes + layout.FrameWordBytes

// Round the depth that places the top of Win64 shadow space at or below the closure's lowest address up to the
// call alignment. The descriptor push is already live at this branch.
const HeliosLimitReserve: int = ((ShimShadowBytes - layout.HeliosClosure + CallAlign - 1) / CallAlign) * CallAlign - layout.FrameWordBytes

// Frame.DepthSlow is `depth_slow`, entered after the increment with rsp lowered (16-aligned): it takes the
// increment back, reserves the RangeError shim's shadow space below the frame, calls it, and leaves by the short
// tail with its `EXC` in rax.
Frame.DepthSlow(&self, code: mut masm_x64.Asm, track: bool): DepthSites {
    code.enc.Bind(self.depth_label)
    code.enc.StepM(masm_x64.StepOp.Dec, Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth)))
    // The shadow space and pushed return address can skip a page when the small frame's bottom is untouched.
    if self.frame_size <= ProbePage && self.frame_size + ShimShadowBytes + layout.FrameWordBytes > ProbePage {
        code.enc.TestMR(Width.W32, Mem.At(Gpr.Rsp), Gpr.Rax)
    }
    code.enc.FrameAdjustSp(true, Trunc[i32](ShimShadowBytes))
    allocated := ColdSite(mut code.enc, track)
    if self.helios_default {
        HeliosDefaultHomes(mut code.enc)
    }
    // The branch reaches here at the prologue's depth, before any body adjustment to sp_off.
    leave := self.ShimCall(code, layout.FrameWordBytes + self.frame_size + ShimShadowBytes, ShimId.DepthRangeError, none)
    ShortTail(mut code.enc)
    return DepthSites(allocated: allocated, leave: leave)
}

// ShimCall is a prologue slow path's shim call at static depth `depth`: the exit record (rbp to exit_fp,
// the return pc to exit_pc) and no lumen_fp store, since the caller already stored cx.lumen_fp at the push;
// then `call [rip + ShimSlot(id)]` and, with a target, the sentinel test.
Frame.ShimCall(&self, code: mut masm_x64.Asm, depth: int, id: ShimId, sentinel: ?Label): Label {
    return CallShimSeq(code, self.abi, depth, id, id.Effects(), none, sentinel)
}

// CallTearDown removes the native frame without returning: `lea rsp, [rbp + 0]; pop rbp`.
CallTearDown(e: mut masm_x64.Enc) {
    e.FrameRestoreSp()
    e.FramePopBase()
}

/// Tears down an active Helios frame (`dec js_depth`, `lea rsp, [rbp]`, `pop rbp`) and tail-jumps
/// to `SharedStubId.EnterRay`, returning the `jmp` instruction label.
export Frame.DetourEnterRay(&self, code: mut masm_x64.Asm): Label {
    if self.frame_size == 0 {
        code.enc.Refuse(Fault.BadForm)
        return Label(id: 0)
    }
    code.enc.StepM(masm_x64.StepOp.Dec, Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth)))
    CallTearDown(mut code.enc)
    detour_jump := code.enc.NewLabel()
    code.enc.Bind(detour_jump)
    code.enc.JmpStub(SharedStubId.EnterRay.Id())
    return detour_jump
}
