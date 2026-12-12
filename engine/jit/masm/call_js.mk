// Why: Default-form JS calls from compiled code must reserve a full Lumen frame on the VM stack, dispatch through the agent-local overlay or cluster code table, and pop the frame on return.
// What: `JsCall`, `JsCallMaxArgs`, `JsPushSlow`, `JsCallSite`, `Frame.CallJs`, `Frame.EmitJsPushSlow`, `Frame.EmitJsPushSlowRet`, and `Glint.CallJs`.
// How: Checks VM stack capacity (branching out of line to `FramePush` and retrying so memory sources reload), writes Lumen cells and `cx` links, calls the overlay or cluster entry, and restores `vm_sp`, `lumen_fp`, and `realm`.

import layout
import oct_heap.word
import masm_x64

// Default-form JS call sequence (`Frame.CallJs` and `Glint.CallJs`):
//   retry:
//     mov    r10, [callee]                       ; the closure's value word (function object, caller-guarded)
//     mov    eax, r10d                           ; its cage index
//     mov    eax, [r14 + rax*8 + function_index] ; the function index
//     and    eax, 0x0FFF_FFFF                    ; masked into the code table
//     mov    r8d, eax
//     shl    r8, 4                               ; 16-byte entries
//     add    r8, [r15 + code_table]              ; the function entry: address, A and R
//     movzx  ecx, word [r8 + A]
//     (mov edx, argc; cmp ecx, edx; cmovb ecx, edx  when argc > 0: max(argc, A))
//     movzx  edx, word [r8 + R]
//     add    ecx, edx                            ; R + max(argc, A)
//     mov    r9, [r15 + vm_sp]                   ; the callee frame's offset
//     lea    rdx, [r9 + rcx*8 + 64]              ; its top: vm_sp + 8 * (8 + R + max(argc, A)), no multiply
//     cmp    rdx, [r15 + vm_limit]
//     ja     push_slow                           ; out of line: the FramePush shim, then retry
//     mov    r11, [r15 + vm_base]
//     add    r11, r9                             ; the callee frame's address
//     cells 0 to 7 + argc                        ; header, `this`, arguments; cell 1 with the args-only bit
//     mov    [r15 + vm_sp], rdx                  ; the full frame
//     mov    [r15 + lumen_fp], r9                ; the frame a walk finds from the callee's first safepoint
//     mov    [save], r9                          ; kept across the call in the caller's native slot
//     mov    rbx, r11                            ; the callee's Lumen base
//     mov    rcx, [r15 + tier_budget]            ; agent-local overlay word
//     test   rcx, rcx
//     je     overlay_fallback
//     cmp    eax, [rcx - 64]                     ; guard against fn_index >= committed entries
//     jae    overlay_fallback
//     shl    rax, BudgetEntryShift
//     mov    rcx, [rcx + rax + overlay]
//     test   rcx, rcx
//     jne    overlay_hit
//   overlay_fallback:
//     mov    rcx, [r8 + address]                 ; cluster entry fallback when absent, out of range, or 0
//   overlay_hit:
//     call   rcx
//   ret:
//     mov    rcx, [save]
//     mov    rdx, [r15 + vm_base]
//     mov    r8, [rdx + rcx + caller_realm]      ; the returning frame's saved realm
//     mov    [r15 + realm], r8
//     mov    [r15 + vm_sp], rcx                  ; the pop
//     mov    rcx, [rbp - 16]                     ; the caller's own Lumen offset
//     (btr   rcx, 63                             ; Helios: fast entry slot holds an ancestor's with bit 63)
//     mov    [r15 + lumen_fp], rcx
//     (lea   rbx, [rdx + rcx])                   ; Glint: its base back, since the callee may have used rbx
//     cmp    rax, -2
//     jae    sentinel                            ; post-call sentinel test
// The call is a safepoint without an exit record: the callee writes its own before any shim call, and the walk
// reaches this frame through the callee's rbp chain. Registers: rax, rcx, rdx and r8 to r11 are the
// sequence's scratch; every allocatable register is clobbered by the call.

/// The operands of a default-form JS call. Every source is a memory operand based on rbx (a Lumen cell)
/// or rbp (a native frame slot) with no index, because the frame-push slow path is a safepoint after which the
/// sequence reloads them: no reference waits in a register across it.
export struct JsCall {
    /// The closure's value word: a function object, proven by the caller's guard.
    export callee: Mem
    /// `this`.
    export this: Mem
    /// Argument 0's word; argument i is `8 i` bytes above it (a Lumen register run).
    export args: Mem
    /// The argument count, written to cell 3; 0 to `JsCallMaxArgs`.
    export argc: int
    /// `new_target`, or none for `[[Call]]`, which stores `undefined`.
    export new_target: ?Mem
    /// The register whose value is cell 2, the return state of a generated caller: rbp for both
    /// tiers; not one of the sequence's scratch registers.
    export return_state: Gpr
    /// The rbp-based native slot that holds the callee frame's offset across the call, the caller's own (Glint: a
    /// scratch slot; Helios: a spill slot), aligned and above the shadow space.
    export save: Mem
    /// Where an `EXC` or `TERM` result jumps.
    export sentinel: Label
}

/// The largest argument count a default-form call writes inline (the cells' displacements stay disp32).
export const JsCallMaxArgs: int = 65535

/// The frame-push slow path a `Frame.CallJs` left for its emitter to place out of line (`Frame.EmitJsPushSlow`;
/// Glint queues it): the reservation's failure branch target, the sequence's start, the sentinel target and the
/// static depth at the call.
export struct JsPushSlow {
    /// Bound by `EmitJsPushSlow`: the target of the `ja` after the reservation.
    export entry: Label
    /// Bound at the sequence's start: the slow path jumps back here once `vm_limit` is raised.
    export retry: Label
    /// The call's sentinel target, where the shim's `EXC` (a RangeError at the reservation's end) jumps.
    export sentinel: Label
    /// rbp - rsp at the call.
    export depth: int
}

/// What `Frame.CallJs` returns: the return address's label (a stack map's key) and the slow path to place.
export struct JsCallSite {
    /// Bound right after the `call`.
    export ret: Label
    /// The frame-push slow path, which the caller emits out of line with `Frame.EmitJsPushSlow`.
    export slow: JsPushSlow
}

// TierBudgetTable's 64-byte header precedes cx.tier_budget and holds the committed entry count at offset 0 (tier_budget.mk:17-22).
const BudgetHeaderBytes: int = 64

/// Emits a default-form JS call at the frame's static depth and the pop and sentinel test after it.
/// Refused (`BadForm`), with nothing emitted, before the prologue, in a frame of a kind other than Glint or Helios, at
/// an unaligned static depth or one without room for shadow space below the fixed slots, with a source
/// that is not unindexed rbx/rbp memory or whose argument run exceeds disp32, an invalid save slot, a
/// `return_state` among the scratch registers, or an argc out of range. The caller
/// emits `site.slow` out of line (`EmitJsPushSlow`). O(argc).
export Frame.CallJs(&self, code: mut masm_x64.Asm, c: &JsCall): JsCallSite {
    slow := JsPushSlow(entry: code.enc.NewLabel(), retry: code.enc.NewLabel(), sentinel: c.sentinel, depth: self.sp_off)
    site := JsCallSite(ret: code.enc.NewLabel(), slow: slow)
    if !self.CallJsOk(c) {
        code.enc.Refuse(Fault.BadForm)
        return site
    }
    code.enc.Bind(slow.retry)
    CallJsReserve(mut code.enc, c, slow.entry)
    CallJsCells(mut code.enc, c)
    // Read the agent-local overlay word of cx.tier_budget first,
    // guarding against null cx.tier_budget and fn_index >= [cx.tier_budget - 64] committed count;
    // when non-zero, call it instead of the cluster function entry.
    overlay_hit := code.enc.NewLabel()
    overlay_fallback := code.enc.NewLabel()
    code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxTierBudget)))
    code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    code.enc.JccShort(Cond.E, overlay_fallback)
    code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rax, Mem.Plus(Gpr.Rcx, -Trunc[i32](BudgetHeaderBytes)))
    code.enc.JccShort(Cond.Ae, overlay_fallback)
    code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rax, Trunc[u8](layout.BudgetEntryShift))
    code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Indexed(Gpr.Rcx, Gpr.Rax, Scale.S1, Trunc[i32](layout.BudgetOverlay)))
    code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    code.enc.JccShort(Cond.Ne, overlay_hit)
    code.enc.Bind(overlay_fallback)
    code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R8, Trunc[i32](layout.CodeEntryAddr)))
    code.enc.Bind(overlay_hit)
    code.CallR(Gpr.Rcx)
    code.enc.Bind(site.ret)
    self.CallJsPop(mut code.enc, c)
    CallSentinelJump(mut code.enc, c.sentinel)
    return site
}

/// Emits the frame-push slow path s of a `CallJs` out of line (3.8 row 3, L1-61's runtime function): the
/// `FramePush` shim with the needed `vm_sp` (in rdx at the branch) as argument 1 under the frame's ABI (SysV moves
/// it to rsi), its sentinel test, and the jump
/// back to the sequence's start, which reloads every source. O(1).
export Frame.EmitJsPushSlow(&self, code: mut masm_x64.Asm, s: &JsPushSlow) {
    _ = self.EmitJsPushSlowRet(code, s)
}

/// Emits the frame-push slow path s of a `CallJs` out of line and returns the `FramePush` shim return-PC label
/// for stack-map emission. O(1).
export Frame.EmitJsPushSlowRet(&self, code: mut masm_x64.Asm, s: &JsPushSlow): Label {
    if !self.CallBodyReady(s.depth) {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    code.enc.Bind(s.entry)
    // Argument 1 is the needed vm_sp, in rdx at the branch: Win64's argument 1 already, SysV's moves to rsi.
    a1 := self.ShimArg(1) else {
        code.enc.Refuse(Fault.BadForm)
        return code.enc.NewLabel()
    }
    if a1 != Gpr.Rdx {
        code.enc.MovRR(Width.W64, a1, Gpr.Rdx)
    }
    lumen := if self.kind == layout.FrameKindGlint { some(Trunc[i32](layout.GlintLumenOffset)) } else { none }
    ret := CallShimSeq(code, self.abi, s.depth, ShimId.FramePush, ShimId.FramePush.Effects(), lumen, some(s.sentinel))
    code.enc.Jmp(s.retry)
    return ret
}

/// `Frame.CallJs` for Glint, its frame-push slow path queued for `Glint.EmitDeferred`. The caller has written every
/// live value word back to its cell. Returns the return address's label. O(argc).
export Glint.CallJs(mut self, c: &JsCall): Label {
    site := self.frame.CallJs(mut self.code, c)
    self.Queue(CallSlow(kind: CallSlowKind.FramePush, entry: site.slow.entry, resume: site.slow.retry, sentinel: c.sentinel, depth: site.slow.depth, op: 0, pc: 0))
    return site.ret
}

// The high half of cell 1 with the args-only bit set (bit 33 of the word, bit 1 of its high half).
const CallArgsOnlyHigh: i32 = Trunc[i32](1 << (layout.LumenArgsOnlyBit - 8 * layout.ValueHighHalf))

// CallJsScratch is true for the sequence's scratch registers, which hold its own values.
CallJsScratch(r: Gpr): bool {
    return r == Gpr.Rax || r == Gpr.Rcx || r == Gpr.Rdx || r == Gpr.R8 || r == Gpr.R9 || r == Gpr.R10 || r == Gpr.R11
}

// CallJsSource is true for a memory operand the sequence may read: rbx- or rbp-based, no index.
CallJsSource(m: &Mem): bool {
    b := m.base else {
        return false
    }
    return (b == Gpr.Rbx || b == Gpr.Rbp) && m.index.IsNone() && m.target.IsNone()
}

// Frame.CallJsOk checks CallJs's refusals but the label ones.
Frame.CallJsOk(&self, c: &JsCall): bool {
    if !self.CallBodyReady(self.sp_off) {
        return false
    }
    if self.kind != layout.FrameKindGlint && self.kind != layout.FrameKindHelios {
        return false
    }
    if c.argc < 0 || c.argc > JsCallMaxArgs || CallJsScratch(c.return_state) {
        return false
    }
    if !CallJsSource(&c.callee) || !CallJsSource(&c.this) || !CallJsSource(&c.args) {
        return false
    }
    if c.argc > 0 && i64(c.args.disp) + Cast[i64]((c.argc - 1) * layout.LumenCellBytes) > 0x7FFF_FFFF {
        return false
    }
    if nt := c.new_target {
        if !CallJsSource(&nt) {
            return false
        }
    }
    sb := c.save.base else {
        return false
    }
    d := Cast[int](c.save.disp)
    return sb == Gpr.Rbp && c.save.index.IsNone() && c.save.target.IsNone() && d % layout.FrameWordBytes == 0 &&
        d <= self.CallFixedBottom() - layout.FrameWordBytes && d >= ShimShadowBytes - self.sp_off
}

// CallJsReserve loads the callee's function entry and reserves its full frame: rdx the new vm_sp, r9 the
// frame's offset, r8 the entry, r10 the closure, eax the function index; to `slow` when it is above vm_limit.
CallJsReserve(e: mut masm_x64.Enc, c: &JsCall, slow: Label) {
    e.MovRM(Width.W64, Gpr.R10, c.callee)
    e.MovRR(Width.W32, Gpr.Rax, Gpr.R10)
    e.MovRM(Width.W32, Gpr.Rax, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.ClosureFunctionIndex)))
    e.AluRI(AluOp.And, Width.W32, Gpr.Rax, Trunc[i32](layout.DescriptorIndexMask))
    e.MovRR(Width.W32, Gpr.R8, Gpr.Rax)
    e.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.R8, Trunc[u8](layout.CodeEntryShift))
    e.AluRM(AluOp.Add, Width.W64, Gpr.R8, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    e.MovzxRM(Width.W32, Gpr.Rcx, Width.W16, Mem.Plus(Gpr.R8, Trunc[i32](layout.CodeEntryArity)))
    if c.argc > 0 {
        // max(argc, A), branch-free.
        e.MovRI(Width.W32, Gpr.Rdx, Trunc[i32](c.argc))
        e.AluRR(AluOp.Cmp, Width.W32, Gpr.Rcx, Gpr.Rdx)
        e.CmovRR(Cond.B, Width.W32, Gpr.Rcx, Gpr.Rdx)
    }
    e.MovzxRM(Width.W32, Gpr.Rdx, Width.W16, Mem.Plus(Gpr.R8, Trunc[i32](layout.CodeEntryRegs)))
    e.AluRR(AluOp.Add, Width.W32, Gpr.Rcx, Gpr.Rdx)
    e.MovRM(Width.W64, Gpr.R9, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmSp)))
    e.Lea(Width.W64, Gpr.Rdx, Mem.Indexed(Gpr.R9, Gpr.Rcx, Scale.S8, Trunc[i32](layout.LumenHeaderBytes)))
    e.AluRM(AluOp.Cmp, Width.W64, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmLimit)))
    e.Jcc(Cond.A, slow)
}

// CallJsCells writes the callee frame at r11 = vm_base + r9: cells 0 to 7 + argc, then vm_sp, lumen_fp,
// the save slot and rbx. rcx is the copy scratch.
CallJsCells(e: mut masm_x64.Enc, c: &JsCall) {
    e.MovRM(Width.W64, Gpr.R11, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmBase)))
    e.AluRR(AluOp.Add, Width.W64, Gpr.R11, Gpr.R9)
    // Cell 0: the caller's frame, the innermost Lumen frame until now.
    CallJsCopy(e, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)), layout.LumenCallerVmSp)
    // Cell 1: the function index with the args-only bit.
    e.MovMR(Width.W32, CallCell(layout.LumenCodeRecord), Gpr.Rax)
    e.MovMI(Width.W32, CallCell(layout.LumenCodeRecord + layout.ValueHighHalf), CallArgsOnlyHigh)
    // Cell 2: the return state; cell 3: argc; cell 4: the caller's realm.
    e.MovMR(Width.W64, CallCell(layout.LumenReturnState), c.return_state)
    e.MovMI(Width.W64, CallCell(layout.LumenArgc), Trunc[i32](c.argc))
    CallJsCopy(e, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)), layout.LumenCallerRealm)
    // Cells 5 to 7: the callee, new_target, this.
    e.MovMR(Width.W64, CallCell(layout.LumenCallee), Gpr.R10)
    if nt := c.new_target {
        CallJsCopy(e, nt, layout.LumenNewTarget)
    } else {
        e.MovAbs(Gpr.Rcx, Trunc[i64](word.Undefined))
        e.MovMR(Width.W64, CallCell(layout.LumenNewTarget), Gpr.Rcx)
    }
    CallJsCopy(e, c.this, layout.LumenThis)
    for i in 0..c.argc {
        src := Mem(base: c.args.base, index: none, scale: Scale.S1, disp: c.args.disp + Trunc[i32](i * layout.LumenCellBytes), target: none)
        CallJsCopy(e, src, layout.LumenArgs + i * layout.LumenCellBytes)
    }
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmSp)), Gpr.Rdx)
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)), Gpr.R9)
    e.MovMR(Width.W64, c.save, Gpr.R9)
    e.MovRR(Width.W64, Gpr.Rbx, Gpr.R11)
}

// CallCell is the callee frame's cell at byte displacement d, `[r11 + d]`.
CallCell(d: int): Mem {
    return Mem.Plus(Gpr.R11, Trunc[i32](d))
}

// CallJsCopy copies the word at src to the callee frame's cell at byte displacement d through rcx.
CallJsCopy(e: mut masm_x64.Enc, src: Mem, d: int) {
    e.MovRM(Width.W64, Gpr.Rcx, src)
    e.MovMR(Width.W64, CallCell(d), Gpr.Rcx)
}

// Frame.CallJsPop is the pop after the call: vm_sp back to the callee frame's base, the caller's own Lumen
// offset back to cx.lumen_fp (bit 63 cleared in Helios), the saved realm, and Glint's rbx.
// rax, the result, is kept.
Frame.CallJsPop(&self, e: mut masm_x64.Enc, c: &JsCall) {
    e.MovRM(Width.W64, Gpr.Rcx, c.save)
    e.MovRM(Width.W64, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmBase)))
    e.MovRM(Width.W64, Gpr.R8, Mem.Indexed(Gpr.Rdx, Gpr.Rcx, Scale.S1, Trunc[i32](layout.LumenCallerRealm)))
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)), Gpr.R8)
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxVmSp)), Gpr.Rcx)
    if self.kind == layout.FrameKindGlint {
        e.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintLumenOffset)))
        e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)), Gpr.Rcx)
        e.Lea(Width.W64, Gpr.Rbx, Mem.Indexed(Gpr.Rdx, Gpr.Rcx, Scale.S1, NoDisp))
    } else {
        e.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.HeliosLumenOffset)))
        e.BtrRI(Width.W64, Gpr.Rcx, Trunc[u8](layout.HeliosNotOwnLumenBit))
        e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)), Gpr.Rcx)
    }
}
