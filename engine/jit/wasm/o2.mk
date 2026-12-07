// Tier 2 `Helios-Wasm O2` peak optimizing x86-64 code generator core (`o2.mk`):
// top-level `CompileHeliosO2` / `CompileHeliosO2FromIr` drivers, `FrameKindWasm = 6`
// prologue/probe/epilogue, hardware trap-site recording, unified VEX(AVX)/SSE2 helpers,
// value load/store utilities, and RPO basic-block + instruction emission loop.
// 100% pure safe Mk (zero unsafe).

import layout
import masm
import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// Deferred out-of-line parallel-move trampoline emitted after the RPO body for critical branches / `br_table`.
struct DeferredEdgeStub {
    stub_label: masm_x64.Label
    target_blk: wasm_ir.BlockId
    args_off: u32
    args_len: u16
}

// Tier 2 `Helios-Wasm O2` x86-64 codegen context for one SSA `wasm_ir.Func`.
view struct O2 {
    a: &Arena
    m: &wasm.WasmModule
    f: &wasm_ir.Func
    ra: &O2RegAlloc
    code: masm_x64.Asm
    opts: CompileOptions
    defined_func_idx: u32
    func_idx: u32
    caller_overflow_slots: u32
    frame_bytes: i32
    // Code label per IR basic block (indexed by `BlockId`).
    block_labels: []masm_x64.Label
    // Out-of-line critical-edge parallel-move trampolines bound after RPO body.
    edge_stubs: List[DeferredEdgeStub]
    // Pending hardware trap sites resolved after `Enc.Finish`.
    trap_sites: List[PendingTrapSite]
    // Function prologue entry label (byte 0, target of direct `call rel32` / `jmp rel32` self-recursion).
    self_entry_label: masm_x64.Label
    // Shared function epilogue & trap labels.
    ret_label: masm_x64.Label
    trap_exit_label: masm_x64.Label
    stack_ovf_early_label: masm_x64.Label
    trap_oob_label: masm_x64.Label
    trap_unreach_label: masm_x64.Label
    trap_div_zero_label: masm_x64.Label
    trap_int_ovf_label: masm_x64.Label
    trap_inv_conv_label: masm_x64.Label
    trap_ind_type_label: masm_x64.Label
    trap_ind_null_label: masm_x64.Label
    trap_stack_ovf_label: masm_x64.Label
    trap_table_oob_label: masm_x64.Label
    used_traps: u16
    uses_trap_exit: bool
    uses_stack_ovf_early: bool
    // True iff `f` has any `ReturnCall(other)` or `ReturnCallIndirect` (could switch `r12` on return).
    has_other_tail_call: bool
    // True iff `f` contains `MemoryGrow`, `Call(other)`, `CallIndirect`, `ReturnCall(other)`, or `ReturnCallIndirect`.
    may_grow_mem_or_call_other: bool
}

// Converts a `wasm_ir.WasmIrError` into `WasmCompileError`.
MapIrError(e: wasm_ir.WasmIrError): WasmCompileError {
    kind := match e.kind {
        .OutOfMemory { WasmCompileErrorKind.OutOfMemory }
        .Limit { WasmCompileErrorKind.FrameTooLarge }
        .Decode | .InvalidModule | .InvalidFuncIdx { WasmCompileErrorKind.InvalidModule }
        _ { WasmCompileErrorKind.Internal }
    }
    return WasmCompileError(kind: kind, message: e.message)
}

// Top-level Tier 2 `Helios-Wasm O2` driver: builds & optimizes SSA IR, allocates registers, emits x86-64.
CompileHeliosO2Impl(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    def_i := Cast[int](defined_func_idx)
    if def_i < 0 || def_i >= m.codes.Len() || def_i >= m.func_type_indices.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "defined function index out of bounds")
    }
    var b_opts := wasm_ir.BuildOptions.Default(opts.guarded_mem0)
    var o_opts := wasm_ir.OptOptions.Default()
    if mt := m.MemTypeOf(0) {
        if max_p := mt.limits.max {
            b_opts.mem0_max_pages = max_p
        }
        o_opts.mem0_min_bytes = u64(mt.limits.min) * 65_536
    }
    f := wasm_ir.BuildAndOptimizeO2(a, m, defined_func_idx, b_opts, o_opts) else e {
        fail MapIrError(e)
    }
    return try CompileHeliosO2FromIrImpl(a, m, &f, defined_func_idx, opts)
}

// Compiles a pre-built/pre-verified `wasm_ir.Func` directly through `AllocateRegsO2` and `EmitO2X64`.
CompileHeliosO2FromIrImpl(
    a: &Arena,
    m: &wasm.WasmModule,
    f: &wasm_ir.Func,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    if Cast[int](f.type_idx) >= m.types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "function type index out of bounds")
    }
    ra := try AllocateRegsO2(a, m, f, opts.features)
    return try EmitO2X64(a, m, f, &ra, defined_func_idx, opts)
}

// Emits native x86-64 machine code for SSA `Func` `f` given its `O2RegAlloc` `ra`.
EmitO2X64(
    a: &Arena,
    m: &wasm.WasmModule,
    f: &wasm_ir.Func,
    ra: &O2RegAlloc,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    ft := &m.types[Cast[int](f.type_idx)]
    fn_abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()) else { fail OomErr() }
    func_idx := m.num_imported_funcs +% defined_func_idx

    // Compute exact stack frame size below `[rbp - 8]`, rounded up to `8 mod 16` so body `rsp` is 16-byte aligned!
    // Only C-ABI helper calls require `MinCallOutgoingBytes` (Win64 shadow + 4 stack args); pure Wasm calls need only overflow slots!
    var outgoing_bytes: i64 = i64(ra.max_call_overflow_slots) * i64(WasmArgSlotBytes)
    if ra.has_helper_calls && outgoing_bytes < i64(MinCallOutgoingBytes) {
        outgoing_bytes = i64(MinCallOutgoingBytes)
    }
    // `min_spill_off <= -16` (compact) or `<= -96` (full); bytes below `[rbp - 8]` = `(-min_spill_off) - 8 + outgoing_bytes`.
    var raw_frame: i64 = i64(-ra.min_spill_off) - 8 + outgoing_bytes
    if raw_frame < 8 {
        raw_frame = 8
    }
    rem := raw_frame % 16
    if rem < 8 {
        raw_frame += 8 - rem
    } else if rem > 8 {
        raw_frame += 24 - rem
    }
    if raw_frame > i64(MaxWasmFrameBytes) {
        fail WasmCompileError(kind: WasmCompileErrorKind.FrameTooLarge, message: "Helios-Wasm O2 stack frame exceeds 16 MiB limit")
    }
    frame_bytes := Trunc[i32](raw_frame)

    var has_other_tail := false
    var may_grow_or_other := false
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        var id := f.blocks[bi].first_inst
        for id != wasm_ir.NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & wasm_ir.InstFlagDead) == 0 {
                if inst.op == wasm_ir.IrOp.MemoryGrow || inst.op == wasm_ir.IrOp.CallIndirect ||
                    (inst.op == wasm_ir.IrOp.Call && Trunc[u32](inst.imm) != func_idx) {
                    may_grow_or_other = true
                }
            }
            id = inst.next
        }
        match f.blocks[bi].term {
            .ReturnCall(func_idx: tfi, args_off: _, args_len: _) {
                if tfi != func_idx {
                    has_other_tail = true
                    may_grow_or_other = true
                }
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee: _, args_off: _, args_len: _) {
                has_other_tail = true
                may_grow_or_other = true
            }
            _ {}
        }
    }

    var code := masm_x64.Asm.NewFor(a, opts.features)
    nb := f.blocks.Len()
    var block_labels := a.Slice[masm_x64.Label](nb) else { fail OomErr() }
    for bi in 0..nb {
        block_labels[bi] = code.enc.NewLabel()
    }

    self_entry_lbl := code.enc.NewLabel()
    ret_lbl := code.enc.NewLabel()
    trap_exit_lbl := code.enc.NewLabel()
    stack_ovf_early_lbl := code.enc.NewLabel()
    trap_oob_lbl := code.enc.NewLabel()
    trap_unreach_lbl := code.enc.NewLabel()
    trap_div_zero_lbl := code.enc.NewLabel()
    trap_int_ovf_lbl := code.enc.NewLabel()
    trap_inv_conv_lbl := code.enc.NewLabel()
    trap_ind_type_lbl := code.enc.NewLabel()
    trap_ind_null_lbl := code.enc.NewLabel()
    trap_stack_ovf_lbl := code.enc.NewLabel()
    trap_table_oob_lbl := code.enc.NewLabel()

    var st := O2(
        a: a,
        m: m,
        f: f,
        ra: ra,
        code: code,
        opts: opts,
        defined_func_idx: defined_func_idx,
        func_idx: func_idx,
        caller_overflow_slots: fn_abi.param_overflow_slots,
        frame_bytes: frame_bytes,
        block_labels: block_labels[..],
        edge_stubs: List[DeferredEdgeStub].New(a),
        trap_sites: List[PendingTrapSite].New(a),
        self_entry_label: self_entry_lbl,
        ret_label: ret_lbl,
        trap_exit_label: trap_exit_lbl,
        stack_ovf_early_label: stack_ovf_early_lbl,
        trap_oob_label: trap_oob_lbl,
        trap_unreach_label: trap_unreach_lbl,
        trap_div_zero_label: trap_div_zero_lbl,
        trap_int_ovf_label: trap_int_ovf_lbl,
        trap_inv_conv_label: trap_inv_conv_lbl,
        trap_ind_type_label: trap_ind_type_lbl,
        trap_ind_null_label: trap_ind_null_lbl,
        trap_stack_ovf_label: trap_stack_ovf_lbl,
        trap_table_oob_label: trap_table_oob_lbl,
        used_traps: 0,
        uses_trap_exit: false,
        uses_stack_ovf_early: false,
        has_other_tail_call: has_other_tail,
        may_grow_mem_or_call_other: may_grow_or_other,
    )

    // 1. Emit `FrameKindWasm = 6` prologue, stack check, guard-page probe, and incoming param parallel move.
    try st.EmitPrologue(&fn_abi)

    // 2. Emit every reachable basic block in `f.rpo_order` (16-byte align hot loop headers).
    n_rpo := f.rpo_order.Len()
    for ri in 0..n_rpo {
        b := f.rpo_order[ri]
        next_blk := if ri + 1 < n_rpo { f.rpo_order[ri + 1] } else { wasm_ir.NoBlock }
        if f.blocks[Cast[int](b)].is_loop_header {
            st.code.enc.Align(16)
        }
        st.code.enc.Bind(st.block_labels[Cast[int](b)])
        var id := f.blocks[Cast[int](b)].first_inst
        for id != wasm_ir.NoInst {
            try st.EmitInst(id)
            id = f.insts[Cast[int](id)].next
        }
        try st.EmitTerm(b, next_blk, &fn_abi)
    }

    // 3. Emit deferred critical-edge parallel-move trampolines.
    try st.EmitDeferredEdgeStubs()

    // 4. Emit shared return epilogue & referenced trap thunks.
    st.EmitEpilogueAndTraps()

    // 5. Finalize `masm_x64`, resolve trap-site offsets, and return owned `CompiledWasmFunc` with `WasmTier.HeliosO2`.
    st.code.enc.Finish() else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "Helios-Wasm O2 masm_x64 Finish failed")
    }
    return try st.ExtractCompiled(a)
}

// --- Prologue, Epilogue, Traps & Output Extraction ---

// Returns true iff this function saves/restores any extended callee-saved GPR (`r13`, `rbx`, `r14`, or `r15`).
O2.HasAnySavedGpr(&self): bool {
    return self.ra.uses_r13 || self.ra.uses_rbx || self.ra.uses_r14 || self.ra.uses_r15
}

// Restores every callee-saved GPR allocated in this frame (used by normal returns, trap exits, and true tail calls).
O2.EmitRestoreCalleeSaved(mut self) {
    if self.ra.uses_r13 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegCalleeSaved, MemOff(RegFp, self.ra.r13_save_off))
    }
    if self.ra.uses_rbx {
        self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegFp, self.ra.rbx_save_off))
    }
    if self.ra.uses_r14 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegCageBase, MemOff(RegFp, self.ra.r14_save_off))
    }
    if self.ra.uses_r15 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegCx, MemOff(RegFp, self.ra.r15_save_off))
    }
}

O2.EmitPrologue(mut self, fn_abi: &FuncAbi): WasmCompileError!void {
    desc := masm.Descriptor(layout.FrameKindWasm, self.opts.code_index & layout.DescriptorIndexMask) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "invalid FrameKindWasm descriptor")
    }
    // 1. Bind `self_entry_label` at byte 0 for direct `call rel32` / `jmp rel32` self-recursion,
    // then establish standard `FrameKindWasm = 6` header: `[rbp + 8] = ret_pc`, `[rbp + 0] = caller_rbp`, `[rbp - 8] = desc`.
    self.code.enc.Bind(self.self_entry_label)
    self.code.enc.PushR(masm_x64.Gpr.Rbp)
    self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rbp, masm_x64.Gpr.Rsp)
    self.code.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))

    // 2. Allocate fixed frame (16-byte aligned `rsp`) + native stack-overflow check (with 4 KiB guard-page probe for large frames).
    if self.frame_bytes <= WasmProbePageBytes {
        self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, self.frame_bytes)
        if self.opts.emit_stack_check {
            // Fast 1-branch stack check: when `stack_limit == 0` (disabled), unsigned `rsp < 0` is always false!
            self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsp, MemOff(RegVmCtx, OffVmStackLimit))
            if self.HasAnySavedGpr() {
                self.uses_stack_ovf_early = true
                self.code.enc.Jcc(masm_x64.Cond.B, self.stack_ovf_early_label)
            } else {
                self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapStackOverflow))
            }
        }
    } else {
        if self.opts.emit_stack_check {
            skip_stk := self.code.enc.NewLabel()
            self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmStackLimit))
            self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
            self.code.enc.Jcc(masm_x64.Cond.E, skip_stk)
            self.code.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, self.frame_bytes)
            self.code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsp, RegScratch)
            if self.HasAnySavedGpr() {
                self.uses_stack_ovf_early = true
                self.code.enc.Jcc(masm_x64.Cond.B, self.stack_ovf_early_label)
            } else {
                self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapStackOverflow))
            }
            self.code.enc.Bind(skip_stk)
        }
        probe := self.code.enc.NewLabel()
        self.code.enc.MovRI(masm_x64.Width.W64, RegScratch, -WasmProbePageBytes)
        self.code.enc.Bind(probe)
        self.code.enc.TestMR(masm_x64.Width.W32, MemIdx(masm_x64.Gpr.Rsp, RegScratch, masm_x64.Scale.S1, OffZero), RegScratch)
        self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegScratch, WasmProbePageBytes)
        last := self.frame_bytes - (self.frame_bytes % WasmProbePageBytes)
        self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, RegScratch, -last)
        self.code.enc.Jcc(masm_x64.Cond.Ge, probe)
        neg_fb := -self.frame_bytes
        self.code.enc.Lea(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rsp, neg_fb))
        self.code.enc.TestMR(masm_x64.Width.W32, masm_x64.Mem.At(RegScratch), RegScratch)
        self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, self.frame_bytes)
    }

    // 3. Save allocated callee-saved GPRs (`r13`, `rbx`, `r14`, `r15`) BEFORE incoming param moves may write them!
    if self.ra.uses_r13 {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, self.ra.r13_save_off), RegCalleeSaved)
    }
    if self.ra.uses_rbx {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, self.ra.rbx_save_off), RegMem0Base)
    }
    if self.ra.uses_r14 {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, self.ra.r14_save_off), RegCageBase)
    }
    if self.ra.uses_r15 {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, self.ra.r15_save_off), RegCx)
    }

    // 4. Parallel-move incoming ABI parameters into their allocated EntryBlock `O2ValLoc`s
    // (zero instructions emitted for every parameter whose regalloc matched its ABI register hint!).
    entry_params := self.f.BlockParams(wasm_ir.EntryBlock)
    var pmoves := List[ParallelMove].New(self.a)
    for i in 0..entry_params.Len() {
        if i >= fn_abi.params.Len() {
            break
        }
        pv := entry_params[i]
        dst := ValLocToMoveLoc(self.ValLoc(pv)) else { continue }
        p := fn_abi.params[i]
        ty := self.f.ValType(pv)
        src := match p.kind {
            .Gpr { MoveLoc.OfGpr(p.gpr) }
            .Xmm { MoveLoc.OfXmm(p.xmm) }
            .Overflow {
                src_off := OffCallerOverflowBase + Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
                if ty == wasm_ir.IrType.V128 {
                    MoveLoc.OfMem16U(RegFp, src_off)
                } else {
                    MoveLoc.OfMem8(RegFp, src_off)
                }
            }
        }
        pmoves.Push(ParallelMove(src: src, dst: dst, ty: ty)) else { fail OomErr() }
    }
    try EmitParallelMoves(self.a, mut self.code.enc, self.opts.features, pmoves.Items())
    // Note: Tier 2 `Helios-Wasm O2` is already top tier and emits NO tier-up budget countdown!
}

// Emits inline frame teardown (restoring any saved `r13`/`rbx`/`r14`/`r15`) and `ret`.
O2.EmitFrameReturn(mut self) {
    self.EmitRestoreCalleeSaved()
    self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
    self.code.enc.PopR(RegFp)
    self.code.enc.Ret()
}

O2.EmitEpilogueAndTraps(mut self) {
    self.code.enc.Bind(self.ret_label)
    self.EmitFrameReturn()

    if self.uses_trap_exit || self.used_traps != 0 || self.trap_sites.Len() > 0 {
        self.EmitTrapThunk(TrapOutOfBounds, self.trap_oob_label)
        self.EmitTrapThunk(TrapUnreachable, self.trap_unreach_label)
        self.EmitTrapThunk(TrapIntDivByZero, self.trap_div_zero_label)
        self.EmitTrapThunk(TrapIntOverflow, self.trap_int_ovf_label)
        self.EmitTrapThunk(TrapInvalidConversion, self.trap_inv_conv_label)
        self.EmitTrapThunk(TrapIndirectCallTypeMismatch, self.trap_ind_type_label)
        self.EmitTrapThunk(TrapIndirectCallNull, self.trap_ind_null_label)
        self.EmitTrapThunk(TrapStackOverflow, self.trap_stack_ovf_label)
        self.EmitTrapThunk(TrapTableOutOfBounds, self.trap_table_oob_label)

        self.code.enc.Bind(self.trap_exit_label)
        self.code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), masm_x64.Gpr.Rax)
        self.EmitFrameReturn()
    }
    if self.uses_stack_ovf_early {
        // Prologue stack-overflow trap taken before `r13` was saved or modified: return cleanly without restoring `r13`.
        self.code.enc.Bind(self.stack_ovf_early_label)
        self.code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), i32(TrapStackOverflow))
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.Ret()
    }
}

O2.EmitTrapThunk(mut self, kind: u8, lbl: masm_x64.Label) {
    bit := u16(1) << u16(kind)
    if (self.used_traps & bit) == 0 {
        return
    }
    self.code.enc.Bind(lbl)
    self.code.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, i32(kind))
    self.code.enc.Jmp(self.trap_exit_label)
}

O2.UseTrap(mut self, kind: u8): masm_x64.Label {
    self.uses_trap_exit = true
    self.used_traps = self.used_traps | (u16(1) << u16(kind))
    return match kind {
        TrapOutOfBounds { self.trap_oob_label }
        TrapUnreachable { self.trap_unreach_label }
        TrapIntDivByZero { self.trap_div_zero_label }
        TrapIntOverflow { self.trap_int_ovf_label }
        TrapInvalidConversion { self.trap_inv_conv_label }
        TrapIndirectCallTypeMismatch { self.trap_ind_type_label }
        TrapIndirectCallNull { self.trap_ind_null_label }
        TrapStackOverflow { self.trap_stack_ovf_label }
        TrapTableOutOfBounds { self.trap_table_oob_label }
        _ { self.trap_unreach_label }
    }
}

O2.RecordHardwareTrap(mut self, kind: u8): WasmCompileError!void {
    self.uses_trap_exit = true
    fault_lbl := self.code.enc.NewLabel()
    self.code.enc.Bind(fault_lbl)
    self.trap_sites.Push(PendingTrapSite(
        fault_label: fault_lbl,
        handler_label: self.trap_exit_label,
        kind: kind,
    )) else { fail OomErr() }
}

O2.ExtractCompiled(&self, a: &Arena): WasmCompileError!CompiledWasmFunc from a {
    raw_bytes := self.code.enc.Bytes()
    var out_code := List[u8].New(a)
    out_code.Resize(raw_bytes.Len(), 0) else { fail OomErr() }
    (mut out_code.ItemsMut()).CopyFrom(raw_bytes)

    raw_relocs := self.code.enc.Relocs()
    var out_relocs := List[masm_x64.Reloc].New(a)
    for r in raw_relocs {
        out_relocs.Push(r) else { fail OomErr() }
    }

    var out_traps := List[TrapSiteOffset].New(a)
    for pt in self.trap_sites.Items() {
        f_off := self.code.enc.LabelOffset(pt.fault_label) else {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unbound O2 trap fault label")
        }
        h_off := self.code.enc.LabelOffset(pt.handler_label) else {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unbound O2 trap handler label")
        }
        out_traps.Push(TrapSiteOffset(
            fault_off: Trunc[u32](f_off),
            handler_off: Trunc[u32](h_off),
            kind: pt.kind,
        )) else { fail OomErr() }
    }

    return CompiledWasmFunc(
        code: out_code.Done()[..],
        code_len: Trunc[u32](self.code.enc.CodeLen()),
        trap_sites: out_traps.Done()[..],
        frame_bytes: Trunc[u32](self.frame_bytes),
        func_idx: self.func_idx,
        tier: WasmTier.HeliosO2,
        relocs: out_relocs.Done()[..],
    )
}

// --- Value Location & Immediate Query Helpers ---

O2.ValLoc(&self, v: wasm_ir.ValId): O2ValLoc {
    if v == wasm_ir.NoVal || Cast[int](v) >= self.ra.locs.Len() {
        return O2ValLoc(kind: O2LocKind.None, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, rbp_off: 0)
    }
    return self.ra.locs[Cast[int](v)]
}

O2.UseAvx(&self): bool {
    return self.opts.features.Has(cpu.Feature.Avx)
}

// Returns constant u32 value if `v` is defined by a live `ConstI32`.
O2.TryConstI32(&self, v: wasm_ir.ValId): ?u32 {
    if v == wasm_ir.NoVal || Cast[int](v) >= self.f.values.Len() {
        return none
    }
    di := self.f.values[Cast[int](v)].def_inst
    if di == wasm_ir.NoInst {
        return none
    }
    inst := &self.f.insts[Cast[int](di)]
    if inst.op == wasm_ir.IrOp.ConstI32 && (inst.flags & wasm_ir.InstFlagDead) == 0 {
        return some(Trunc[u32](inst.imm))
    }
    return none
}

// Returns constant u64 value if `v` is defined by a live `ConstI64`.
O2.TryConstI64(&self, v: wasm_ir.ValId): ?u64 {
    if v == wasm_ir.NoVal || Cast[int](v) >= self.f.values.Len() {
        return none
    }
    di := self.f.values[Cast[int](v)].def_inst
    if di == wasm_ir.NoInst {
        return none
    }
    inst := &self.f.insts[Cast[int](di)]
    if inst.op == wasm_ir.IrOp.ConstI64 && (inst.flags & wasm_ir.InstFlagDead) == 0 {
        return some(inst.imm)
    }
    return none
}

// Returns the GPR holding `v`, or loads `v` from its spill slot into `scratch` and returns `scratch`.
O2.ReadGpr(mut self, v: wasm_ir.ValId, w: masm_x64.Width, scratch: masm_x64.Gpr): masm_x64.Gpr {
    loc := self.ValLoc(v)
    return match loc.kind {
        .Gpr { loc.gpr }
        .PinnedMem0Base { RegMem0Base }
        .Spill8 {
            self.code.enc.MovRM(w, scratch, MemOff(RegFp, loc.rbp_off))
            scratch
        }
        _ {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, scratch, scratch)
            scratch
        }
    }
}

// Loads `v` into explicit GPR `dst` at width `w` (no-op if `v` is already in `dst` and not zero-extending).
O2.LoadGprInto(mut self, dst: masm_x64.Gpr, v: wasm_ir.ValId, w: masm_x64.Width) {
    loc := self.ValLoc(v)
    match loc.kind {
        .Gpr {
            if loc.gpr != dst {
                self.code.enc.MovRR(w, dst, loc.gpr)
            }
        }
        .PinnedMem0Base {
            if dst != RegMem0Base {
                self.code.enc.MovRR(w, dst, RegMem0Base)
            }
        }
        .Spill8 {
            self.code.enc.MovRM(w, dst, MemOff(RegFp, loc.rbp_off))
        }
        _ {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
    }
}

// Loads 32-bit `v` into `dst` zero-extended to 64 bits (ALWAYS executes 32-bit mov to clear upper 32 bits!).
O2.LoadI32ZeroExt(mut self, dst: masm_x64.Gpr, v: wasm_ir.ValId) {
    loc := self.ValLoc(v)
    match loc.kind {
        .Gpr { self.code.enc.MovRR(masm_x64.Width.W32, dst, loc.gpr) }
        .PinnedMem0Base { self.code.enc.MovRR(masm_x64.Width.W32, dst, RegMem0Base) }
        .Spill8 { self.code.enc.MovRM(masm_x64.Width.W32, dst, MemOff(RegFp, loc.rbp_off)) }
        _ { self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst) }
    }
}

// Returns the target GPR to compute `res` into (`loc.gpr` if register-allocated, else `RegScratch`).
O2.DstGprOr(&self, res: wasm_ir.ValId, fallback: masm_x64.Gpr): masm_x64.Gpr {
    loc := self.ValLoc(res)
    return if loc.kind == O2LocKind.Gpr { loc.gpr } else { fallback }
}

// Commits GPR `src` into `res`'s allocated home (no-op if `res` is `None` or already `src`).
O2.StoreGpr(mut self, res: wasm_ir.ValId, w: masm_x64.Width, src: masm_x64.Gpr) {
    loc := self.ValLoc(res)
    match loc.kind {
        .Gpr {
            if loc.gpr != src {
                self.code.enc.MovRR(w, loc.gpr, src)
            }
        }
        .Spill8 {
            self.code.enc.MovMR(w, MemOff(RegFp, loc.rbp_off), src)
        }
        _ {}
    }
}

// --- Unified VEX(AVX) / SSE2 Vector & FP Helpers ---

O2.VecMov(mut self, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if dst == src {
        return
    }
    if self.UseAvx() {
        self.code.enc.VexMov(masm_x64.VecMove.Movaps, masm_x64.VecLen.L128, dst, src)
    } else {
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, src)
    }
}

O2.VecLoad(mut self, mv: masm_x64.VecMove, dst: masm_x64.Xmm, m: masm_x64.Mem) {
    if self.UseAvx() {
        self.code.enc.VexLoad(mv, masm_x64.VecLen.L128, dst, m)
    } else {
        self.code.enc.SseLoad(mv, dst, m)
    }
}

O2.VecStore(mut self, mv: masm_x64.VecMove, m: masm_x64.Mem, src: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VexStore(mv, masm_x64.VecLen.L128, m, src)
    } else {
        self.code.enc.SseStore(mv, m, src)
    }
}

// Returns the XMM holding `v`, or loads `v` from its spill slot into `scratch` and returns `scratch`.
O2.ReadXmm(mut self, v: wasm_ir.ValId, ty: wasm_ir.IrType, scratch: masm_x64.Xmm): masm_x64.Xmm {
    loc := self.ValLoc(v)
    if loc.kind == O2LocKind.Xmm {
        return loc.xmm
    }
    if loc.kind == O2LocKind.Spill8 || loc.kind == O2LocKind.Spill16 {
        mv := match ty {
            .F32 { masm_x64.VecMove.Movss }
            .F64 { masm_x64.VecMove.Movsd }
            _ { masm_x64.VecMove.Movdqa }
        }
        self.VecLoad(mv, scratch, MemOff(RegFp, loc.rbp_off))
        return scratch
    }
    self.VecBin(masm_x64.VecOp.Pxor, scratch, scratch, scratch)
    return scratch
}

// Loads `v` into explicit XMM `dst`.
O2.LoadXmmInto(mut self, dst: masm_x64.Xmm, v: wasm_ir.ValId, ty: wasm_ir.IrType) {
    loc := self.ValLoc(v)
    if loc.kind == O2LocKind.Xmm {
        self.VecMov(dst, loc.xmm)
        return
    }
    if loc.kind == O2LocKind.Spill8 || loc.kind == O2LocKind.Spill16 {
        mv := match ty {
            .F32 { masm_x64.VecMove.Movss }
            .F64 { masm_x64.VecMove.Movsd }
            _ { masm_x64.VecMove.Movdqa }
        }
        self.VecLoad(mv, dst, MemOff(RegFp, loc.rbp_off))
        return
    }
    self.VecBin(masm_x64.VecOp.Pxor, dst, dst, dst)
}

O2.DstXmmOr(&self, res: wasm_ir.ValId, fallback: masm_x64.Xmm): masm_x64.Xmm {
    loc := self.ValLoc(res)
    return if loc.kind == O2LocKind.Xmm { loc.xmm } else { fallback }
}

O2.StoreXmm(mut self, res: wasm_ir.ValId, ty: wasm_ir.IrType, src: masm_x64.Xmm) {
    loc := self.ValLoc(res)
    if loc.kind == O2LocKind.Xmm {
        self.VecMov(loc.xmm, src)
        return
    }
    if loc.kind == O2LocKind.Spill8 || loc.kind == O2LocKind.Spill16 {
        mv := match ty {
            .F32 { masm_x64.VecMove.Movss }
            .F64 { masm_x64.VecMove.Movsd }
            _ { masm_x64.VecMove.Movdqa }
        }
        self.VecStore(mv, MemOff(RegFp, loc.rbp_off), src)
    }
}

// Returns true iff `op` is commutative (safe to swap operands on 2-op SSE when `dst == b`).
VecOpIsComm(op: masm_x64.VecOp): bool {
    return match op {
        .Addps | .Mulps | .Addpd | .Mulpd | .Addss | .Mulss | .Addsd | .Mulsd |
            .Andps | .Orps | .Xorps | .Andpd | .Orpd | .Xorpd |
            .Pand | .Por | .Pxor |
            .Paddb | .Paddw | .Paddd | .Paddq |
            .Paddsb | .Paddsw | .Paddusb | .Paddusw |
            .Pcmpeqb | .Pcmpeqw | .Pcmpeqd | .Pcmpeqq |
            .Pminub | .Pmaxub | .Pminsw | .Pmaxsw |
            .Pminsb | .Pmaxsb | .Pminuw | .Pmaxuw | .Pminsd | .Pmaxsd | .Pminud | .Pmaxud |
            .Pavgb | .Pavgw | .Pmullw | .Pmulhw | .Pmulhuw | .Pmaddwd | .Pmulld | .Pmuludq | .Pmuldq | .Pmulhrsw { true }
        _ { false }
    }
}

// Emits `dst = a op b`: 3-op non-destructive VEX on V3, alias-safe 2-op SSE on Baseline/V2.
O2.VecBin(mut self, op: masm_x64.VecOp, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VexRRR(op, masm_x64.VecLen.L128, dst, a, b)
        return
    }
    if dst == a {
        self.code.enc.SseRR(op, dst, b)
        return
    }
    if dst == b {
        if VecOpIsComm(op) {
            self.code.enc.SseRR(op, dst, a)
            return
        }
        // Alias-safe non-commutative SSE: save `b` into a scratch distinct from `a` and `dst`,
        // falling back to 16B-aligned `[rbp + OffO2ScratchD]` when `{a, dst} == {XmmScratch, XmmScratch2}`.
        if a != XmmScratch && dst != XmmScratch {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseRR(op, dst, XmmScratch)
        } else if a != XmmScratch2 && dst != XmmScratch2 {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseRR(op, dst, XmmScratch2)
        } else {
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffO2ScratchD), b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseRM(op, dst, MemOff(RegFp, OffO2ScratchD))
        }
        return
    }
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
    self.code.enc.SseRR(op, dst, b)
}

// Emits `dst = a op [m]`: 3-op VEX on V3, 2-op SSE on Baseline/V2.
O2.VecBinM(mut self, op: masm_x64.VecOp, dst: masm_x64.Xmm, a: masm_x64.Xmm, m: masm_x64.Mem) {
    if self.UseAvx() {
        self.code.enc.VexRRM(op, masm_x64.VecLen.L128, dst, a, m)
        return
    }
    if dst != a {
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
    }
    self.code.enc.SseRM(op, dst, m)
}

O2.VecUn(mut self, op: masm_x64.VecUn, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VexUnRR(op, masm_x64.VecLen.L128, dst, src)
    } else {
        self.code.enc.SseUnRR(op, dst, src)
    }
}

O2.VecUnM(mut self, op: masm_x64.VecUn, dst: masm_x64.Xmm, m: masm_x64.Mem) {
    if self.UseAvx() {
        self.code.enc.VexUnRM(op, masm_x64.VecLen.L128, dst, m)
    } else {
        self.code.enc.SseUnRM(op, dst, m)
    }
}

O2.VecShuf(mut self, op: masm_x64.VecShuf, dst: masm_x64.Xmm, src: masm_x64.Xmm, imm: u8) {
    if self.UseAvx() {
        self.code.enc.VexShufRR(op, masm_x64.VecLen.L128, dst, src, imm)
    } else {
        self.code.enc.SseShufRR(op, dst, src, imm)
    }
}

O2.VecShiftI(mut self, op: masm_x64.VecShiftImm, dst: masm_x64.Xmm, src: masm_x64.Xmm, count: u8) {
    if self.UseAvx() {
        self.code.enc.VexShiftI(op, masm_x64.VecLen.L128, dst, src, count)
    } else {
        if dst != src {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, src)
        }
        self.code.enc.SseShiftI(op, dst, count)
    }
}

O2.VecCmp(mut self, op: masm_x64.VecCmp, pred: masm_x64.CmpPred, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VexCmpRRR(op, pred, masm_x64.VecLen.L128, dst, a, b)
        return
    }
    if dst == a {
        self.code.enc.SseCmpRR(op, pred, dst, b)
        return
    }
    if dst == b {
        sym := pred == masm_x64.CmpPred.Eq || pred == masm_x64.CmpPred.Neq || pred == masm_x64.CmpPred.Unord || pred == masm_x64.CmpPred.Ord
        if sym {
            self.code.enc.SseCmpRR(op, pred, dst, a)
            return
        }
        if a != XmmScratch && dst != XmmScratch {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseCmpRR(op, pred, dst, XmmScratch)
        } else if a != XmmScratch2 && dst != XmmScratch2 {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseCmpRR(op, pred, dst, XmmScratch2)
        } else {
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffO2ScratchD), b)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
            self.code.enc.SseCmpRM(op, pred, dst, MemOff(RegFp, OffO2ScratchD))
        }
        return
    }
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
    self.code.enc.SseCmpRR(op, pred, dst, b)
}

O2.VecCmpM(mut self, op: masm_x64.VecCmp, pred: masm_x64.CmpPred, dst: masm_x64.Xmm, a: masm_x64.Xmm, m: masm_x64.Mem) {
    if self.UseAvx() {
        self.code.enc.VexCmpRRM(op, pred, masm_x64.VecLen.L128, dst, a, m)
        return
    }
    if dst != a {
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, a)
    }
    self.code.enc.SseCmpRM(op, pred, dst, m)
}

O2.VecMovmsk(mut self, op: masm_x64.VecMask, dst: masm_x64.Gpr, src: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VmovmskRX(op, masm_x64.VecLen.L128, dst, src)
    } else {
        self.code.enc.MovmskRX(op, dst, src)
    }
}

O2.VecMovdXR(mut self, w: masm_x64.Width, dst: masm_x64.Xmm, src: masm_x64.Gpr) {
    if self.UseAvx() {
        self.code.enc.VmovdXR(w, dst, src)
    } else {
        self.code.enc.MovdXR(w, dst, src)
    }
}

O2.VecMovdRX(mut self, w: masm_x64.Width, dst: masm_x64.Gpr, src: masm_x64.Xmm) {
    if self.UseAvx() {
        self.code.enc.VmovdRX(w, dst, src)
    } else {
        self.code.enc.MovdRX(w, dst, src)
    }
}

// --- Master SSA Instruction Dispatcher ---

O2.EmitInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if (inst.flags & wasm_ir.InstFlagDead) != 0 {
        return
    }
    match inst.op {
        // Memory control, bounds, globals, scalar loads/stores, indexed loads/stores, bulk memory, tables, ref.func
        .LoadMemBase { try self.EmitLoadMemBase(id) }
        .LoadMemSize { try self.EmitLoadMemSize(id) }
        .BoundsCheck { try self.EmitBoundsCheck(id) }
        .GlobalGet { try self.EmitGlobalGet(id) }
        .GlobalSet { try self.EmitGlobalSet(id) }
        .MemorySize { try self.EmitMemorySize(id) }
        .MemoryGrow { try self.EmitMemoryGrow(id) }
        .MemoryCopy { try self.EmitMemoryCopy(id) }
        .MemoryFill { try self.EmitMemoryFill(id) }
        .MemoryInit { try self.EmitMemoryInit(id) }
        .DataDrop { try self.EmitDataDrop(id) }
        .I32Load | .I64Load | .F32Load | .F64Load |
            .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U |
            .I64Load8S | .I64Load8U | .I64Load16S | .I64Load16U |
            .I64Load32S | .I64Load32U {
            try self.EmitScalarLoad(id)
        }
        .I32Store | .I64Store | .F32Store | .F64Store |
            .I32Store8 | .I32Store16 | .I64Store8 | .I64Store16 | .I64Store32 {
            try self.EmitScalarStore(id)
        }
        .LoadIndexed { try self.EmitLoadIndexed(id) }
        .StoreIndexed { try self.EmitStoreIndexed(id) }
        .TableGet { try self.EmitTableGet(id) }
        .TableSet { try self.EmitTableSet(id) }
        .TableSize { try self.EmitTableSize(id) }
        .TableGrow { try self.EmitTableGrow(id) }
        .TableFill { try self.EmitTableFill(id) }
        .TableCopy { try self.EmitTableCopy(id) }
        .TableInit { try self.EmitTableInit(id) }
        .ElemDrop { try self.EmitElemDrop(id) }
        .RefFunc { try self.EmitRefFunc(id) }

        // Direct & indirect calls
        .Call { try self.EmitCallInst(id) }
        .CallIndirect { try self.EmitCallIndirectInst(id) }

        // SIMD128 grouped ops (`ConstV128` + 14 `Simd*` ops)
        .ConstV128 | .SimdLoad | .SimdStore | .SimdLoadSplat | .SimdLoadLane | .SimdStoreLane |
            .SimdSplat | .SimdExtractLane | .SimdReplaceLane | .SimdShuffle |
            .SimdUnary | .SimdBinary | .SimdTernary | .SimdShift | .SimdTest {
            try self.EmitSimdInst(id)
        }

        // All scalar constants, parametric, integer ALU/bitops/strength-red, and FP ops
        _ {
            try self.EmitScalarInst(id)
        }
    }
}
