// Tier 2 `Helios-Wasm O2` control-flow lowering, fallthrough-aware compare-and-branch fusion,
// critical-edge parallel-move trampolines, `br_table` jump tables, `Return`, direct/indirect
// calls & tail calls, and Win64/SysV C-ABI helper call bridges.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import wasm_ir

// Maps a `wasm_ir.Trap*` code to the frozen runtime `abi.mk` `Trap*` (`oct_platform.fault.TrapKind`) code.
MapIrTrapKind(ir_trap: u8): u8 {
    return match ir_trap {
        wasm_ir.TrapUnreachable { TrapUnreachable }
        wasm_ir.TrapIntDivByZero { TrapIntDivByZero }
        wasm_ir.TrapIntOverflow { TrapIntOverflow }
        wasm_ir.TrapInvalidConvToInt { TrapInvalidConversion }
        wasm_ir.TrapMemOutOfBounds { TrapOutOfBounds }
        wasm_ir.TrapTableOutOfBounds { TrapTableOutOfBounds }
        wasm_ir.TrapIndirectCallNull { TrapIndirectCallNull }
        wasm_ir.TrapIndirectCallSigMismatch { TrapIndirectCallTypeMismatch }
        wasm_ir.TrapStackOverflow { TrapStackOverflow }
        _ { TrapUnreachable }
    }
}

// Maps `wasm_ir.Cmp*` condition code to `masm_x64.Cond`.
IrCmpToCond(cc: u8): masm_x64.Cond {
    return match cc {
        wasm_ir.CmpEq { masm_x64.Cond.E }
        wasm_ir.CmpNe { masm_x64.Cond.Ne }
        wasm_ir.CmpLtS { masm_x64.Cond.L }
        wasm_ir.CmpLtU { masm_x64.Cond.B }
        wasm_ir.CmpGtS { masm_x64.Cond.G }
        wasm_ir.CmpGtU { masm_x64.Cond.A }
        wasm_ir.CmpLeS { masm_x64.Cond.Le }
        wasm_ir.CmpLeU { masm_x64.Cond.Be }
        wasm_ir.CmpGeS { masm_x64.Cond.Ge }
        _ { masm_x64.Cond.Ae }
    }
}

// Returns true iff edge `(args_off, args_len) -> target` requires at least one non-trivial move.
O2.EdgeHasNonTrivialMoves(&self, target: wasm_ir.BlockId, args_off: u32, args_len: u16): bool {
    if args_len == 0 {
        return false
    }
    args := self.f.ArgSlice(args_off, args_len)
    tparams := self.f.BlockParams(target)
    n := if args.Len() < tparams.Len() { args.Len() } else { tparams.Len() }
    for k in 0..n {
        dst := ValLocToMoveLoc(self.ValLoc(tparams[k])) else { continue }
        src := ValLocToMoveLoc(self.ValLoc(args[k])) else { continue }
        if !MoveLocsAlias(src, dst) {
            return true
        }
    }
    return false
}

// Emits all parallel moves required along edge `(args_off, args_len) -> target`.
O2.EmitEdgeMoves(mut self, target: wasm_ir.BlockId, args_off: u32, args_len: u16): WasmCompileError!void {
    if args_len == 0 {
        return
    }
    args := self.f.ArgSlice(args_off, args_len)
    tparams := self.f.BlockParams(target)
    n := if args.Len() < tparams.Len() { args.Len() } else { tparams.Len() }
    var moves := List[ParallelMove].New(self.a)
    for k in 0..n {
        dst := ValLocToMoveLoc(self.ValLoc(tparams[k])) else { continue }
        src := ValLocToMoveLoc(self.ValLoc(args[k])) else { continue }
        if !MoveLocsAlias(src, dst) {
            moves.Push(ParallelMove(src: src, dst: dst, ty: self.f.ValType(tparams[k]))) else { fail OomErr() }
        }
    }
    try EmitParallelMoves(self.a, mut self.code.enc, self.opts.features, moves.Items())
}

// Returns `block_labels[target]` directly if edge needs 0 moves, else allocates a deferred trampoline label.
O2.EdgeTargetOrStub(
    mut self,
    target: wasm_ir.BlockId,
    args_off: u32,
    args_len: u16,
): WasmCompileError!masm_x64.Label {
    if !self.EdgeHasNonTrivialMoves(target, args_off, args_len) {
        return self.block_labels[Cast[int](target)]
    }
    lbl := self.code.enc.NewLabel()
    self.edge_stubs.Push(DeferredEdgeStub(
        stub_label: lbl,
        target_blk: target,
        args_off: args_off,
        args_len: args_len,
    )) else { fail OomErr() }
    return lbl
}

// Emits all deferred critical-edge parallel-move trampolines cleanly after the RPO body.
O2.EmitDeferredEdgeStubs(mut self): WasmCompileError!void {
    for i in 0..self.edge_stubs.Len() {
        stub := self.edge_stubs[i]
        self.code.enc.Bind(stub.stub_label)
        try self.EmitEdgeMoves(stub.target_blk, stub.args_off, stub.args_len)
        self.code.enc.Jmp(self.block_labels[Cast[int](stub.target_blk)])
    }
}

// Emits a fallthrough- and loop-backedge-aware conditional branch (`taken_cond` -> `then_blk`, else `else_blk`) after flags are set!
// Inlines hot loop-backedge parallel moves so hot loops execute 1 taken branch per iteration (not 2 via an out-of-line stub).
O2.EmitCondBranch(
    mut self,
    cur_blk: wasm_ir.BlockId,
    taken_cond: masm_x64.Cond,
    inv_cond: masm_x64.Cond,
    then_blk: wasm_ir.BlockId,
    then_args_off: u32,
    then_args_len: u16,
    else_blk: wasm_ir.BlockId,
    else_args_off: u32,
    else_args_len: u16,
    next_blk: wasm_ir.BlockId,
): WasmCompileError!void {
    cur_pt := self.ra.block_start_pt[Cast[int](cur_blk)]
    then_is_back := self.ra.block_start_pt[Cast[int](then_blk)] <= cur_pt
    else_is_back := self.ra.block_start_pt[Cast[int](else_blk)] <= cur_pt
    if then_is_back && !else_is_back && self.EdgeHasNonTrivialMoves(then_blk, then_args_off, then_args_len) {
        else_lbl := try self.EdgeTargetOrStub(else_blk, else_args_off, else_args_len)
        self.code.enc.Jcc(inv_cond, else_lbl)
        try self.EmitEdgeMoves(then_blk, then_args_off, then_args_len)
        self.code.enc.Jmp(self.block_labels[Cast[int](then_blk)])
        return
    }
    if else_is_back && !then_is_back && self.EdgeHasNonTrivialMoves(else_blk, else_args_off, else_args_len) {
        then_lbl := try self.EdgeTargetOrStub(then_blk, then_args_off, then_args_len)
        self.code.enc.Jcc(taken_cond, then_lbl)
        try self.EmitEdgeMoves(else_blk, else_args_off, else_args_len)
        self.code.enc.Jmp(self.block_labels[Cast[int](else_blk)])
        return
    }
    if then_blk == next_blk && else_blk != next_blk {
        // Fall through to `then_blk`! Branch on `inv_cond` to `else_blk` (or its edge stub).
        else_lbl := try self.EdgeTargetOrStub(else_blk, else_args_off, else_args_len)
        self.code.enc.Jcc(inv_cond, else_lbl)
        try self.EmitEdgeMoves(then_blk, then_args_off, then_args_len)
        return
    }
    // Branch on `taken_cond` to `then_blk` (or its edge stub), then emit `else_blk` inline (fallthrough if `else_blk == next_blk`).
    then_lbl := try self.EdgeTargetOrStub(then_blk, then_args_off, then_args_len)
    self.code.enc.Jcc(taken_cond, then_lbl)
    try self.EmitEdgeMoves(else_blk, else_args_off, else_args_len)
    if else_blk != next_blk {
        self.code.enc.Jmp(self.block_labels[Cast[int](else_blk)])
    }
}

// Emits the terminator of basic block `b` (with `next_blk` being the immediately following RPO block, or `NoBlock`).
O2.EmitTerm(mut self, b: wasm_ir.BlockId, next_blk: wasm_ir.BlockId, fn_abi: &FuncAbi): WasmCompileError!void {
    term := self.f.blocks[Cast[int](b)].term
    match term {
        .None {
            self.code.enc.Jmp(self.UseTrap(TrapUnreachable))
        }
        .Trap(trap_kind) {
            self.code.enc.Jmp(self.UseTrap(MapIrTrapKind(trap_kind)))
        }
        .Jump(target, args_off, args_len) {
            try self.EmitEdgeMoves(target, args_off, args_len)
            if target != next_blk {
                self.code.enc.Jmp(self.block_labels[Cast[int](target)])
            }
        }
        .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            c_reg := self.ReadGpr(cond, masm_x64.Width.W32, RegScratch)
            self.code.enc.TestRR(masm_x64.Width.W32, c_reg, c_reg)
            try self.EmitCondBranch(
                b,
                masm_x64.Cond.Ne,
                masm_x64.Cond.E,
                then_blk,
                then_args_off,
                then_args_len,
                else_blk,
                else_args_off,
                else_args_len,
                next_blk,
            )
        }
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            self.EmitIntCmpFlags(masm_x64.Width.W32, lhs, rhs)
            try self.EmitCondBranch(
                b,
                IrCmpToCond(cc),
                IrCmpToCond(wasm_ir.InvertCmpCC(cc)),
                then_blk,
                then_args_off,
                then_args_len,
                else_blk,
                else_args_off,
                else_args_len,
                next_blk,
            )
        }
        .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            self.EmitIntCmpFlags(masm_x64.Width.W64, lhs, rhs)
            try self.EmitCondBranch(
                b,
                IrCmpToCond(cc),
                IrCmpToCond(wasm_ir.InvertCmpCC(cc)),
                then_blk,
                then_args_off,
                then_args_len,
                else_blk,
                else_args_off,
                else_args_len,
                next_blk,
            )
        }
        .BrTable(index, jt_id) {
            try self.EmitBrTableTerm(index, jt_id, next_blk)
        }
        .Return(vals_off, vals_len) {
            try self.EmitReturnTerm(vals_off, vals_len, fn_abi)
        }
        .ReturnCall(func_idx, args_off, args_len) {
            try self.EmitDirectCallCommon(func_idx, self.f.ArgSlice(args_off, args_len), wasm_ir.NoInst, true)
        }
        .ReturnCallIndirect(type_idx, table_idx, callee, args_off, args_len) {
            try self.EmitIndirectCallCommon(type_idx, table_idx, callee, self.f.ArgSlice(args_off, args_len), wasm_ir.NoInst, true)
        }
    }
}

// Emits `cmp lhs, rhs` at width `w`, using `TestRR` for 0, `AluRI` when `rhs` is an encodable constant, or `AluRM` when spilled!
O2.EmitIntCmpFlags(mut self, w: masm_x64.Width, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId) {
    lhs_r := self.ReadGpr(lhs, w, RegScratch)
    if w == masm_x64.Width.W32 {
        if c := self.TryConstI32(rhs) {
            if c == 0 {
                self.code.enc.TestRR(masm_x64.Width.W32, lhs_r, lhs_r)
            } else {
                self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, lhs_r, Trunc[i32](c))
            }
            return
        }
    } else {
        if c := self.TryConstI64(rhs) {
            sc := Trunc[i64](c)
            if sc == 0 {
                self.code.enc.TestRR(masm_x64.Width.W64, lhs_r, lhs_r)
                return
            }
            if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, lhs_r, Trunc[i32](sc))
                return
            }
        }
    }
    rloc := self.ValLoc(rhs)
    match rloc.kind {
        .Gpr { self.code.enc.AluRR(masm_x64.AluOp.Cmp, w, lhs_r, rloc.gpr) }
        .PinnedMem0Base { self.code.enc.AluRR(masm_x64.AluOp.Cmp, w, lhs_r, RegMem0Base) }
        .Spill8 { self.code.enc.AluRM(masm_x64.AluOp.Cmp, w, lhs_r, MemOff(RegFp, rloc.rbp_off)) }
        _ {
            // Unreachable/unused rhs fallback: compare against 0.
            self.code.enc.AluRI(masm_x64.AluOp.Cmp, w, lhs_r, 0)
        }
    }
}

O2.EmitBrTableTerm(mut self, index: wasm_ir.ValId, jt_id: wasm_ir.JumpTableId, next_blk: wasm_ir.BlockId): WasmCompileError!void {
    if Cast[int](jt_id) >= self.f.jump_tables.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "BrTable jump_table id out of range")
    }
    jt := self.f.jump_tables[Cast[int](jt_id)]
    de := jt.default_entry
    if jt.entries_len == 0 {
        try self.EmitEdgeMoves(de.target, de.args_off, de.args_len)
        if de.target != next_blk {
            self.code.enc.Jmp(self.block_labels[Cast[int](de.target)])
        }
        return
    }

    // Zero-extend `index` into `RegScratch` (`r11`); `R10` is guaranteed free at `BrTable` by regalloc!
    self.LoadI32ZeroExt(RegScratch, index)
    entries := self.f.JumpTableEntries(jt_id)
    var case_labels := List[masm_x64.Label].New(self.a)
    for k in 0..entries.Len() {
        e := entries[k]
        lbl := try self.EdgeTargetOrStub(e.target, e.args_off, e.args_len)
        case_labels.Push(lbl) else { fail OomErr() }
    }
    def_lbl := try self.EdgeTargetOrStub(de.target, de.args_off, de.args_len)
    _ = self.code.enc.Switch(RegScratch, masm_x64.Gpr.R10, RegScratch, case_labels.Items(), def_lbl)
}

// Emits `Term.Return`: populates `[r12 + OffVmRetBuf]` overflow slots (honoring W1F `B3` 32-bit zero-ext & `OffValHi = 0`!),
// parallel-moves register returns into `WasmRetGprs`/`WasmRetXmms`, and tears down the frame.
O2.EmitReturnTerm(mut self, vals_off: u32, vals_len: u16, fn_abi: &FuncAbi): WasmCompileError!void {
    rvals := self.f.ArgSlice(vals_off, vals_len)
    // 1. Store any overflow return values to `[r12 + OffVmRetBuf]` BEFORE modifying return registers!
    if fn_abi.result_overflow_slots > 0 {
        // Save `r11` = `ret_buf` base. Need a scratch GPR for scalar loads if spilled -> wait: if we store overflow
        // values FIRST, we can't clobber live registers that are ALSO returned in `WasmRetGprs`!
        // Solution: store `ret_buf` pointer into `[rbp + OffO2ScratchE]` if a scalar overflow value is spilled, OR
        // load `r11 = [r12 + OffVmRetBuf]` and only use `XmmScratch` (for FP/V128) or reload `ret_buf` from `[r12 + OffVmRetBuf]`!
        // Even better: for GPR values already in a reg `g`, `mov [r11 + off], g` needs NO extra GPR!
        // Only when an overflow scalar is in `Spill8` do we save `Rax`? No, just load via `XmmScratch` (`movd`/`movq` to XmmScratch -> `movd`/`movq` to `[r11 + off]`) — ZERO GPR clobber!!
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
        for i in 0..fn_abi.results.Len() {
            rl := fn_abi.results[i]
            if rl.kind != AbiLocKind.Overflow || i >= rvals.Len() {
                continue
            }
            dst_off := Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes
            self.EmitStoreValToArgSlot(rvals[i], rl.val_type, RegScratch, dst_off)
        }
    }

    // 2. Parallel-move all register return values into `WasmRetGprs`/`WasmRetXmms`.
    var pmoves := List[ParallelMove].New(self.a)
    for i in 0..fn_abi.results.Len() {
        rl := fn_abi.results[i]
        if rl.kind == AbiLocKind.Overflow || i >= rvals.Len() {
            continue
        }
        rv := rvals[i]
        src := ValLocToMoveLoc(self.ValLoc(rv)) else { continue }
        dst := if rl.kind == AbiLocKind.Gpr { MoveLoc.OfGpr(rl.gpr) } else { MoveLoc.OfXmm(rl.xmm) }
        pmoves.Push(ParallelMove(src: src, dst: dst, ty: self.f.ValType(rv))) else { fail OomErr() }
    }
    try EmitParallelMoves(self.a, mut self.code.enc, self.opts.features, pmoves.Items())
    self.EmitFrameReturn()
}

// Stores SSA value `v` (of Wasm `vt`) into a 16-byte `WasmArgSlot` at `[base_reg + slot_off]`
// strictly honoring W1F `B3` (32-bit zero-ext for `I32`/`F32`, `OffValHi = 0` for all non-`V128` types)
// WITHOUT clobbering any allocatable GPR (uses ONLY `XmmScratch` / `RegScratch` if `base_reg != RegScratch`)!
O2.EmitStoreValToArgSlot(mut self, v: wasm_ir.ValId, vt: wasm.ValType, base_reg: masm_x64.Gpr, slot_off: i32) {
    dst := MemOff(base_reg, slot_off)
    dst_hi := MemOff(base_reg, slot_off + OffValHi)
    loc := self.ValLoc(v)
    if vt == wasm.ValType.V128 {
        xr := self.ReadXmm(v, wasm_ir.IrType.V128, XmmScratch)
        self.VecStore(masm_x64.VecMove.Movdqu, dst, xr)
        return
    }
    if vt == wasm.ValType.F32 {
        // Zero upper 32 bits of `lo` and all 64 bits of `hi`: `movss` into low 32b after zeroing qword, OR `movq` of zero-ext `movd`!
        xr := self.ReadXmm(v, wasm_ir.IrType.F32, XmmScratch)
        // Store 64-bit 0 first to zero high 32 bits of `lo` and all 64 bits of `hi`, then write low 32 bits!
        self.code.enc.MovMI(masm_x64.Width.W64, dst, 0)
        self.VecStore(masm_x64.VecMove.Movss, dst, xr)
        self.code.enc.MovMI(masm_x64.Width.W64, dst_hi, 0)
        return
    }
    if vt == wasm.ValType.F64 {
        xr := self.ReadXmm(v, wasm_ir.IrType.F64, XmmScratch)
        self.VecStore(masm_x64.VecMove.Movsd, dst, xr)
        self.code.enc.MovMI(masm_x64.Width.W64, dst_hi, 0)
        return
    }
    // GPR-class (`I32`, `I64`, `FuncRef`, `ExternRef`):
    if vt == wasm.ValType.I32 {
        // Zero-extend 32-bit value to 64 bits (`lo`), and write `hi = 0`!
        match loc.kind {
            .Gpr {
                // Zero-extending `mov [dst], 0` + 32-bit store guarantees bits 32..63 are 0 without clobbering `loc.gpr` or `base_reg`!
                self.code.enc.MovMI(masm_x64.Width.W64, dst, 0)
                self.code.enc.MovMR(masm_x64.Width.W32, dst, loc.gpr)
            }
            .PinnedMem0Base {
                self.code.enc.MovMI(masm_x64.Width.W64, dst, 0)
                self.code.enc.MovMR(masm_x64.Width.W32, dst, RegMem0Base)
            }
            .Spill8 {
                // Transfer 32 bits zero-extended to 64 bits via `XmmScratch` (`movd xmm15, dword [rbp+off]; movq [dst], xmm15`)!
                if self.UseAvx() {
                    self.code.enc.VmovdXM(XmmScratch, MemOff(RegFp, loc.rbp_off))
                    self.code.enc.VmovqMX(dst, XmmScratch)
                } else {
                    self.code.enc.MovdXM(XmmScratch, MemOff(RegFp, loc.rbp_off))
                    self.code.enc.MovqMX(dst, XmmScratch)
                }
            }
            _ {
                self.code.enc.MovMI(masm_x64.Width.W64, dst, 0)
            }
        }
        self.code.enc.MovMI(masm_x64.Width.W64, dst_hi, 0)
        return
    }
    // 64-bit `I64`/`Ref`:
    match loc.kind {
        .Gpr { self.code.enc.MovMR(masm_x64.Width.W64, dst, loc.gpr) }
        .PinnedMem0Base { self.code.enc.MovMR(masm_x64.Width.W64, dst, RegMem0Base) }
        .Spill8 {
            if self.UseAvx() {
                self.code.enc.VmovqXM(XmmScratch, MemOff(RegFp, loc.rbp_off))
                self.code.enc.VmovqMX(dst, XmmScratch)
            } else {
                self.code.enc.MovqXM(XmmScratch, MemOff(RegFp, loc.rbp_off))
                self.code.enc.MovqMX(dst, XmmScratch)
            }
        }
        _ { self.code.enc.MovMI(masm_x64.Width.W64, dst, 0) }
    }
    self.code.enc.MovMI(masm_x64.Width.W64, dst_hi, 0)
}

// --- Direct & Indirect Calls and Tail Calls ---

O2.EmitCallInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    try self.EmitDirectCallCommon(Trunc[u32](inst.imm), self.f.InstArgs(id), id, false)
}

O2.EmitCallIndirectInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    if args.Len() < 1 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "CallIndirect missing callee index")
    }
    try self.EmitIndirectCallCommon(Trunc[u32](inst.imm), inst.imm2, args[0], args[1..args.Len()], id, false)
}

O2.EmitDirectCallCommon(
    mut self,
    callee_idx: u32,
    arg_vals: []wasm_ir.ValId,
    call_inst: wasm_ir.InstId,
    is_tail: bool,
): WasmCompileError!void {
    callee_ft := self.m.FuncTypeOf(callee_idx) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call func idx out of bounds")
    }
    callee_abi := ComputeFuncAbi(self.a, callee_ft.params.Items(), callee_ft.results.Items()) else { fail OomErr() }
    can_true_tail := is_tail && callee_abi.param_overflow_slots <= self.caller_overflow_slots

    // 1. Store overflow arguments to `[rsp + k*16]` (normal) or `[rbp + 16 + k*16]` (true tail call).
    self.EmitStoreO2CallOverflowArgs(&callee_abi, arg_vals, can_true_tail)

    // 2. Parallel-move register arguments into `WasmParamGprs`/`WasmParamXmms`.
    try self.EmitLoadO2CallRegArgs(&callee_abi, arg_vals, wasm_ir.NoVal)

    is_self := callee_idx == self.func_idx
    is_same_inst := callee_idx >= self.m.num_imported_funcs
    same_ctx_on_return := (is_self && !self.has_other_tail_call) ||
        (is_same_inst && self.m.num_imported_funcs == 0 && self.m.TotalTables() == 0)
    skip_mem0_reload := self.m.TotalMemories() == 0 || (is_self && !self.may_grow_mem_or_call_other)

    // Fast path 1: Direct self-recursion (`call rel32` / `jmp rel32`, 0 indirect memory loads!).
    if is_self {
        if can_true_tail {
            self.EmitRestoreCalleeSaved()
            self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
            self.code.enc.PopR(RegFp)
            self.code.enc.Jmp(self.self_entry_label)
            return
        }
        if !same_ctx_on_return {
            self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameSavedCtx), RegVmCtx)
        }
        self.code.CallL(self.self_entry_label)
        try self.EmitPostCallCheckAndResults(&callee_abi, call_inst, is_tail, same_ctx_on_return, skip_mem0_reload)
        return
    }

    // 3. Load callee PC into `r11`; for same-module defined callees skip `OffVmFuncCtxPtr` & pre-call `rbx` reload!
    idx_off := Trunc[i32](callee_idx) * 8
    if !can_true_tail && !same_ctx_on_return {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameSavedCtx), RegVmCtx)
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmFuncTablePtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, idx_off))
    if !is_same_inst {
        self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegVmCtx, OffVmFuncCtxPtr))
        self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegVmCtx, idx_off))
        self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    }

    if can_true_tail {
        self.EmitRestoreCalleeSaved()
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.JmpR(RegScratch)
        return
    }

    self.code.CallR(RegScratch)
    try self.EmitPostCallCheckAndResults(&callee_abi, call_inst, is_tail, same_ctx_on_return, skip_mem0_reload)
}

O2.EmitIndirectCallCommon(
    mut self,
    type_idx: u32,
    table_idx: u32,
    callee: wasm_ir.ValId,
    arg_vals: []wasm_ir.ValId,
    call_inst: wasm_ir.InstId,
    is_tail: bool,
): WasmCompileError!void {
    if table_idx != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-table call_indirect (table_idx > 0) not yet supported in Helios-Wasm O2")
    }
    if Cast[int](type_idx) >= self.m.types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call_indirect type index out of bounds")
    }
    callee_ft := &self.m.types[Cast[int](type_idx)]
    callee_abi := ComputeFuncAbi(self.a, callee_ft.params.Items(), callee_ft.results.Items()) else { fail OomErr() }
    can_true_tail := is_tail && callee_abi.param_overflow_slots <= self.caller_overflow_slots

    // 1. Store overflow arguments to `[rsp + k*16]` or `[rbp + 16 + k*16]` (clobbers zero allocatable GPRs!).
    self.EmitStoreO2CallOverflowArgs(&callee_abi, arg_vals, can_true_tail)

    // 2. Simultaneously parallel-move all register call args into `WasmParamGprs`/`WasmParamXmms` AND `callee -> Rax`!
    // (`Rax` is NOT in `WasmParamGprs`, so it never collides with any param destination!)
    try self.EmitLoadO2CallRegArgs(&callee_abi, arg_vals, callee)

    // 3. Inline Table 0 bounds, null, and signature checks using ONLY `Rax`, `R10`, and `RegScratch` (`r11`)
    // (NONE of which are in `WasmParamGprs`!).
    self.code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTable0Len))
    self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapTableOutOfBounds))

    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rax, 5)
    self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTable0Base))

    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rax, OffSlotTargetPc))
    self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
    self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIndirectCallNull))

    expected_sig := CanonicalSigId(callee_ft)
    self.code.enc.MovImm64(masm_x64.Gpr.R10, Trunc[i64](expected_sig))
    self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(masm_x64.Gpr.Rax, OffSlotSigId))
    self.code.enc.Jcc(masm_x64.Cond.Ne, self.UseTrap(TrapIndirectCallTypeMismatch))

    // 4. Save caller `r12` (if non-tail), load callee ctx from `[rax + OffSlotTargetCtx]`, reload `rbx`, invoke `r11`!
    if !can_true_tail {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameSavedCtx), RegVmCtx)
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(masm_x64.Gpr.Rax, OffSlotTargetCtx))
    self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))

    if can_true_tail {
        self.EmitRestoreCalleeSaved()
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.JmpR(RegScratch)
        return
    }

    self.code.CallR(RegScratch)
    try self.EmitPostCallCheckAndResults(&callee_abi, call_inst, is_tail, false, self.m.TotalMemories() == 0)
}

O2.EmitStoreO2CallOverflowArgs(mut self, callee_abi: &FuncAbi, arg_vals: []wasm_ir.ValId, is_tail: bool) {
    base_reg := if is_tail { RegFp } else { masm_x64.Gpr.Rsp }
    base_off := if is_tail { OffCallerOverflowBase } else { OffZero }
    for i in 0..callee_abi.params.Len() {
        p := callee_abi.params[i]
        if p.kind != AbiLocKind.Overflow || i >= arg_vals.Len() {
            continue
        }
        dst_off := base_off + Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
        self.EmitStoreValToArgSlot(arg_vals[i], p.val_type, base_reg, dst_off)
    }
}

O2.EmitLoadO2CallRegArgs(
    mut self,
    callee_abi: &FuncAbi,
    arg_vals: []wasm_ir.ValId,
    callee_val: wasm_ir.ValId,
): WasmCompileError!void {
    var pmoves := List[ParallelMove].New(self.a)
    for i in 0..callee_abi.params.Len() {
        p := callee_abi.params[i]
        if p.kind == AbiLocKind.Overflow || i >= arg_vals.Len() {
            continue
        }
        av := arg_vals[i]
        src := ValLocToMoveLoc(self.ValLoc(av)) else { continue }
        dst := if p.kind == AbiLocKind.Gpr { MoveLoc.OfGpr(p.gpr) } else { MoveLoc.OfXmm(p.xmm) }
        pmoves.Push(ParallelMove(src: src, dst: dst, ty: self.f.ValType(av))) else { fail OomErr() }
    }
    if callee_val != wasm_ir.NoVal {
        if src := ValLocToMoveLoc(self.ValLoc(callee_val)) {
            pmoves.Push(ParallelMove(src: src, dst: MoveLoc.OfGpr(masm_x64.Gpr.Rax), ty: wasm_ir.IrType.I32)) else { fail OomErr() }
        }
    }
    try EmitParallelMoves(self.a, mut self.code.enc, self.opts.features, pmoves.Items())
}

O2.EmitPostCallCheckAndResults(
    mut self,
    callee_abi: &FuncAbi,
    call_inst: wasm_ir.InstId,
    is_tail_fallback: bool,
    same_ctx: bool,
    skip_mem0_reload: bool,
): WasmCompileError!void {
    if same_ctx {
        // Same instance ctx (`r12` unchanged): on trap `[r12 + OffVmTrapCode]` ALREADY holds the non-zero trap code;
        // 1 macro-fused `cmp + jne` jumps straight to `self.ret_label` (restores `r13`, tears down frame, returns)!
        self.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
        self.code.enc.Jcc(masm_x64.Cond.Ne, self.ret_label)
    } else {
        // Check callee's `[r12 + OffVmTrapCode] != 0` BEFORE restoring caller `r12`!
        self.uses_trap_exit = true
        ok_lbl := self.code.enc.NewLabel()
        self.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
        self.code.enc.Jcc(masm_x64.Cond.E, ok_lbl)
        self.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTrapCode))
        self.code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
        self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
        self.code.enc.Jmp(self.trap_exit_label)
        self.code.enc.Bind(ok_lbl)
    }

    if is_tail_fallback {
        if !same_ctx {
            if callee_abi.result_overflow_slots > 0 {
                self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
                self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
                self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegVmCtx, OffVmRetBuf))
                for k in 0..Cast[int](callee_abi.result_overflow_slots) {
                    off := Trunc[i32](k) * WasmArgSlotBytes
                    self.VecLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(RegScratch, off))
                    self.VecStore(masm_x64.VecMove.Movdqu, MemOff(masm_x64.Gpr.R10, off), XmmScratch)
                }
            } else {
                self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
            }
        }
        if !skip_mem0_reload {
            self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
        }
        self.EmitFrameReturn()
        return
    }

    // 1. Read any overflow results from returning callee's `[r12 + OffVmRetBuf]` BEFORE restoring caller `r12`!
    // Wait: register results are currently live in `WasmRetGprs`/`WasmRetXmms`, so first parallel-move ALL register
    // results to their allocated homes (only spill slots or non-clobbered regs), OR read overflow results into
    // `[r11 + off]` -> spill slots using ONLY `XmmScratch` / `R10` (neither of which is in `WasmRetGprs`!).
    // WAIT: what if a register result WAS allocated to `R10`? If we move overflow results FIRST using ONLY `R10` & `XmmScratch`,
    // `R10` is NOT in `WasmRetGprs` (`Rax, Rdx, Rcx, Rsi`)! Wait: what if an overflow result ITSELF was allocated to one of `WasmRetGprs`?
    // Even cleaner: FIRST parallel-move all register results to their allocated destinations? Wait: if a register result's destination
    // is `R10`, moving it first would use `R10` before overflow reads!
    // BEST ORDER (100% ZERO CONFLICT):
    //   a. Copy callee `ret_buf` pointer into `R10` (`R10` is NOT in `WasmRetGprs`!).
    //   b. Build ONE single `EmitParallelMoves` combining ALL register results (`WasmRetGprs`/`WasmRetXmms` -> `dst`)
    //      AND ALL overflow results (`[R10 + k*16]` -> `dst`)!
    //      Check: `R10` is NEVER written by any move in that set before all `[R10 + k*16]` reads finish?
    //      Wait: `EmitParallelMoves` doesn't know `[R10 + k*16]` depends on register `R10`!
    //      So if ANY result has `dst == R10`, don't put `R10` in the base: use `RegVmCtx`? Wait: `r12` is pinned & NEVER a dst!
    //      Wait: `[r12 + OffVmRetBuf]` is a pointer; put it in `RegScratch`? No, `EmitParallelMoves` uses `r11`!
    //      EVEN SIMPLER:
    //      - Step A: Copy all overflow results from `[r12 + OffVmRetBuf]` into `[rbp + OffO2ScratchD]`? No, there can be N overflow results!
    //      - Step A: Copy all register results into their allocated destinations (`EmitParallelMoves`). Since all `WasmRetGprs` are
    //        source regs and none of them is `r12`, `r12` STILL holds callee's `WasmVmCtx*`!!
    //      - Wait: what if a register result's destination is a GPR `g`, and later Step B reads overflow results from `[r12 + OffVmRetBuf]`?
    //        In Step B, we load `r11 = [r12 + OffVmRetBuf]`, and for each overflow result `i` whose `dst` is `O2ValLoc`:
    //        - `dst == Gpr(d)`: `mov d, [r11 + off]` (uses ZERO scratch regs!)
    //        - `dst == Xmm(x)`: `movss/movsd/movdqu x, [r11 + off]` (uses ZERO scratch regs!)
    //        - `dst == Spill8/Spill16`: transfer via `XmmScratch` (`movq/movdqu xmm15, [r11 + off]; movq/movdqa [rbp + dst_off], xmm15`) — uses ZERO GPRs!
    //        Notice Step B NEVER touches ANY register result stored in Step A (because every call result has a DISTINCT `O2ValLoc`,
    //        and Step B ONLY writes each overflow result's own `dst` + `r11` + `xmm15`)!!
    //      - Step C: Restore caller `r12 = [rbp + OffFrameSavedCtx]` and reload `rbx = [r12 + OffVmMem0Base]`!
    //      **100% SOUND FOR ARBITRARY MULTI-VALUE + OVERFLOW + V128 CALL RESULTS!**
    rc := if call_inst != wasm_ir.NoInst { self.f.InstResultCount(call_inst) } else { 0 }

    var pmoves := List[ParallelMove].New(self.a)
    for i in 0..rc {
        if i >= callee_abi.results.Len() {
            break
        }
        rl := callee_abi.results[i]
        if rl.kind == AbiLocKind.Overflow {
            continue
        }
        rv := self.f.InstResultAt(call_inst, i)
        dst := ValLocToMoveLoc(self.ValLoc(rv)) else { continue }
        src := if rl.kind == AbiLocKind.Gpr { MoveLoc.OfGpr(rl.gpr) } else { MoveLoc.OfXmm(rl.xmm) }
        pmoves.Push(ParallelMove(src: src, dst: dst, ty: self.f.ValType(rv))) else { fail OomErr() }
    }
    try EmitParallelMoves(self.a, mut self.code.enc, self.opts.features, pmoves.Items())

    if callee_abi.result_overflow_slots > 0 && rc > 0 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
        for i in 0..rc {
            if i >= callee_abi.results.Len() {
                break
            }
            rl := callee_abi.results[i]
            if rl.kind != AbiLocKind.Overflow {
                continue
            }
            rv := self.f.InstResultAt(call_inst, i)
            loc := self.ValLoc(rv)
            if loc.kind == O2LocKind.None {
                continue
            }
            src := MemOff(RegScratch, Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes)
            ty := self.f.ValType(rv)
            match loc.kind {
                .Gpr {
                    w := if ty == wasm_ir.IrType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
                    self.code.enc.MovRM(w, loc.gpr, src)
                }
                .Xmm {
                    mv := match ty {
                        .F32 { masm_x64.VecMove.Movss }
                        .F64 { masm_x64.VecMove.Movsd }
                        _ { masm_x64.VecMove.Movdqu }
                    }
                    self.VecLoad(mv, loc.xmm, src)
                }
                .Spill8 {
                    if self.UseAvx() {
                        self.code.enc.VmovqXM(XmmScratch, src)
                        self.code.enc.VmovqMX(MemOff(RegFp, loc.rbp_off), XmmScratch)
                    } else {
                        self.code.enc.MovqXM(XmmScratch, src)
                        self.code.enc.MovqMX(MemOff(RegFp, loc.rbp_off), XmmScratch)
                    }
                }
                .Spill16 {
                    self.VecLoad(masm_x64.VecMove.Movdqu, XmmScratch, src)
                    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, loc.rbp_off), XmmScratch)
                }
                _ {}
            }
        }
    }

    // Restore caller `r12` (if needed) and reload `rbx = [r12 + OffVmMem0Base]` (if module has memory that may grow).
    if !same_ctx {
        self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
    }
    if !skip_mem0_reload {
        self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    }
}

// --- C-ABI Helper Call Bridge (Win64 & SysV) ---

O2.EmitHelperCall2Imm(mut self, helper_off: i32, imm1: i64) {
    if self.opts.target_os == TargetOs.Windows {
        self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegVmCtx)
        self.code.enc.MovImm64(masm_x64.Gpr.Rdx, imm1)
    } else {
        self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegVmCtx)
        self.code.enc.MovImm64(masm_x64.Gpr.Rsi, imm1)
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmHelpersPtr))
    self.code.CallM(MemOff(RegScratch, helper_off))
}

O2.EmitHelperCallFromTempC(mut self, helper_off: i32, n_extra: int, check_trap: bool) {
    if self.opts.target_os == TargetOs.Windows {
        self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegVmCtx)
        if n_extra >= 1 {
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdx, MemOff(RegFp, OffFrameTempC))
        }
        if n_extra >= 2 {
            off1 := OffFrameTempC + 8
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, MemOff(RegFp, off1))
        }
        if n_extra >= 3 {
            off2 := OffFrameTempC + 16
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R9, MemOff(RegFp, off2))
        }
        if n_extra >= 4 {
            off3 := OffFrameTempC + 24
            self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegFp, off3))
            self.code.enc.MovMR(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, OffWin64Arg4), RegScratch)
        }
        if n_extra >= 5 {
            off4 := OffFrameTempC + 32
            self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegFp, off4))
            self.code.enc.MovMR(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, OffWin64Arg5), RegScratch)
        }
    } else {
        self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegVmCtx)
        if n_extra >= 1 {
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, MemOff(RegFp, OffFrameTempC))
        }
        if n_extra >= 2 {
            off1 := OffFrameTempC + 8
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdx, MemOff(RegFp, off1))
        }
        if n_extra >= 3 {
            off2 := OffFrameTempC + 16
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, MemOff(RegFp, off2))
        }
        if n_extra >= 4 {
            off3 := OffFrameTempC + 24
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, MemOff(RegFp, off3))
        }
        if n_extra >= 5 {
            off4 := OffFrameTempC + 32
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R9, MemOff(RegFp, off4))
        }
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmHelpersPtr))
    self.code.CallM(MemOff(RegScratch, helper_off))
    if check_trap {
        self.uses_trap_exit = true
        ok_lbl := self.code.enc.NewLabel()
        self.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
        self.code.enc.Jcc(masm_x64.Cond.E, ok_lbl)
        self.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTrapCode))
        self.code.enc.Jmp(self.trap_exit_label)
        self.code.enc.Bind(ok_lbl)
    }
}
