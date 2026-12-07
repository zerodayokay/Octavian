// Tier 1 `Glint-Wasm` Liftoff bytecode dispatch loop, structured control flow
// (`block`, `loop`, `if`/`else`/`end`, `br`, `br_if`, `br_table`, `return`),
// direct/indirect calls & tail calls, and C-ABI helper call bridge.

import masm_x64
import oct_front.wasm

// --- Main Single-Pass Decode & Emit Loop ---

Liftoff.EmitBody(mut self, r: mut wasm.BinaryReader, fn_abi: &FuncAbi): WasmCompileError!void {
    for !r.IsEof() {
        if self.ctrls.Len() == 0 {
            break
        }
        op := r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unexpected EOF in function body") }
        cur_unreach := self.ctrls[self.ctrls.Len() - 1].unreachable
        if cur_unreach {
            try self.HandleUnreachableOp(r, op, fn_abi)
            continue
        }
        self.ClearPins()
        match op {
            wasm.OpUnreachable {
                self.code.enc.Jmp(self.UseTrap(TrapUnreachable))
                self.MarkUnreachable()
            }
            wasm.OpNop {}
            wasm.OpBlock { try self.EmitBlock(r) }
            wasm.OpLoop { try self.EmitLoop(r) }
            wasm.OpIf { try self.EmitIf(r) }
            wasm.OpElse { try self.EmitElse() }
            wasm.OpEnd { try self.EmitEnd(fn_abi) }
            wasm.OpBr { try self.EmitBr(r, fn_abi) }
            wasm.OpBrIf { try self.EmitBrIf(r, fn_abi) }
            wasm.OpBrTable { try self.EmitBrTable(r, fn_abi) }
            wasm.OpReturn { try self.EmitReturn(fn_abi) }
            wasm.OpCall { try self.EmitCall(r, false) }
            wasm.OpCallIndirect { try self.EmitCallIndirect(r, false) }
            wasm.OpReturnCall { try self.EmitCall(r, true) }
            wasm.OpReturnCallIndirect { try self.EmitCallIndirect(r, true) }
            wasm.OpDrop { try self.EmitDrop() }
            wasm.OpSelect { try self.EmitSelect() }
            wasm.OpSelectTyped {
                cnt := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad select type count") }
                for _ in 0..int(cnt) {
                    _ = r.ReadValType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad select valtype") }
                }
                try self.EmitSelect()
            }
            wasm.OpLocalGet {
                idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad local.get idx") }
                try self.PushLocal(idx)
            }
            wasm.OpLocalSet {
                idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad local.set idx") }
                try self.EmitLocalSet(idx, false)
            }
            wasm.OpLocalTee {
                idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad local.tee idx") }
                try self.EmitLocalSet(idx, true)
            }
            wasm.OpGlobalGet {
                idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad global.get idx") }
                try self.EmitGlobalGet(idx)
            }
            wasm.OpGlobalSet {
                idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad global.set idx") }
                try self.EmitGlobalSet(idx)
            }
            wasm.OpTableGet {
                tidx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.get idx") }
                try self.EmitTableGet(tidx)
            }
            wasm.OpTableSet {
                tidx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.set idx") }
                try self.EmitTableSet(tidx)
            }
            wasm.OpMemorySize {
                midx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.size idx") }
                try self.EmitMemorySize(midx)
            }
            wasm.OpMemoryGrow {
                midx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.grow idx") }
                try self.EmitMemoryGrow(midx)
            }
            wasm.OpI32Const {
                v := r.ReadI32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad i32.const") }
                try self.PushI32Const(v)
            }
            wasm.OpI64Const {
                v := r.ReadI64() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad i64.const") }
                try self.PushI64Const(v)
            }
            wasm.OpF32Const {
                bits := r.ReadF32Bits() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad f32.const") }
                try self.EmitF32Const(bits)
            }
            wasm.OpF64Const {
                bits := r.ReadF64Bits() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad f64.const") }
                try self.EmitF64Const(bits)
            }
            wasm.OpRefNull {
                rt := r.ReadRefType() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad ref.null type") }
                try self.EmitRefNull(rt)
            }
            wasm.OpRefIsNull { try self.EmitRefIsNull() }
            wasm.OpRefFunc {
                fidx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad ref.func idx") }
                try self.EmitRefFunc(fidx)
            }
            wasm.OpPrefixFc {
                sub := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFC sub-opcode") }
                try self.EmitPrefixFc(r, sub)
            }
            wasm.OpPrefixFd {
                sub := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFD sub-opcode") }
                try self.EmitSimdOp(r, sub)
            }
            _ {
                if op >= wasm.OpI32Load && op <= wasm.OpI64Store32 {
                    try self.EmitScalarMemOp(r, op)
                } else {
                    try self.EmitScalarNumericOp(op)
                }
            }
        }
    }
    if self.ctrls.Len() != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unterminated function body")
    }
}

// --- Unreachable Dead-Code Handling ---

Liftoff.MarkUnreachable(mut self) {
    top_i := self.ctrls.Len() - 1
    if top_i >= 0 {
        self.ctrls[top_i].unreachable = true
        h := self.ctrls[top_i].height
        self.TruncateVStack(h)
    }
}

Liftoff.TruncateVStack(mut self, target_len: int) {
    for self.vstack.Len() > target_len {
        s := self.vstack.Pop() else { break }
        if s.kind == VLocKind.Gpr {
            ri := Cast[int](u8(s.gpr))
            if self.gpr_ref[ri] > 0 {
                self.gpr_ref[ri] -= 1
            }
        } else if s.kind == VLocKind.Xmm {
            xi := Cast[int](u8(s.xmm))
            if self.xmm_ref[xi] > 0 {
                self.xmm_ref[xi] -= 1
            }
        }
    }
}

Liftoff.HandleUnreachableOp(mut self, r: mut wasm.BinaryReader, op: u8, fn_abi: &FuncAbi): WasmCompileError!void {
    match op {
        wasm.OpBlock | wasm.OpLoop | wasm.OpIf {
            bt := r.ReadBlockType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad blocktype in dead code") }
            sig := self.m.BlockSig(bt) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid blocktype index") }
            lbl := self.code.enc.NewLabel()
            blk := CtrlBlock(
                opcode: op,
                block_type: bt,
                height: self.vstack.Len(),
                param_count: sig.params.Len(),
                result_count: sig.results.Len(),
                branch_label: lbl,
                end_label: lbl,
                else_label: lbl,
                has_else: false,
                outer_unreachable: true,
                unreachable: true,
                has_branch_to_end: false,
            )
            self.ctrls.Push(blk) else { fail OomErr() }
        }
        wasm.OpElse { try self.EmitElse() }
        wasm.OpEnd { try self.EmitEnd(fn_abi) }
        wasm.OpBr | wasm.OpBrIf | wasm.OpCall | wasm.OpReturnCall | wasm.OpLocalGet | wasm.OpLocalSet | wasm.OpLocalTee | wasm.OpGlobalGet | wasm.OpGlobalSet | wasm.OpTableGet | wasm.OpTableSet | wasm.OpMemorySize | wasm.OpMemoryGrow | wasm.OpRefFunc {
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad u32 imm in dead code") }
        }
        wasm.OpBrTable {
            cnt := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table count in dead code") }
            for _ in 0..int(cnt) {
                _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table target in dead code") }
            }
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table default in dead code") }
        }
        wasm.OpCallIndirect | wasm.OpReturnCallIndirect {
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad call_indirect type in dead code") }
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad call_indirect table in dead code") }
        }
        wasm.OpSelectTyped {
            cnt := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad select count in dead code") }
            for _ in 0..int(cnt) {
                _ = r.ReadValType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad select type in dead code") }
            }
        }
        wasm.OpI32Const { _ = r.ReadI32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad i32.const in dead code") } }
        wasm.OpI64Const { _ = r.ReadI64() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad i64.const in dead code") } }
        wasm.OpF32Const { _ = r.ReadF32Bits() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad f32.const in dead code") } }
        wasm.OpF64Const { _ = r.ReadF64Bits() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad f64.const in dead code") } }
        wasm.OpRefNull { _ = r.ReadRefType() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad ref.null in dead code") } }
        wasm.OpPrefixFc {
            sub := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFC sub in dead code") }
            try SkipDeadFcImmediates(r, sub)
        }
        wasm.OpPrefixFd {
            sub := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFD sub in dead code") }
            try SkipDeadSimdImmediates(r, sub)
        }
        _ {
            if op >= wasm.OpI32Load && op <= wasm.OpI64Store32 {
                _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memarg align in dead code") }
                _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memarg offset in dead code") }
            }
        }
    }
}

SkipDeadFcImmediates(r: mut wasm.BinaryReader, sub: u32): WasmCompileError!void {
    match sub {
        wasm.FcMemoryInit | wasm.FcMemoryCopy | wasm.FcTableInit | wasm.FcTableCopy {
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFC imm1") }
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFC imm2") }
        }
        wasm.FcDataDrop | wasm.FcMemoryFill | wasm.FcElemDrop | wasm.FcTableGrow | wasm.FcTableSize | wasm.FcTableFill {
            _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad 0xFC imm") }
        }
        _ {}
    }
}

SkipDeadSimdImmediates(r: mut wasm.BinaryReader, sub: u32): WasmCompileError!void {
    if sub <= wasm.SimdV128Store || sub == wasm.SimdV128Load32Zero || sub == wasm.SimdV128Load64Zero {
        _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd align") }
        _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd offset") }
    } else if sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Store64Lane {
        _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd lane align") }
        _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd lane offset") }
        _ = r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd lane idx") }
    } else if sub == wasm.SimdV128Const || sub == wasm.SimdI8x16Shuffle {
        _ = r.ReadV128() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd 16B imm") }
    } else if sub >= wasm.SimdI8x16ExtractLaneS && sub <= wasm.SimdF64x2ReplaceLane {
        _ = r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd lane idx") }
    }
}

// --- Structured Control Flow (`block`, `loop`, `if`, `else`, `end`) ---

Liftoff.EmitBlock(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    bt := r.ReadBlockType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad block blocktype") }
    sig := self.m.BlockSig(bt) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid block type index") }
    self.SpillAll()
    base_h := self.vstack.Len() - sig.params.Len()
    if base_h < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "block params underflow")
    }
    end_lbl := self.code.enc.NewLabel()
    blk := CtrlBlock(
        opcode: wasm.OpBlock,
        block_type: bt,
        height: base_h,
        param_count: sig.params.Len(),
        result_count: sig.results.Len(),
        branch_label: end_lbl,
        end_label: end_lbl,
        else_label: masm_x64.Label(id: 0),
        has_else: false,
        outer_unreachable: false,
        unreachable: false,
        has_branch_to_end: false,
    )
    self.ctrls.Push(blk) else { fail OomErr() }
}

Liftoff.EmitLoop(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    bt := r.ReadBlockType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad loop blocktype") }
    sig := self.m.BlockSig(bt) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid loop type index") }
    self.SpillAll()
    base_h := self.vstack.Len() - sig.params.Len()
    if base_h < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "loop params underflow")
    }
    loop_lbl := self.code.enc.NewLabel()
    end_lbl := self.code.enc.NewLabel()
    self.code.enc.Bind(loop_lbl)
    if self.opts.emit_tier_budget {
        // Loop-backedge tier-up budget decrement using ONLY `RegScratch` (`r11`): `self.SpillAll()` ran before `loop_lbl`,
        // so 0 VStack GPRs/XMMs are live here and `helpers.tier_up` can compile O2 on the very first hot call!
        loop_cont := self.code.enc.NewLabel()
        loop_tu := self.code.enc.NewLabel()
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmTierBudgets))
        self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
        self.code.enc.Jcc(masm_x64.Cond.E, loop_cont)
        budget_off := Trunc[i32](self.defined_func_idx) * 4
        self.code.enc.AluMI(masm_x64.AluOp.Sub, masm_x64.Width.W32, MemOff(RegScratch, budget_off), 1)
        self.code.enc.Jcc(masm_x64.Cond.Le, loop_tu)
        self.code.enc.Bind(loop_cont)
        self.loop_tier_ups.Push(LoopTierUpStub(slow_label: loop_tu, resume_label: loop_cont)) else { fail OomErr() }
    }
    blk := CtrlBlock(
        opcode: wasm.OpLoop,
        block_type: bt,
        height: base_h,
        param_count: sig.params.Len(),
        result_count: sig.results.Len(),
        branch_label: loop_lbl,
        end_label: end_lbl,
        else_label: masm_x64.Label(id: 0),
        has_else: false,
        outer_unreachable: false,
        unreachable: false,
        has_branch_to_end: false,
    )
    self.ctrls.Push(blk) else { fail OomErr() }
}

Liftoff.EmitIf(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    bt := r.ReadBlockType(true) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad if blocktype") }
    sig := self.m.BlockSig(bt) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid if type index") }
    cond := try self.PopToGprRead()
    self.code.enc.TestRR(masm_x64.Width.W32, cond, cond)
    self.ClearPins()
    // Spill block params and outer stack BEFORE the branch so both `then` and `else`/`end` see identical spilled params.
    // Note: `SpillAll` only emits `mov` instructions (no flag clobbers), EXCEPT if an I32Const/I64Const == 0 was
    // materialized with `xor`, which we avoid in `SpillSlotAt` (uses `mov r11d, imm`)! So ZF stays 100% intact!
    self.SpillAll()
    else_lbl := self.code.enc.NewLabel()
    end_lbl := self.code.enc.NewLabel()
    self.code.enc.Jcc(masm_x64.Cond.E, else_lbl)
    base_h := self.vstack.Len() - sig.params.Len()
    if base_h < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "if params underflow")
    }
    blk := CtrlBlock(
        opcode: wasm.OpIf,
        block_type: bt,
        height: base_h,
        param_count: sig.params.Len(),
        result_count: sig.results.Len(),
        branch_label: end_lbl,
        end_label: end_lbl,
        else_label: else_lbl,
        has_else: false,
        outer_unreachable: false,
        unreachable: false,
        has_branch_to_end: false,
    )
    self.ctrls.Push(blk) else { fail OomErr() }
}

Liftoff.EmitElse(mut self): WasmCompileError!void {
    top_i := self.ctrls.Len() - 1
    if top_i < 0 || self.ctrls[top_i].opcode != wasm.OpIf || self.ctrls[top_i].has_else {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unexpected else")
    }
    blk := self.ctrls[top_i]
    if blk.outer_unreachable {
        self.ctrls[top_i].has_else = true
        return
    }
    // If end of `then` arm is reachable, move results to canonical merge slots and jump to `end_label`.
    if !blk.unreachable {
        try self.MoveTopToCanonical(blk.height, blk.result_count)
        self.code.enc.Jmp(blk.end_label)
        self.ctrls[top_i].has_branch_to_end = true
    }
    // Bind `else_label` and restore VStack to block entry params (which were spilled before `jz else_label`).
    self.code.enc.Bind(blk.else_label)
    self.TruncateVStack(blk.height)
    sig := self.m.BlockSig(blk.block_type) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid if blocktype") }
    for vt in sig.params {
        try self.PushSpill(vt)
    }
    self.ctrls[top_i].has_else = true
    self.ctrls[top_i].unreachable = false
}

Liftoff.EmitEnd(mut self, fn_abi: &FuncAbi): WasmCompileError!void {
    if self.ctrls.Len() == 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "control stack underflow on end")
    }
    blk := self.ctrls.Pop() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "control stack underflow") }
    if blk.outer_unreachable {
        return
    }
    // Function root `end`: move results to Wasm return ABI and fall through / jump to `ret_label`.
    if blk.opcode == 0x00 {
        if !blk.unreachable {
            try self.MoveTopToCanonical(0, blk.result_count)
        }
        self.code.enc.Bind(blk.end_label)
        if !blk.unreachable || blk.has_branch_to_end {
            try self.EmitLoadReturnsFromSpill(fn_abi)
            self.code.enc.Jmp(self.ret_label)
        }
        self.TruncateVStack(0)
        return
    }
    // If `if` had no `else`, bind `else_label` at `end_label` (false path skips `then` with params already in merge slots!).
    if !blk.unreachable {
        try self.MoveTopToCanonical(blk.height, blk.result_count)
    }
    if blk.opcode == wasm.OpIf && !blk.has_else {
        self.code.enc.Bind(blk.else_label)
    }
    self.code.enc.Bind(blk.end_label)

    end_reachable := !blk.unreachable || blk.has_branch_to_end || (blk.opcode == wasm.OpIf && !blk.has_else)
    self.TruncateVStack(blk.height)
    if end_reachable {
        sig := self.m.BlockSig(blk.block_type) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "invalid blocktype on end") }
        for vt in sig.results {
            try self.PushSpill(vt)
        }
        if self.ctrls.Len() > 0 {
            self.ctrls[self.ctrls.Len() - 1].unreachable = false
        }
    } else {
        if self.ctrls.Len() > 0 {
            self.ctrls[self.ctrls.Len() - 1].unreachable = true
        }
    }
}

// Copies the top `arity` values of `self.vstack` into canonical spill slots `dst_base .. dst_base + arity`
// in forward order (safe because `dst_base <= vstack.Len() - arity`) using only `RegScratch`/`XmmScratch`.
// Does NOT modify `self.vstack` or register ref counts (so callers like `br_if` keep fallthrough regs intact!).
Liftoff.MoveTopToCanonical(mut self, dst_base: int, arity: int): WasmCompileError!void {
    if arity <= 0 {
        return
    }
    src_base := self.vstack.Len() - arity
    if src_base < dst_base {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "branch arity exceeds operand stack height")
    }
    for j in 0..arity {
        s_idx := src_base + j
        d_idx := dst_base + j
        s := self.vstack[s_idx]
        if s.kind == VLocKind.Spill && s_idx == d_idx {
            continue
        }
        dst := MemOff(RegFp, self.SpillOff(d_idx))
        if IsXmmValType(s.val_type) {
            match s.kind {
                .Xmm { self.StoreXmmToMem(s.val_type, dst, s.xmm) }
                .Local {
                    self.LoadMemToXmm(s.val_type, XmmScratch, MemOff(RegFp, self.local_offs[Cast[int](s.local_idx)]))
                    self.StoreXmmToMem(s.val_type, dst, XmmScratch)
                }
                .Spill {
                    self.LoadMemToXmm(s.val_type, XmmScratch, MemOff(RegFp, self.SpillOff(s_idx)))
                    self.StoreXmmToMem(s.val_type, dst, XmmScratch)
                }
                _ {
                    self.MaterializeToGpr(s, s_idx, RegScratch)
                    self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
                }
            }
        } else {
            match s.kind {
                .Gpr { self.StoreGprToMem(s.val_type, dst, s.gpr) }
                _ {
                    self.MaterializeToGpr(s, s_idx, RegScratch)
                    self.StoreGprToMem(s.val_type, dst, RegScratch)
                }
            }
        }
    }
}

// Loads function return values from canonical spill slots `0..fn_abi.results.Len()` into the frozen Wasm return ABI.
Liftoff.EmitLoadReturnsFromSpill(mut self, fn_abi: &FuncAbi): WasmCompileError!void {
    if fn_abi.result_overflow_slots > 0 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
        // Store overflow results first while RegScratch holds `ret_buf` (using `R10` as temporary GPR if needed? No,
        // spill slots can be loaded through `Rax` / `XmmScratch` BEFORE loading return registers!).
        for i in 0..fn_abi.results.Len() {
            rl := fn_abi.results[i]
            if rl.kind != AbiLocKind.Overflow {
                continue
            }
            src := MemOff(RegFp, self.SpillOff(i))
            dst_off := Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes
            dst := MemOff(RegScratch, dst_off)
            if rl.val_type == wasm.ValType.V128 {
                self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, src)
                self.code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, XmmScratch)
            } else {
                load_w := if rl.val_type == wasm.ValType.I32 || rl.val_type == wasm.ValType.F32 {
                    masm_x64.Width.W32
                } else {
                    masm_x64.Width.W64
                }
                dst_hi := dst_off + OffValHi
                self.code.enc.MovRM(load_w, masm_x64.Gpr.Rax, src)
                self.code.enc.MovMR(masm_x64.Width.W64, dst, masm_x64.Gpr.Rax)
                self.code.enc.MovMI(masm_x64.Width.W64, MemOff(RegScratch, dst_hi), 0)
            }
        }
    }
    // Load register returns directly from their canonical spill slots.
    for i in 0..fn_abi.results.Len() {
        rl := fn_abi.results[i]
        src := MemOff(RegFp, self.SpillOff(i))
        match rl.kind {
            .Gpr { self.LoadMemToGpr(rl.val_type, rl.gpr, src) }
            .Xmm { self.LoadMemToXmm(rl.val_type, rl.xmm, src) }
            .Overflow {}
        }
    }
}

// --- Branches (`br`, `br_if`, `br_table`, `return`) ---

Liftoff.ResolveBranchTarget(mut self, depth: u32): WasmCompileError!(idx: int, arity: int, height: int, label: masm_x64.Label) {
    d := Cast[int](depth)
    if d < 0 || d >= self.ctrls.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "branch depth out of bounds")
    }
    ti := self.ctrls.Len() - 1 - d
    blk := self.ctrls[ti]
    arity := if blk.opcode == wasm.OpLoop { blk.param_count } else { blk.result_count }
    if blk.opcode != wasm.OpLoop {
        self.ctrls[ti].has_branch_to_end = true
    }
    return (idx: ti, arity: arity, height: blk.height, label: blk.branch_label)
}

Liftoff.EmitBr(mut self, r: mut wasm.BinaryReader, fn_abi: &FuncAbi): WasmCompileError!void {
    _ = fn_abi
    depth := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br depth") }
    t := try self.ResolveBranchTarget(depth)
    try self.MoveTopToCanonical(t.height, t.arity)
    self.code.enc.Jmp(t.label)
    self.MarkUnreachable()
}

Liftoff.EmitBrIf(mut self, r: mut wasm.BinaryReader, fn_abi: &FuncAbi): WasmCompileError!void {
    _ = fn_abi
    depth := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_if depth") }
    cond := try self.PopToGprRead()
    t := try self.ResolveBranchTarget(depth)
    self.code.enc.TestRR(masm_x64.Width.W32, cond, cond)
    self.ClearPins()
    if t.arity == 0 {
        // Fast path: 0-arity branch jumps directly without touching fallthrough registers!
        self.code.enc.Jcc(masm_x64.Cond.Ne, t.label)
        return
    }
    skip := self.code.enc.NewLabel()
    self.code.enc.Jcc(masm_x64.Cond.E, skip)
    try self.MoveTopToCanonical(t.height, t.arity)
    self.code.enc.Jmp(t.label)
    self.code.enc.Bind(skip)
}

Liftoff.EmitBrTable(mut self, r: mut wasm.BinaryReader, fn_abi: &FuncAbi): WasmCompileError!void {
    _ = fn_abi
    cnt := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table count") }
    var depths := List[u32].New(self.a)
    for _ in 0..int(cnt) {
        d := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table label") }
        depths.Push(d) else { fail OomErr() }
    }
    def_depth := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad br_table default") }
    idx_reg := try self.PopToGprMut()
    // Zero-extend 32-bit table index into 64-bit for `Enc.Switch` unsigned 64-bit bounds check.
    self.code.enc.MovRR(masm_x64.Width.W32, idx_reg, idx_reg)

    def_t := try self.ResolveBranchTarget(def_depth)
    if cnt == 0 {
        // Degenerate br_table with only a default target.
        try self.MoveTopToCanonical(def_t.height, def_t.arity)
        self.code.enc.Jmp(def_t.label)
        self.MarkUnreachable()
        return
    }

    // Build jump-table case labels. If a target requires value moves, give it a tiny stub; else jump directly!
    var case_labels := List[masm_x64.Label].New(self.a)
    var stubs_height := List[int].New(self.a)
    var stubs_arity := List[int].New(self.a)
    var stubs_dest := List[masm_x64.Label].New(self.a)
    var stubs_lbl := List[masm_x64.Label].New(self.a)
    for d in depths.Items() {
        t := try self.ResolveBranchTarget(d)
        if t.arity == 0 {
            case_labels.Push(t.label) else { fail OomErr() }
        } else {
            stub := self.code.enc.NewLabel()
            case_labels.Push(stub) else { fail OomErr() }
            stubs_lbl.Push(stub) else { fail OomErr() }
            stubs_height.Push(t.height) else { fail OomErr() }
            stubs_arity.Push(t.arity) else { fail OomErr() }
            stubs_dest.Push(t.label) else { fail OomErr() }
        }
    }
    def_stub := if def_t.arity == 0 { def_t.label } else { self.code.enc.NewLabel() }

    // Allocate base GPR distinct from idx_reg (`RegScratch` is `t`, `base` is an allocatable GPR).
    base_reg := self.AllocGpr()
    _ = self.code.enc.Switch(idx_reg, base_reg, RegScratch, case_labels.Items(), def_stub)

    if def_t.arity > 0 {
        self.code.enc.Bind(def_stub)
        try self.MoveTopToCanonical(def_t.height, def_t.arity)
        self.code.enc.Jmp(def_t.label)
    }
    for i in 0..stubs_lbl.Len() {
        self.code.enc.Bind(stubs_lbl[i])
        try self.MoveTopToCanonical(stubs_height[i], stubs_arity[i])
        self.code.enc.Jmp(stubs_dest[i])
    }
    self.MarkUnreachable()
}

Liftoff.EmitReturn(mut self, fn_abi: &FuncAbi): WasmCompileError!void {
    root := self.ctrls[0]
    try self.MoveTopToCanonical(0, root.result_count)
    try self.EmitLoadReturnsFromSpill(fn_abi)
    self.code.enc.Jmp(self.ret_label)
    self.MarkUnreachable()
}

// --- Direct Calls, Indirect Calls & Tail Calls ---

Liftoff.EmitCall(mut self, r: mut wasm.BinaryReader, is_tail: bool): WasmCompileError!void {
    callee_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad call func idx") }
    callee_ft := self.m.FuncTypeOf(callee_idx) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call func idx out of bounds") }
    callee_abi := ComputeFuncAbi(self.a, callee_ft.params.Items(), callee_ft.results.Items()) else { fail OomErr() }

    // Spill live values below the call's arguments, then pop/spill arguments into canonical slots.
    self.SpillAll()
    argc := callee_abi.params.Len()
    arg_base := self.vstack.Len() - argc
    if arg_base < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call arguments underflow")
    }

    can_true_tail := is_tail && callee_abi.param_overflow_slots <= self.caller_overflow_slots
    if !can_true_tail {
        out_bytes := Trunc[i32](callee_abi.param_overflow_slots) * WasmArgSlotBytes
        self.NoteOutgoingBytes(out_bytes)
    }

    // 1. Store overflow arguments to `[rsp + k*16]` (normal call) or `[rbp + 16 + k*16]` (true tail call).
    self.EmitStoreCallOverflowArgs(&callee_abi, arg_base, can_true_tail)

    // 2. Load register arguments into frozen Wasm param registers (`rdi..r9`, `xmm0..xmm7`).
    self.EmitLoadCallRegArgs(&callee_abi, arg_base)

    // 3. Pop consumed arguments from VStack.
    self.TruncateVStack(arg_base)

    // 4. Load callee PC into `r11` and callee `WasmVmCtx*` into `r12` (saving caller `r12` on non-tail calls).
    idx_off := Trunc[i32](callee_idx) * 8
    if !can_true_tail {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameSavedCtx), RegVmCtx)
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmFuncTablePtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, idx_off))
    // Swap `r12` to callee's `WasmVmCtx*` and refresh `rbx = [r12 + OffVmMem0Base]` when memory exists or calling an import.
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegVmCtx, OffVmFuncCtxPtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegVmCtx, idx_off))
    if callee_idx < self.m.num_imported_funcs || self.m.TotalMemories() > 0 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    }

    if can_true_tail {
        // True O(1)-stack tail call: tear down frame and jump to callee PC in `r11`!
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.JmpR(RegScratch)
        self.MarkUnreachable()
        return
    }

    // 5. Perform direct call and propagate traps (checking callee `r12` BEFORE restoring caller `r12`!).
    self.code.CallR(RegScratch)
    try self.EmitPostCallCheckAndResults(&callee_abi, is_tail)
}

Liftoff.EmitCallIndirect(mut self, r: mut wasm.BinaryReader, is_tail: bool): WasmCompileError!void {
    type_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad call_indirect type idx") }
    table_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad call_indirect table idx") }
    if table_idx != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-table call_indirect (table_idx > 0) not yet supported in Liftoff")
    }
    if int(type_idx) >= self.m.types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call_indirect type index out of bounds")
    }
    callee_ft := &self.m.types[int(type_idx)]
    callee_abi := ComputeFuncAbi(self.a, callee_ft.params.Items(), callee_ft.results.Items()) else { fail OomErr() }

    // Pop table element index (`i32`) first, then spill all remaining live slots including call args.
    elem_reg := try self.PopToGprMut()
    self.code.enc.MovRR(masm_x64.Width.W32, elem_reg, elem_reg)
    // Save elem_idx in `[rbp + OffFrameTempA]` before SpillAll clears registers.
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempA), elem_reg)
    self.ClearPins()
    self.SpillAll()

    argc := callee_abi.params.Len()
    arg_base := self.vstack.Len() - argc
    if arg_base < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "call_indirect arguments underflow")
    }

    // Table 0 inline fast path: bounds check, null check, signature check -> load target PC & ctx.
    self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegFp, OffFrameTempA))
    self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTable0Len))
    self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapTableOutOfBounds))

    // Compute slot address = `table0_base + elem_idx * 32` (`shl rax, 5; add rax, [r12 + OffVmTable0Base]`).
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rax, 5)
    self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTable0Base))

    // Check null (`target_pc == 0 -> TrapIndirectCallNull`) and signature (`sig_id != expected -> TrapIndirectCallTypeMismatch`).
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rax, OffSlotTargetPc))
    self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
    self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIndirectCallNull))

    expected_sig := CanonicalSigId(callee_ft)
    self.code.enc.MovImm64(masm_x64.Gpr.R10, Trunc[i64](expected_sig))
    self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(masm_x64.Gpr.Rax, OffSlotSigId))
    self.code.enc.Jcc(masm_x64.Cond.Ne, self.UseTrap(TrapIndirectCallTypeMismatch))

    // Save resolved `(target_pc, target_ctx)` into `[rbp + OffFrameTempA]` / `[rbp + OffFrameTempA + 8]` before loading args.
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempA), RegScratch)
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rax, OffSlotTargetCtx))
    temp_a_hi := OffFrameTempA + 8
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, temp_a_hi), RegScratch)

    can_true_tail := is_tail && callee_abi.param_overflow_slots <= self.caller_overflow_slots
    if !can_true_tail {
        out_bytes := Trunc[i32](callee_abi.param_overflow_slots) * WasmArgSlotBytes
        self.NoteOutgoingBytes(out_bytes)
    }

    self.EmitStoreCallOverflowArgs(&callee_abi, arg_base, can_true_tail)
    self.EmitLoadCallRegArgs(&callee_abi, arg_base)
    self.TruncateVStack(arg_base)

    if !can_true_tail {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameSavedCtx), RegVmCtx)
    }
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffFrameTempA))
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, temp_a_hi))
    self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))

    if can_true_tail {
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.JmpR(RegScratch)
        self.MarkUnreachable()
        return
    }

    self.code.CallR(RegScratch)
    try self.EmitPostCallCheckAndResults(&callee_abi, is_tail)
}

Liftoff.EmitStoreCallOverflowArgs(mut self, callee_abi: &FuncAbi, arg_base: int, is_tail: bool) {
    base_reg := if is_tail { RegFp } else { masm_x64.Gpr.Rsp }
    base_off := if is_tail { OffCallerOverflowBase } else { OffZero }
    for i in 0..callee_abi.params.Len() {
        p := callee_abi.params[i]
        if p.kind != AbiLocKind.Overflow {
            continue
        }
        src := MemOff(RegFp, self.SpillOff(arg_base + i))
        dst_off := base_off + Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
        dst := MemOff(base_reg, dst_off)
        if p.val_type == wasm.ValType.V128 {
            self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, src)
            self.code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, XmmScratch)
        } else {
            load_w := if p.val_type == wasm.ValType.I32 || p.val_type == wasm.ValType.F32 {
                masm_x64.Width.W32
            } else {
                masm_x64.Width.W64
            }
            dst_hi := dst_off + OffValHi
            self.code.enc.MovRM(load_w, RegScratch, src)
            self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
            self.code.enc.MovMI(masm_x64.Width.W64, MemOff(base_reg, dst_hi), 0)
        }
    }
}

Liftoff.EmitLoadCallRegArgs(mut self, callee_abi: &FuncAbi, arg_base: int) {
    for i in 0..callee_abi.params.Len() {
        p := callee_abi.params[i]
        src := MemOff(RegFp, self.SpillOff(arg_base + i))
        match p.kind {
            .Gpr { self.LoadMemToGpr(p.val_type, p.gpr, src) }
            .Xmm { self.LoadMemToXmm(p.val_type, p.xmm, src) }
            .Overflow {}
        }
    }
}

Liftoff.EmitPostCallCheckAndResults(mut self, callee_abi: &FuncAbi, is_tail_fallback: bool): WasmCompileError!void {
    // Check `[r12 + OffVmTrapCode] != 0` on the returning callee's ctx BEFORE restoring caller `r12`!
    // This handles same-instance, cross-instance, AND cross-instance tail-call traps with 1 macro-fused cmp+jne.
    self.uses_trap_exit = true
    ok_lbl := self.code.enc.NewLabel()
    self.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    self.code.enc.Jcc(masm_x64.Cond.E, ok_lbl)
    // Propagate trap: read code, clear callee trap_code, restore caller `r12`, jump to `trap_exit_label`!
    self.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTrapCode))
    self.code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
    self.code.enc.Jmp(self.trap_exit_label)
    self.code.enc.Bind(ok_lbl)

    if is_tail_fallback {
        // Fallback tail call (callee had more overflow args than caller):
        // Callee's return registers (and ret_buf overflow) are ALREADY in our exact return ABI!
        // Restore caller `r12` only if no overflow returns remain, wait: our caller will check our returning `r12`!
        // Leave `r12` pointing at the returning callee ctx (or copy overflow returns into our ctx.ret_buf if needed).
        if callee_abi.result_overflow_slots > 0 {
            self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
            self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
            self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegVmCtx, OffVmRetBuf))
            for k in 0..Cast[int](callee_abi.result_overflow_slots) {
                off := Trunc[i32](k) * WasmArgSlotBytes
                self.code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(RegScratch, off))
                self.code.enc.SseStore(masm_x64.VecMove.Movdqu, MemOff(masm_x64.Gpr.R10, off), XmmScratch)
            }
        } else {
            self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
        }
        if self.m.TotalMemories() > 0 {
            self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
        }
        self.code.enc.Jmp(self.ret_label)
        self.MarkUnreachable()
        return
    }

    // Read any overflow results from returning callee's `[r12 + OffVmRetBuf]` BEFORE restoring caller `r12`!
    res_base := self.vstack.Len()
    if callee_abi.result_overflow_slots > 0 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
        for i in 0..callee_abi.results.Len() {
            rl := callee_abi.results[i]
            if rl.kind != AbiLocKind.Overflow {
                continue
            }
            src_off := Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes
            dst := MemOff(RegFp, self.SpillOff(res_base + i))
            self.code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(RegScratch, src_off))
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, XmmScratch)
        }
    }

    // Restore caller `r12` and reload `rbx = [r12 + OffVmMem0Base]` when module has linear memory!
    self.code.enc.MovRM(masm_x64.Width.W64, RegVmCtx, MemOff(RegFp, OffFrameSavedCtx))
    if self.m.TotalMemories() > 0 {
        self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    }

    // Push results onto VStack (keep register returns live in registers for zero-spill chaining!).
    for rl in callee_abi.results {
        match rl.kind {
            .Gpr { try self.PushGpr(rl.val_type, rl.gpr) }
            .Xmm { try self.PushXmm(rl.val_type, rl.xmm) }
            .Overflow { try self.PushSpill(rl.val_type) }
        }
    }
}

// --- C-ABI Helper Call Bridge (Win64 & SysV) ---
// Helper functions use C-ABI (`rcx, rdx, r8, r9, [rsp+32], [rsp+40]` on Win64; `rdi, rsi, rdx, rcx, r8, r9` on SysV).
// Both Win64 and SysV preserve `rbx, rbp, r12..r15` (so `r12` = ctx and `rbx` = mem0_base survive across helper calls!).
// All live VStack slots MUST be spilled before calling any helper.

// Calls `helpers[helper_off](ctx: r12, imm1: i64)` with no return value.
Liftoff.EmitHelperCall2Imm(mut self, helper_off: i32, imm1: i64) {
    self.NoteOutgoingBytes(MinCallOutgoingBytes)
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

// Calls `helpers[helper_off](ctx: r12, a1, a2, a3, a4, a5)` where `n_extra` args (`1..5`) have been placed in
// `[rbp + OffFrameTempA + 0, 8, 16, 24, 32]` (note: TempA/TempB/TempC give 48 contiguous bytes at `[rbp - 64 .. rbp - 16]`!).
// Wait: TempA is `-32`, TempB is `-48`, TempC is `-64`, so ascending slots from `OffFrameTempC` (`-64`) hold up to 6 qwords!
Liftoff.EmitHelperCallFromTempC(mut self, helper_off: i32, n_extra: int, check_trap: bool) {
    self.NoteOutgoingBytes(MinCallOutgoingBytes)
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
