// Wasm -> SSA lowering for all Core 2.0 scalar, call, tail-call, variable, table,
// linear-memory, numeric, conversion, reference, and `0xFC` prefixed instructions.

import oct_front.wasm

// Emits `LoadMemBase(mem_idx)` and (in non-guarded Compact mode) `LoadMemSize(mem_idx)` +
// `BoundsCheck(idx, size, mem_offset + access_bytes)`. Returns `mem_base` `ValId`.
Builder.EmitMemAccessPrep(
    mut self,
    mem_idx: u32,
    idx_val: ValId,
    mem_offset: u32,
    access_bytes: u32,
): WasmIrError!ValId {
    base_inst := try self.f.AppendInst(self.cur_blk, IrOp.LoadMemBase, IrType.I64, NoVals, u64(mem_idx), 0)
    mem_base := self.f.insts[Cast[int](base_inst)].result
    if !self.opts.guarded_memory || mem_idx != 0 {
        size_inst := try self.f.AppendInst(self.cur_blk, IrOp.LoadMemSize, IrType.I64, NoVals, u64(mem_idx), 0)
        mem_size := self.f.insts[Cast[int](size_inst)].result
        end_off := u64(mem_offset) +% u64(access_bytes)
        chk_args: [2]ValId = [idx_val, mem_size]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.BoundsCheck, IrType.Void, chk_args[..], end_off, mem_idx)
    }
    return mem_base
}

// Helper: emits a 1-arg instruction in `cur_blk` and pushes its result.
Builder.EmitUnary(mut self, op: IrOp, ty: IrType): WasmIrError!void {
    x := try self.PopVal()
    args: [1]ValId = [x]
    id := try self.f.AppendInst(self.cur_blk, op, ty, args[..], 0, 0)
    try self.PushInstResult(id)
}

// Helper: emits a 2-arg instruction in `cur_blk` (popping rhs then lhs) and pushes its result.
Builder.EmitBinary(mut self, op: IrOp, ty: IrType): WasmIrError!void {
    rhs := try self.PopVal()
    lhs := try self.PopVal()
    args: [2]ValId = [lhs, rhs]
    id := try self.f.AppendInst(self.cur_blk, op, ty, args[..], 0, 0)
    try self.PushInstResult(id)
}

// Lowers direct/indirect calls and tail calls (`0x10..0x13`).
Builder.LowerCallOp(mut self, m: &wasm.WasmModule, op: u8, r: mut wasm.BinaryReader): WasmIrError!void {
    if op == wasm.OpCall || op == wasm.OpReturnCall {
        func_idx := r.ReadU32() else e { fail DecodeErr(e) }
        type_idx := m.FuncTypeIdxOf(func_idx) else {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "call function index out of range")
        }
        ft := m.FuncTypeOf(func_idx) else {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "call function type out of range")
        }
        p_len := ft.params.Len()
        if self.val_stack.Len() < p_len {
            fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow on call")
        }
        base := self.val_stack.Len() - p_len
        self.scratch_args.Clear()
        for i in 0..p_len {
            self.scratch_args.Push(self.val_stack[base + i]) else { fail WasmIrError.Oom() }
        }
        self.val_stack.Truncate(base)

        if op == wasm.OpReturnCall {
            arg_span := try self.f.PushArgs(self.scratch_args.Items())
            self.f.blocks[Cast[int](self.cur_blk)].term = Term.ReturnCall(
                func_idx: func_idx,
                args_off: arg_span.off,
                args_len: arg_span.len,
            )
            self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
            self.cur_blk = NoBlock
            return
        }

        try self.EmitCallWithResults(IrOp.Call, u64(func_idx), type_idx, ft)
        return
    }

    // `call_indirect` (`0x11`) or `return_call_indirect` (`0x13`).
    type_idx := r.ReadU32() else e { fail DecodeErr(e) }
    table_idx := r.ReadU32() else e { fail DecodeErr(e) }
    ti := int(type_idx)
    if ti >= m.types.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "call_indirect type index out of range")
    }
    ft := &m.types[ti]
    callee := try self.PopVal()
    p_len := ft.params.Len()
    if self.val_stack.Len() < p_len {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow on call_indirect")
    }
    base := self.val_stack.Len() - p_len
    self.scratch_args.Clear()
    if op == wasm.OpCallIndirect {
        self.scratch_args.Push(callee) else { fail WasmIrError.Oom() }
    }
    for i in 0..p_len {
        self.scratch_args.Push(self.val_stack[base + i]) else { fail WasmIrError.Oom() }
    }
    self.val_stack.Truncate(base)

    if op == wasm.OpReturnCallIndirect {
        arg_span := try self.f.PushArgs(self.scratch_args.Items())
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.ReturnCallIndirect(
            type_idx: type_idx,
            table_idx: table_idx,
            callee: callee,
            args_off: arg_span.off,
            args_len: arg_span.len,
        )
        self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
        self.cur_blk = NoBlock
        return
    }

    try self.EmitCallWithResults(IrOp.CallIndirect, u64(type_idx), table_idx, ft)
}

// Emits a `Call` or `CallIndirect` using `self.scratch_args` with 0, 1, or multi-value results
// and pushes all results onto `val_stack`.
Builder.EmitCallWithResults(
    mut self,
    op: IrOp,
    imm: u64,
    imm2: u32,
    ft: &wasm.FuncType,
): WasmIrError!void {
    r_len := ft.results.Len()
    var primary_ty := IrType.Void
    var extra_tys := List[IrType].New(self.a)
    if r_len >= 1 {
        primary_ty = IrType.FromValType(ft.results[0])
        for i in 1..r_len {
            extra_tys.Push(IrType.FromValType(ft.results[i])) else { fail WasmIrError.Oom() }
        }
    }
    id := try self.f.AllocInst(
        self.cur_blk,
        op,
        primary_ty,
        DefaultFlags(op),
        self.scratch_args.Items(),
        imm,
        imm2,
        extra_tys.Items(),
    )
    self.f.LinkInstEnd(self.cur_blk, id)
    for i in 0..r_len {
        rv := self.f.InstResultAt(id, i)
        try self.PushVal(rv)
    }
}

// Lowers scalar linear-memory load/store instructions (`0x28..0x3E`).
Builder.LowerScalarMemOp(mut self, m: &wasm.WasmModule, op: u8, r: mut wasm.BinaryReader): WasmIrError!void {
    ma := try ReadMemArg(r, m)
    imm2 := PackMemImm2(ma.mem_idx, ma.align, 0, 0)
    guard_flag: u16 = if self.opts.guarded_memory && ma.mem_idx == 0 { InstFlagGuardedMem } else { 0 }

    if op <= wasm.OpI64Load32U {
        ir_op := match op {
            wasm.OpI32Load { IrOp.I32Load }
            wasm.OpI64Load { IrOp.I64Load }
            wasm.OpF32Load { IrOp.F32Load }
            wasm.OpF64Load { IrOp.F64Load }
            wasm.OpI32Load8S { IrOp.I32Load8S }
            wasm.OpI32Load8U { IrOp.I32Load8U }
            wasm.OpI32Load16S { IrOp.I32Load16S }
            wasm.OpI32Load16U { IrOp.I32Load16U }
            wasm.OpI64Load8S { IrOp.I64Load8S }
            wasm.OpI64Load8U { IrOp.I64Load8U }
            wasm.OpI64Load16S { IrOp.I64Load16S }
            wasm.OpI64Load16U { IrOp.I64Load16U }
            wasm.OpI64Load32S { IrOp.I64Load32S }
            _ { IrOp.I64Load32U }
        }
        res_ty := match op {
            wasm.OpI32Load | wasm.OpI32Load8S | wasm.OpI32Load8U | wasm.OpI32Load16S | wasm.OpI32Load16U { IrType.I32 }
            wasm.OpF32Load { IrType.F32 }
            wasm.OpF64Load { IrType.F64 }
            _ { IrType.I64 }
        }
        idx_val := try self.PopVal()
        mem_base := try self.EmitMemAccessPrep(ma.mem_idx, idx_val, ma.mem_offset, ScalarMemAccessBytes(ir_op))
        args: [2]ValId = [mem_base, idx_val]
        id := try self.f.AppendInstFlags(
            self.cur_blk,
            ir_op,
            res_ty,
            DefaultFlags(ir_op) | guard_flag,
            args[..],
            u64(ma.mem_offset),
            imm2,
        )
        try self.PushInstResult(id)
        return
    }

    // Scalar store (`0x36..0x3E`).
    ir_op := match op {
        wasm.OpI32Store { IrOp.I32Store }
        wasm.OpI64Store { IrOp.I64Store }
        wasm.OpF32Store { IrOp.F32Store }
        wasm.OpF64Store { IrOp.F64Store }
        wasm.OpI32Store8 { IrOp.I32Store8 }
        wasm.OpI32Store16 { IrOp.I32Store16 }
        wasm.OpI64Store8 { IrOp.I64Store8 }
        wasm.OpI64Store16 { IrOp.I64Store16 }
        _ { IrOp.I64Store32 }
    }
    val := try self.PopVal()
    idx_val := try self.PopVal()
    mem_base := try self.EmitMemAccessPrep(ma.mem_idx, idx_val, ma.mem_offset, ScalarMemAccessBytes(ir_op))
    args: [3]ValId = [mem_base, idx_val, val]
    _ = try self.f.AppendInstFlags(
        self.cur_blk,
        ir_op,
        IrType.Void,
        DefaultFlags(ir_op) | guard_flag,
        args[..],
        u64(ma.mem_offset),
        imm2,
    )
}

// Lowers all `0xFC` prefixed instructions (saturating truncations, bulk memory, and table ops).
Builder.LowerFcOp(mut self, r: mut wasm.BinaryReader): WasmIrError!void {
    sub := r.ReadU32() else e { fail DecodeErr(e) }
    if sub <= wasm.FcI64TruncSatF64U {
        ir_op := match sub {
            0 { IrOp.I32TruncSatF32S }
            1 { IrOp.I32TruncSatF32U }
            2 { IrOp.I32TruncSatF64S }
            3 { IrOp.I32TruncSatF64U }
            4 { IrOp.I64TruncSatF32S }
            5 { IrOp.I64TruncSatF32U }
            6 { IrOp.I64TruncSatF64S }
            _ { IrOp.I64TruncSatF64U }
        }
        out_ty := if sub <= wasm.FcI32TruncSatF64U { IrType.I32 } else { IrType.I64 }
        try self.EmitUnary(ir_op, out_ty)
        return
    }
    if sub == wasm.FcMemoryInit {
        data_idx := r.ReadU32() else e { fail DecodeErr(e) }
        mem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        s := try self.PopVal()
        d := try self.PopVal()
        args: [3]ValId = [d, s, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.MemoryInit, IrType.Void, args[..], u64(data_idx), mem_idx)
        return
    }
    if sub == wasm.FcDataDrop {
        data_idx := r.ReadU32() else e { fail DecodeErr(e) }
        _ = try self.f.AppendInst(self.cur_blk, IrOp.DataDrop, IrType.Void, NoVals, u64(data_idx), 0)
        return
    }
    if sub == wasm.FcMemoryCopy {
        dst_mem := r.ReadU32() else e { fail DecodeErr(e) }
        src_mem := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        s := try self.PopVal()
        d := try self.PopVal()
        args: [3]ValId = [d, s, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.MemoryCopy, IrType.Void, args[..], u64(dst_mem), src_mem)
        return
    }
    if sub == wasm.FcMemoryFill {
        mem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        val := try self.PopVal()
        d := try self.PopVal()
        args: [3]ValId = [d, val, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.MemoryFill, IrType.Void, args[..], u64(mem_idx), 0)
        return
    }
    if sub == wasm.FcTableInit {
        elem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        table_idx := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        s := try self.PopVal()
        d := try self.PopVal()
        args: [3]ValId = [d, s, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.TableInit, IrType.Void, args[..], u64(elem_idx), table_idx)
        return
    }
    if sub == wasm.FcElemDrop {
        elem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        _ = try self.f.AppendInst(self.cur_blk, IrOp.ElemDrop, IrType.Void, NoVals, u64(elem_idx), 0)
        return
    }
    if sub == wasm.FcTableCopy {
        dst_tbl := r.ReadU32() else e { fail DecodeErr(e) }
        src_tbl := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        s := try self.PopVal()
        d := try self.PopVal()
        args: [3]ValId = [d, s, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.TableCopy, IrType.Void, args[..], u64(dst_tbl), src_tbl)
        return
    }
    if sub == wasm.FcTableGrow {
        table_idx := r.ReadU32() else e { fail DecodeErr(e) }
        delta := try self.PopVal()
        init_val := try self.PopVal()
        args: [2]ValId = [init_val, delta]
        id := try self.f.AppendInst(self.cur_blk, IrOp.TableGrow, IrType.I32, args[..], u64(table_idx), 0)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.FcTableSize {
        table_idx := r.ReadU32() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.TableSize, IrType.I32, NoVals, u64(table_idx), 0)
        try self.PushInstResult(id)
        return
    }
    if sub == wasm.FcTableFill {
        table_idx := r.ReadU32() else e { fail DecodeErr(e) }
        n := try self.PopVal()
        val := try self.PopVal()
        dst := try self.PopVal()
        args: [3]ValId = [dst, val, n]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.TableFill, IrType.Void, args[..], u64(table_idx), 0)
        return
    }
    fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "illegal 0xFC sub-opcode")
}

// Lowers all non-structured, non-SIMD scalar Wasm Core 2.0 instructions.
Builder.LowerScalarOp(mut self, m: &wasm.WasmModule, op: u8, r: mut wasm.BinaryReader): WasmIrError!void {
    if op >= wasm.OpCall && op <= wasm.OpReturnCallIndirect {
        try self.LowerCallOp(m, op, r)
        return
    }
    if op == wasm.OpDrop {
        _ = try self.PopVal()
        return
    }
    if op == wasm.OpSelect || op == wasm.OpSelectTyped {
        if op == wasm.OpSelectTyped {
            cnt := r.ReadU32() else e { fail DecodeErr(e) }
            for _ in 0..int(cnt) {
                _ = r.ReadValType(true) else e { fail DecodeErr(e) }
            }
        }
        cond := try self.PopVal()
        false_val := try self.PopVal()
        true_val := try self.PopVal()
        ty := self.f.ValType(true_val)
        args: [3]ValId = [cond, true_val, false_val]
        id := try self.f.AppendInst(self.cur_blk, IrOp.Select, ty, args[..], 0, 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpLocalGet {
        lidx := r.ReadU32() else e { fail DecodeErr(e) }
        li := int(lidx)
        if li >= self.locals.Len() {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "local.get index out of range")
        }
        lv := self.locals[li]
        try self.PushVal(lv)
        return
    }
    if op == wasm.OpLocalSet {
        lidx := r.ReadU32() else e { fail DecodeErr(e) }
        li := int(lidx)
        if li >= self.locals.Len() {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "local.set index out of range")
        }
        v := try self.PopVal()
        self.locals[li] = v
        return
    }
    if op == wasm.OpLocalTee {
        lidx := r.ReadU32() else e { fail DecodeErr(e) }
        li := int(lidx)
        if li >= self.locals.Len() {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "local.tee index out of range")
        }
        v := try self.PopVal()
        self.locals[li] = v
        try self.PushVal(v)
        return
    }
    if op == wasm.OpGlobalGet {
        gidx := r.ReadU32() else e { fail DecodeErr(e) }
        gt := m.GlobalTypeOf(gidx) else {
            fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "global.get index out of range")
        }
        ty := IrType.FromValType(gt.val_type)
        flags: u16 = if !gt.mutable { InstFlagPure | InstFlagReadsGlobal | InstFlagImmGlobal } else { InstFlagReadsGlobal }
        id := try self.f.AppendInstFlags(self.cur_blk, IrOp.GlobalGet, ty, flags, NoVals, u64(gidx), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpGlobalSet {
        gidx := r.ReadU32() else e { fail DecodeErr(e) }
        v := try self.PopVal()
        args: [1]ValId = [v]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.GlobalSet, IrType.Void, args[..], u64(gidx), 0)
        return
    }
    if op == wasm.OpTableGet {
        tidx := r.ReadU32() else e { fail DecodeErr(e) }
        idx := try self.PopVal()
        args: [1]ValId = [idx]
        id := try self.f.AppendInst(self.cur_blk, IrOp.TableGet, IrType.Ref, args[..], u64(tidx), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpTableSet {
        tidx := r.ReadU32() else e { fail DecodeErr(e) }
        val := try self.PopVal()
        idx := try self.PopVal()
        args: [2]ValId = [idx, val]
        _ = try self.f.AppendInst(self.cur_blk, IrOp.TableSet, IrType.Void, args[..], u64(tidx), 0)
        return
    }
    if op >= wasm.OpI32Load && op <= wasm.OpI64Store32 {
        try self.LowerScalarMemOp(m, op, r)
        return
    }
    if op == wasm.OpMemorySize {
        mem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.MemorySize, IrType.I32, NoVals, u64(mem_idx), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpMemoryGrow {
        mem_idx := r.ReadU32() else e { fail DecodeErr(e) }
        delta := try self.PopVal()
        args: [1]ValId = [delta]
        id := try self.f.AppendInst(self.cur_blk, IrOp.MemoryGrow, IrType.I32, args[..], u64(mem_idx), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpI32Const {
        v := r.ReadI32() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstI32, IrType.I32, NoVals, u64(Trunc[u32](v)), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpI64Const {
        v := r.ReadI64() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstI64, IrType.I64, NoVals, Trunc[u64](v), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpF32Const {
        bits := r.ReadF32Bits() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstF32, IrType.F32, NoVals, u64(bits), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpF64Const {
        bits := r.ReadF64Bits() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstF64, IrType.F64, NoVals, bits, 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpRefNull {
        rt := r.ReadRefType() else e { fail DecodeErr(e) }
        kind: u64 = if rt == wasm.RefType.ExternRef { 1 } else { 0 }
        id := try self.f.AppendInst(self.cur_blk, IrOp.ConstRefNull, IrType.Ref, NoVals, kind, 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpRefIsNull {
        try self.EmitUnary(IrOp.RefIsNull, IrType.I32)
        return
    }
    if op == wasm.OpRefFunc {
        fidx := r.ReadU32() else e { fail DecodeErr(e) }
        id := try self.f.AppendInst(self.cur_blk, IrOp.RefFunc, IrType.Ref, NoVals, u64(fidx), 0)
        try self.PushInstResult(id)
        return
    }
    if op == wasm.OpPrefixFc {
        try self.LowerFcOp(r)
        return
    }
    if op >= wasm.OpI32Eqz && op <= wasm.OpI64Extend32S {
        try self.LowerNumericOp(op)
        return
    }
    fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "unknown scalar Wasm opcode")
}

// Lowers scalar numeric comparisons, ALU, bitops, conversions, and sign-extensions (`0x45..0xC4`).
Builder.LowerNumericOp(mut self, op: u8): WasmIrError!void {
    // I32 unary & comparison.
    if op == wasm.OpI32Eqz {
        try self.EmitUnary(IrOp.I32Eqz, IrType.I32)
        return
    }
    if op >= wasm.OpI32Eq && op <= wasm.OpI32GeU {
        ir_op := match op {
            wasm.OpI32Eq { IrOp.I32Eq }
            wasm.OpI32Ne { IrOp.I32Ne }
            wasm.OpI32LtS { IrOp.I32LtS }
            wasm.OpI32LtU { IrOp.I32LtU }
            wasm.OpI32GtS { IrOp.I32GtS }
            wasm.OpI32GtU { IrOp.I32GtU }
            wasm.OpI32LeS { IrOp.I32LeS }
            wasm.OpI32LeU { IrOp.I32LeU }
            wasm.OpI32GeS { IrOp.I32GeS }
            _ { IrOp.I32GeU }
        }
        try self.EmitBinary(ir_op, IrType.I32)
        return
    }
    if op == wasm.OpI64Eqz {
        try self.EmitUnary(IrOp.I64Eqz, IrType.I32)
        return
    }
    if op >= wasm.OpI64Eq && op <= wasm.OpI64GeU {
        ir_op := match op {
            wasm.OpI64Eq { IrOp.I64Eq }
            wasm.OpI64Ne { IrOp.I64Ne }
            wasm.OpI64LtS { IrOp.I64LtS }
            wasm.OpI64LtU { IrOp.I64LtU }
            wasm.OpI64GtS { IrOp.I64GtS }
            wasm.OpI64GtU { IrOp.I64GtU }
            wasm.OpI64LeS { IrOp.I64LeS }
            wasm.OpI64LeU { IrOp.I64LeU }
            wasm.OpI64GeS { IrOp.I64GeS }
            _ { IrOp.I64GeU }
        }
        try self.EmitBinary(ir_op, IrType.I32)
        return
    }
    if op >= wasm.OpF32Eq && op <= wasm.OpF32Ge {
        ir_op := match op {
            wasm.OpF32Eq { IrOp.F32Eq }
            wasm.OpF32Ne { IrOp.F32Ne }
            wasm.OpF32Lt { IrOp.F32Lt }
            wasm.OpF32Gt { IrOp.F32Gt }
            wasm.OpF32Le { IrOp.F32Le }
            _ { IrOp.F32Ge }
        }
        try self.EmitBinary(ir_op, IrType.I32)
        return
    }
    if op >= wasm.OpF64Eq && op <= wasm.OpF64Ge {
        ir_op := match op {
            wasm.OpF64Eq { IrOp.F64Eq }
            wasm.OpF64Ne { IrOp.F64Ne }
            wasm.OpF64Lt { IrOp.F64Lt }
            wasm.OpF64Gt { IrOp.F64Gt }
            wasm.OpF64Le { IrOp.F64Le }
            _ { IrOp.F64Ge }
        }
        try self.EmitBinary(ir_op, IrType.I32)
        return
    }
    // I32 arithmetic / bitops.
    if op >= wasm.OpI32Clz && op <= wasm.OpI32Popcnt {
        ir_op := match op {
            wasm.OpI32Clz { IrOp.I32Clz }
            wasm.OpI32Ctz { IrOp.I32Ctz }
            _ { IrOp.I32Popcnt }
        }
        try self.EmitUnary(ir_op, IrType.I32)
        return
    }
    if op >= wasm.OpI32Add && op <= wasm.OpI32Rotr {
        ir_op := match op {
            wasm.OpI32Add { IrOp.I32Add }
            wasm.OpI32Sub { IrOp.I32Sub }
            wasm.OpI32Mul { IrOp.I32Mul }
            wasm.OpI32DivS { IrOp.I32DivS }
            wasm.OpI32DivU { IrOp.I32DivU }
            wasm.OpI32RemS { IrOp.I32RemS }
            wasm.OpI32RemU { IrOp.I32RemU }
            wasm.OpI32And { IrOp.I32And }
            wasm.OpI32Or { IrOp.I32Or }
            wasm.OpI32Xor { IrOp.I32Xor }
            wasm.OpI32Shl { IrOp.I32Shl }
            wasm.OpI32ShrS { IrOp.I32ShrS }
            wasm.OpI32ShrU { IrOp.I32ShrU }
            wasm.OpI32Rotl { IrOp.I32Rotl }
            _ { IrOp.I32Rotr }
        }
        try self.EmitBinary(ir_op, IrType.I32)
        return
    }
    // I64 arithmetic / bitops.
    if op >= wasm.OpI64Clz && op <= wasm.OpI64Popcnt {
        ir_op := match op {
            wasm.OpI64Clz { IrOp.I64Clz }
            wasm.OpI64Ctz { IrOp.I64Ctz }
            _ { IrOp.I64Popcnt }
        }
        try self.EmitUnary(ir_op, IrType.I64)
        return
    }
    if op >= wasm.OpI64Add && op <= wasm.OpI64Rotr {
        ir_op := match op {
            wasm.OpI64Add { IrOp.I64Add }
            wasm.OpI64Sub { IrOp.I64Sub }
            wasm.OpI64Mul { IrOp.I64Mul }
            wasm.OpI64DivS { IrOp.I64DivS }
            wasm.OpI64DivU { IrOp.I64DivU }
            wasm.OpI64RemS { IrOp.I64RemS }
            wasm.OpI64RemU { IrOp.I64RemU }
            wasm.OpI64And { IrOp.I64And }
            wasm.OpI64Or { IrOp.I64Or }
            wasm.OpI64Xor { IrOp.I64Xor }
            wasm.OpI64Shl { IrOp.I64Shl }
            wasm.OpI64ShrS { IrOp.I64ShrS }
            wasm.OpI64ShrU { IrOp.I64ShrU }
            wasm.OpI64Rotl { IrOp.I64Rotl }
            _ { IrOp.I64Rotr }
        }
        try self.EmitBinary(ir_op, IrType.I64)
        return
    }
    // F32 unary & binary.
    if op >= wasm.OpF32Abs && op <= wasm.OpF32Sqrt {
        ir_op := match op {
            wasm.OpF32Abs { IrOp.F32Abs }
            wasm.OpF32Neg { IrOp.F32Neg }
            wasm.OpF32Ceil { IrOp.F32Ceil }
            wasm.OpF32Floor { IrOp.F32Floor }
            wasm.OpF32Trunc { IrOp.F32Trunc }
            wasm.OpF32Nearest { IrOp.F32Nearest }
            _ { IrOp.F32Sqrt }
        }
        try self.EmitUnary(ir_op, IrType.F32)
        return
    }
    if op >= wasm.OpF32Add && op <= wasm.OpF32Copysign {
        ir_op := match op {
            wasm.OpF32Add { IrOp.F32Add }
            wasm.OpF32Sub { IrOp.F32Sub }
            wasm.OpF32Mul { IrOp.F32Mul }
            wasm.OpF32Div { IrOp.F32Div }
            wasm.OpF32Min { IrOp.F32Min }
            wasm.OpF32Max { IrOp.F32Max }
            _ { IrOp.F32Copysign }
        }
        try self.EmitBinary(ir_op, IrType.F32)
        return
    }
    // F64 unary & binary.
    if op >= wasm.OpF64Abs && op <= wasm.OpF64Sqrt {
        ir_op := match op {
            wasm.OpF64Abs { IrOp.F64Abs }
            wasm.OpF64Neg { IrOp.F64Neg }
            wasm.OpF64Ceil { IrOp.F64Ceil }
            wasm.OpF64Floor { IrOp.F64Floor }
            wasm.OpF64Trunc { IrOp.F64Trunc }
            wasm.OpF64Nearest { IrOp.F64Nearest }
            _ { IrOp.F64Sqrt }
        }
        try self.EmitUnary(ir_op, IrType.F64)
        return
    }
    if op >= wasm.OpF64Add && op <= wasm.OpF64Copysign {
        ir_op := match op {
            wasm.OpF64Add { IrOp.F64Add }
            wasm.OpF64Sub { IrOp.F64Sub }
            wasm.OpF64Mul { IrOp.F64Mul }
            wasm.OpF64Div { IrOp.F64Div }
            wasm.OpF64Min { IrOp.F64Min }
            wasm.OpF64Max { IrOp.F64Max }
            _ { IrOp.F64Copysign }
        }
        try self.EmitBinary(ir_op, IrType.F64)
        return
    }
    // Conversions, reinterpretations & sign-extensions (`0xA7..0xC4`).
    conv := match op {
        wasm.OpI32WrapI64 { (op: IrOp.I32WrapI64, ty: IrType.I32) }
        wasm.OpI32TruncF32S { (op: IrOp.I32TruncF32S, ty: IrType.I32) }
        wasm.OpI32TruncF32U { (op: IrOp.I32TruncF32U, ty: IrType.I32) }
        wasm.OpI32TruncF64S { (op: IrOp.I32TruncF64S, ty: IrType.I32) }
        wasm.OpI32TruncF64U { (op: IrOp.I32TruncF64U, ty: IrType.I32) }
        wasm.OpI64ExtendI32S { (op: IrOp.I64ExtendI32S, ty: IrType.I64) }
        wasm.OpI64ExtendI32U { (op: IrOp.I64ExtendI32U, ty: IrType.I64) }
        wasm.OpI64TruncF32S { (op: IrOp.I64TruncF32S, ty: IrType.I64) }
        wasm.OpI64TruncF32U { (op: IrOp.I64TruncF32U, ty: IrType.I64) }
        wasm.OpI64TruncF64S { (op: IrOp.I64TruncF64S, ty: IrType.I64) }
        wasm.OpI64TruncF64U { (op: IrOp.I64TruncF64U, ty: IrType.I64) }
        wasm.OpF32ConvertI32S { (op: IrOp.F32ConvertI32S, ty: IrType.F32) }
        wasm.OpF32ConvertI32U { (op: IrOp.F32ConvertI32U, ty: IrType.F32) }
        wasm.OpF32ConvertI64S { (op: IrOp.F32ConvertI64S, ty: IrType.F32) }
        wasm.OpF32ConvertI64U { (op: IrOp.F32ConvertI64U, ty: IrType.F32) }
        wasm.OpF32DemoteF64 { (op: IrOp.F32DemoteF64, ty: IrType.F32) }
        wasm.OpF64ConvertI32S { (op: IrOp.F64ConvertI32S, ty: IrType.F64) }
        wasm.OpF64ConvertI32U { (op: IrOp.F64ConvertI32U, ty: IrType.F64) }
        wasm.OpF64ConvertI64S { (op: IrOp.F64ConvertI64S, ty: IrType.F64) }
        wasm.OpF64ConvertI64U { (op: IrOp.F64ConvertI64U, ty: IrType.F64) }
        wasm.OpF64PromoteF32 { (op: IrOp.F64PromoteF32, ty: IrType.F64) }
        wasm.OpI32ReinterpretF32 { (op: IrOp.I32ReinterpretF32, ty: IrType.I32) }
        wasm.OpI64ReinterpretF64 { (op: IrOp.I64ReinterpretF64, ty: IrType.I64) }
        wasm.OpF32ReinterpretI32 { (op: IrOp.F32ReinterpretI32, ty: IrType.F32) }
        wasm.OpF64ReinterpretI64 { (op: IrOp.F64ReinterpretI64, ty: IrType.F64) }
        wasm.OpI32Extend8S { (op: IrOp.I32Extend8S, ty: IrType.I32) }
        wasm.OpI32Extend16S { (op: IrOp.I32Extend16S, ty: IrType.I32) }
        wasm.OpI64Extend8S { (op: IrOp.I64Extend8S, ty: IrType.I64) }
        wasm.OpI64Extend16S { (op: IrOp.I64Extend16S, ty: IrType.I64) }
        _ { (op: IrOp.I64Extend32S, ty: IrType.I64) }
    }
    try self.EmitUnary(conv.op, conv.ty)
}
