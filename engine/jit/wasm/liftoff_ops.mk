// Tier 1 `Glint-Wasm` scalar integer (`i32`/`i64`), variable (`local`, `global`),
// parametric (`select`), reference (`ref.null`, `ref.is_null`, `ref.func`), and `0xFC` dispatch.

import masm_x64
import oct_front.wasm
import oct_platform.cpu

// --- Locals, Globals, References & Select ---

Liftoff.EmitLocalSet(mut self, idx: u32, is_tee: bool): WasmCompileError!void {
    if Cast[int](idx) >= self.local_types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "local.set/tee index out of bounds")
    }
    vt := self.local_types[Cast[int](idx)]
    dst := MemOff(RegFp, self.local_offs[Cast[int](idx)])
    // Materialize value FIRST (in case top of stack IS `VLoc.Local(idx)`!), then flush aliases, then store!
    if IsXmmValType(vt) {
        val := try self.PopToXmmRead()
        self.FlushLocalAliases(idx)
        self.StoreXmmToMem(vt, dst, val)
        if is_tee {
            try self.PushXmm(vt, val)
        }
    } else {
        val := try self.PopToGprRead()
        self.FlushLocalAliases(idx)
        self.StoreGprToMem(vt, dst, val)
        if is_tee {
            try self.PushGpr(vt, val)
        }
    }
}

Liftoff.EmitGlobalGet(mut self, idx: u32): WasmCompileError!void {
    gt := self.m.GlobalTypeOf(idx) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "global.get index out of bounds") }
    off := Trunc[i32](idx) * 8
    // `r11 = globals_ptr[idx]` (pointer to 16-byte global slot `{lo, hi}`).
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
    if IsXmmValType(gt.val_type) {
        dst := self.AllocXmm()
        match gt.val_type {
            .F32 { self.code.enc.SseLoad(masm_x64.VecMove.Movss, dst, masm_x64.Mem.At(RegScratch)) }
            .F64 { self.code.enc.SseLoad(masm_x64.VecMove.Movsd, dst, masm_x64.Mem.At(RegScratch)) }
            _ { self.code.enc.SseLoad(masm_x64.VecMove.Movdqu, dst, masm_x64.Mem.At(RegScratch)) }
        }
        try self.PushXmm(gt.val_type, dst)
    } else {
        dst := self.AllocGpr()
        w := if gt.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
        self.code.enc.MovRM(w, dst, masm_x64.Mem.At(RegScratch))
        try self.PushGpr(gt.val_type, dst)
    }
}

Liftoff.EmitGlobalSet(mut self, idx: u32): WasmCompileError!void {
    gt := self.m.GlobalTypeOf(idx) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "global.set index out of bounds") }
    off := Trunc[i32](idx) * 8
    if IsXmmValType(gt.val_type) {
        val := try self.PopToXmmRead()
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
        match gt.val_type {
            .F32 { self.code.enc.SseStore(masm_x64.VecMove.Movss, masm_x64.Mem.At(RegScratch), val) }
            .F64 { self.code.enc.SseStore(masm_x64.VecMove.Movsd, masm_x64.Mem.At(RegScratch), val) }
            _ { self.code.enc.SseStore(masm_x64.VecMove.Movdqu, masm_x64.Mem.At(RegScratch), val) }
        }
    } else {
        val := try self.PopToGprRead()
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
        w := if gt.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
        self.code.enc.MovMR(w, masm_x64.Mem.At(RegScratch), val)
    }
}

Liftoff.EmitRefNull(mut self, rt: wasm.RefType): WasmCompileError!void {
    // Null reference representation is `0` (64-bit word).
    dst := self.AllocGpr()
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    try self.PushGpr(rt.ToValType(), dst)
}

Liftoff.EmitRefIsNull(mut self): WasmCompileError!void {
    r := try self.PopToGprMut()
    self.code.enc.TestRR(masm_x64.Width.W64, r, r)
    self.code.enc.SetccR(masm_x64.Cond.E, r)
    self.code.enc.MovzxRR(masm_x64.Width.W32, r, masm_x64.Width.W8, r)
    try self.PushGpr(wasm.ValType.I32, r)
}

Liftoff.EmitRefFunc(mut self, func_idx: u32): WasmCompileError!void {
    self.SpillAll()
    self.EmitHelperCall2Imm(OffHelperRefFunc, Cast[i64](func_idx))
    // Helper returns `funcref` handle in `rax`.
    try self.PushGpr(wasm.ValType.FuncRef, masm_x64.Gpr.Rax)
}

Liftoff.EmitSelect(mut self): WasmCompileError!void {
    cond := try self.PopToGprRead()
    if self.vstack.Len() < 2 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "select operand underflow")
    }
    vt := self.vstack[self.vstack.Len() - 1].val_type
    if IsXmmValType(vt) {
        val2 := try self.PopToXmmRead()
        val1 := try self.PopToXmmMut()
        done := self.code.enc.NewLabel()
        self.code.enc.TestRR(masm_x64.Width.W32, cond, cond)
        self.code.enc.Jcc(masm_x64.Cond.Ne, done)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, val1, val2)
        self.code.enc.Bind(done)
        try self.PushXmm(vt, val1)
    } else {
        val2 := try self.PopToGprRead()
        val1 := try self.PopToGprMut()
        w := if vt == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
        self.code.enc.TestRR(masm_x64.Width.W32, cond, cond)
        self.code.enc.CmovRR(masm_x64.Cond.E, w, val1, val2)
        try self.PushGpr(vt, val1)
    }
}

// --- 0xFC Prefixed Instructions (Saturating Truncs, Bulk Memory, Tables) ---

Liftoff.EmitPrefixFc(mut self, r: mut wasm.BinaryReader, sub: u32): WasmCompileError!void {
    match sub {
        wasm.FcI32TruncSatF32S { try self.EmitTruncSatF32ToI32(true) }
        wasm.FcI32TruncSatF32U { try self.EmitTruncSatF32ToI32(false) }
        wasm.FcI32TruncSatF64S { try self.EmitTruncSatF64ToI32(true) }
        wasm.FcI32TruncSatF64U { try self.EmitTruncSatF64ToI32(false) }
        wasm.FcI64TruncSatF32S { try self.EmitTruncSatF32ToI64(true) }
        wasm.FcI64TruncSatF32U { try self.EmitTruncSatF32ToI64(false) }
        wasm.FcI64TruncSatF64S { try self.EmitTruncSatF64ToI64(true) }
        wasm.FcI64TruncSatF64U { try self.EmitTruncSatF64ToI64(false) }
        wasm.FcMemoryInit { try self.EmitMemoryInit(r) }
        wasm.FcDataDrop { try self.EmitDataDrop(r) }
        wasm.FcMemoryCopy { try self.EmitMemoryCopy(r) }
        wasm.FcMemoryFill { try self.EmitMemoryFill(r) }
        wasm.FcTableInit { try self.EmitTableInit(r) }
        wasm.FcElemDrop { try self.EmitElemDrop(r) }
        wasm.FcTableCopy { try self.EmitTableCopy(r) }
        wasm.FcTableGrow { try self.EmitTableGrow(r) }
        wasm.FcTableSize { try self.EmitTableSize(r) }
        wasm.FcTableFill { try self.EmitTableFill(r) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown 0xFC sub-opcode") }
    }
}

// --- Scalar Numeric Dispatch (0x45..0xC4) ---

Liftoff.EmitScalarNumericOp(mut self, op: u8): WasmCompileError!void {
    match op {
        // i32 comparisons (0x45..0x4F)
        wasm.OpI32Eqz { try self.EmitIntEqz(masm_x64.Width.W32) }
        wasm.OpI32Eq { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.E) }
        wasm.OpI32Ne { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.Ne) }
        wasm.OpI32LtS { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.L) }
        wasm.OpI32LtU { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.B) }
        wasm.OpI32GtS { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.G) }
        wasm.OpI32GtU { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.A) }
        wasm.OpI32LeS { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.Le) }
        wasm.OpI32LeU { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.Be) }
        wasm.OpI32GeS { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.Ge) }
        wasm.OpI32GeU { try self.EmitIntCmp(masm_x64.Width.W32, masm_x64.Cond.Ae) }

        // i64 comparisons (0x50..0x5A)
        wasm.OpI64Eqz { try self.EmitIntEqz(masm_x64.Width.W64) }
        wasm.OpI64Eq { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.E) }
        wasm.OpI64Ne { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.Ne) }
        wasm.OpI64LtS { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.L) }
        wasm.OpI64LtU { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.B) }
        wasm.OpI64GtS { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.G) }
        wasm.OpI64GtU { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.A) }
        wasm.OpI64LeS { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.Le) }
        wasm.OpI64LeU { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.Be) }
        wasm.OpI64GeS { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.Ge) }
        wasm.OpI64GeU { try self.EmitIntCmp(masm_x64.Width.W64, masm_x64.Cond.Ae) }

        // f32 & f64 comparisons (0x5B..0x66)
        wasm.OpF32Eq | wasm.OpF32Ne | wasm.OpF32Lt | wasm.OpF32Gt | wasm.OpF32Le | wasm.OpF32Ge |
            wasm.OpF64Eq | wasm.OpF64Ne | wasm.OpF64Lt | wasm.OpF64Gt | wasm.OpF64Le | wasm.OpF64Ge {
            try self.EmitFpCmp(op)
        }

        // i32 arithmetic (0x67..0x78)
        wasm.OpI32Clz { try self.EmitIntClz(masm_x64.Width.W32) }
        wasm.OpI32Ctz { try self.EmitIntCtz(masm_x64.Width.W32) }
        wasm.OpI32Popcnt { try self.EmitIntPopcnt(masm_x64.Width.W32) }
        wasm.OpI32Add { try self.EmitIntAlu(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.AluOp.Add) }
        wasm.OpI32Sub { try self.EmitIntAlu(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.AluOp.Sub) }
        wasm.OpI32Mul { try self.EmitIntMul(wasm.ValType.I32, masm_x64.Width.W32) }
        wasm.OpI32DivS { try self.EmitIntDivRem(wasm.ValType.I32, masm_x64.Width.W32, true, false) }
        wasm.OpI32DivU { try self.EmitIntDivRem(wasm.ValType.I32, masm_x64.Width.W32, false, false) }
        wasm.OpI32RemS { try self.EmitIntDivRem(wasm.ValType.I32, masm_x64.Width.W32, true, true) }
        wasm.OpI32RemU { try self.EmitIntDivRem(wasm.ValType.I32, masm_x64.Width.W32, false, true) }
        wasm.OpI32And { try self.EmitIntAlu(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.AluOp.And) }
        wasm.OpI32Or { try self.EmitIntAlu(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.AluOp.Or) }
        wasm.OpI32Xor { try self.EmitIntAlu(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.AluOp.Xor) }
        wasm.OpI32Shl { try self.EmitIntShift(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.ShiftOp.Shl) }
        wasm.OpI32ShrS { try self.EmitIntShift(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.ShiftOp.Sar) }
        wasm.OpI32ShrU { try self.EmitIntShift(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.ShiftOp.Shr) }
        wasm.OpI32Rotl { try self.EmitIntShift(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.ShiftOp.Rol) }
        wasm.OpI32Rotr { try self.EmitIntShift(wasm.ValType.I32, masm_x64.Width.W32, masm_x64.ShiftOp.Ror) }

        // i64 arithmetic (0x79..0x8A)
        wasm.OpI64Clz { try self.EmitIntClz(masm_x64.Width.W64) }
        wasm.OpI64Ctz { try self.EmitIntCtz(masm_x64.Width.W64) }
        wasm.OpI64Popcnt { try self.EmitIntPopcnt(masm_x64.Width.W64) }
        wasm.OpI64Add { try self.EmitIntAlu(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.AluOp.Add) }
        wasm.OpI64Sub { try self.EmitIntAlu(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.AluOp.Sub) }
        wasm.OpI64Mul { try self.EmitIntMul(wasm.ValType.I64, masm_x64.Width.W64) }
        wasm.OpI64DivS { try self.EmitIntDivRem(wasm.ValType.I64, masm_x64.Width.W64, true, false) }
        wasm.OpI64DivU { try self.EmitIntDivRem(wasm.ValType.I64, masm_x64.Width.W64, false, false) }
        wasm.OpI64RemS { try self.EmitIntDivRem(wasm.ValType.I64, masm_x64.Width.W64, true, true) }
        wasm.OpI64RemU { try self.EmitIntDivRem(wasm.ValType.I64, masm_x64.Width.W64, false, true) }
        wasm.OpI64And { try self.EmitIntAlu(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.AluOp.And) }
        wasm.OpI64Or { try self.EmitIntAlu(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.AluOp.Or) }
        wasm.OpI64Xor { try self.EmitIntAlu(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.AluOp.Xor) }
        wasm.OpI64Shl { try self.EmitIntShift(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.ShiftOp.Shl) }
        wasm.OpI64ShrS { try self.EmitIntShift(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.ShiftOp.Sar) }
        wasm.OpI64ShrU { try self.EmitIntShift(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.ShiftOp.Shr) }
        wasm.OpI64Rotl { try self.EmitIntShift(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.ShiftOp.Rol) }
        wasm.OpI64Rotr { try self.EmitIntShift(wasm.ValType.I64, masm_x64.Width.W64, masm_x64.ShiftOp.Ror) }

        // Integer wrap / extend / sign-extension (0xA7, 0xAC, 0xAD, 0xC0..0xC4)
        wasm.OpI32WrapI64 {
            r := try self.PopToGprMut()
            self.code.enc.MovRR(masm_x64.Width.W32, r, r)
            try self.PushGpr(wasm.ValType.I32, r)
        }
        wasm.OpI64ExtendI32S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxdRR(r, r)
            try self.PushGpr(wasm.ValType.I64, r)
        }
        wasm.OpI64ExtendI32U {
            r := try self.PopToGprMut()
            self.code.enc.MovRR(masm_x64.Width.W32, r, r)
            try self.PushGpr(wasm.ValType.I64, r)
        }
        wasm.OpI32Extend8S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxRR(masm_x64.Width.W32, r, masm_x64.Width.W8, r)
            try self.PushGpr(wasm.ValType.I32, r)
        }
        wasm.OpI32Extend16S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxRR(masm_x64.Width.W32, r, masm_x64.Width.W16, r)
            try self.PushGpr(wasm.ValType.I32, r)
        }
        wasm.OpI64Extend8S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxRR(masm_x64.Width.W64, r, masm_x64.Width.W8, r)
            try self.PushGpr(wasm.ValType.I64, r)
        }
        wasm.OpI64Extend16S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxRR(masm_x64.Width.W64, r, masm_x64.Width.W16, r)
            try self.PushGpr(wasm.ValType.I64, r)
        }
        wasm.OpI64Extend32S {
            r := try self.PopToGprMut()
            self.code.enc.MovsxdRR(r, r)
            try self.PushGpr(wasm.ValType.I64, r)
        }

        // Floating-point arithmetic & conversions (0x8B..0xBF excluding int wrap/extend above)
        _ {
            try self.EmitFpOp(op)
        }
    }
}

// --- Integer ALU, Comparisons, Bit Counts, Div/Rem & Shifts ---

Liftoff.EmitIntEqz(mut self, w: masm_x64.Width): WasmCompileError!void {
    r := try self.PopToGprMut()
    self.code.enc.TestRR(w, r, r)
    self.code.enc.SetccR(masm_x64.Cond.E, r)
    self.code.enc.MovzxRR(masm_x64.Width.W32, r, masm_x64.Width.W8, r)
    try self.PushGpr(wasm.ValType.I32, r)
}

Liftoff.EmitIntCmp(mut self, w: masm_x64.Width, cc: masm_x64.Cond): WasmCompileError!void {
    // Immediate RHS fast path when RHS is an i32 constant or sign-extended i32 i64 constant.
    rhs_top := self.vstack[self.vstack.Len() - 1]
    if w == masm_x64.Width.W32 && rhs_top.kind == VLocKind.I32Const {
        _ = try self.PopRaw()
        lhs := try self.PopToGprMut()
        self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, lhs, Trunc[i32](rhs_top.imm))
        self.code.enc.SetccR(cc, lhs)
        self.code.enc.MovzxRR(masm_x64.Width.W32, lhs, masm_x64.Width.W8, lhs)
        try self.PushGpr(wasm.ValType.I32, lhs)
        return
    }
    rhs := try self.PopToGprRead()
    lhs := try self.PopToGprMut()
    self.code.enc.AluRR(masm_x64.AluOp.Cmp, w, lhs, rhs)
    self.code.enc.SetccR(cc, lhs)
    self.code.enc.MovzxRR(masm_x64.Width.W32, lhs, masm_x64.Width.W8, lhs)
    try self.PushGpr(wasm.ValType.I32, lhs)
}

Liftoff.EmitIntAlu(mut self, vt: wasm.ValType, w: masm_x64.Width, op: masm_x64.AluOp): WasmCompileError!void {
    rhs_top := self.vstack[self.vstack.Len() - 1]
    if w == masm_x64.Width.W32 && rhs_top.kind == VLocKind.I32Const {
        _ = try self.PopRaw()
        lhs := try self.PopToGprMut()
        self.code.enc.AluRI(op, masm_x64.Width.W32, lhs, Trunc[i32](rhs_top.imm))
        try self.PushGpr(vt, lhs)
        return
    }
    if w == masm_x64.Width.W64 && rhs_top.kind == VLocKind.I64Const && rhs_top.imm >= -0x8000_0000 && rhs_top.imm <= 0x7FFF_FFFF {
        _ = try self.PopRaw()
        lhs := try self.PopToGprMut()
        self.code.enc.AluRI(op, masm_x64.Width.W64, lhs, Trunc[i32](rhs_top.imm))
        try self.PushGpr(vt, lhs)
        return
    }
    rhs := try self.PopToGprRead()
    lhs := try self.PopToGprMut()
    self.code.enc.AluRR(op, w, lhs, rhs)
    try self.PushGpr(vt, lhs)
}

Liftoff.EmitIntMul(mut self, vt: wasm.ValType, w: masm_x64.Width): WasmCompileError!void {
    rhs_top := self.vstack[self.vstack.Len() - 1]
    if w == masm_x64.Width.W32 && rhs_top.kind == VLocKind.I32Const {
        _ = try self.PopRaw()
        lhs := try self.PopToGprMut()
        self.code.enc.ImulRRI(masm_x64.Width.W32, lhs, lhs, Trunc[i32](rhs_top.imm))
        try self.PushGpr(vt, lhs)
        return
    }
    rhs := try self.PopToGprRead()
    lhs := try self.PopToGprMut()
    self.code.enc.ImulRR(w, lhs, rhs)
    try self.PushGpr(vt, lhs)
}

Liftoff.EmitIntShift(mut self, vt: wasm.ValType, w: masm_x64.Width, op: masm_x64.ShiftOp): WasmCompileError!void {
    mask: u8 = if w == masm_x64.Width.W32 { 31 } else { 63 }
    rhs_top := self.vstack[self.vstack.Len() - 1]
    if rhs_top.kind == VLocKind.I32Const || rhs_top.kind == VLocKind.I64Const {
        _ = try self.PopRaw()
        lhs := try self.PopToGprMut()
        cnt := Trunc[u8](rhs_top.imm) & mask
        if cnt != 0 {
            self.code.enc.ShiftRI(op, w, lhs, cnt)
        }
        try self.PushGpr(vt, lhs)
        return
    }
    // BMI2 non-destructive shift when available (`shlx`/`sarx`/`shrx` do not require `rcx`).
    if self.opts.features.Has(cpu.Feature.Bmi2) && (op == masm_x64.ShiftOp.Shl || op == masm_x64.ShiftOp.Shr || op == masm_x64.ShiftOp.Sar) {
        rhs := try self.PopToGprRead()
        lhs := try self.PopToGprMut()
        sx := match op {
            .Shl { masm_x64.ShiftX.Shlx }
            .Sar { masm_x64.ShiftX.Sarx }
            _ { masm_x64.ShiftX.Shrx }
        }
        self.code.enc.ShiftXRRR(sx, w, lhs, lhs, rhs)
        try self.PushGpr(vt, lhs)
        return
    }
    // Baseline x86 variable shift: count in `cl`.
    try self.PopToFixedGpr(masm_x64.Gpr.Rcx)
    lhs := try self.PopToGprMut()
    self.code.enc.ShiftRCl(op, w, lhs)
    try self.PushGpr(vt, lhs)
}

Liftoff.EmitIntDivRem(mut self, vt: wasm.ValType, w: masm_x64.Width, signed: bool, is_rem: bool): WasmCompileError!void {
    // Pop divisor into a non-rax/non-rdx register (`r11` scratch is ideal because `div`/`idiv r11` never conflicts!).
    div_r := try self.PopToGprRead()
    self.code.enc.MovRR(w, RegScratch, div_r)
    self.ClearPins()
    // Reserve `rdx` (implicit high dividend / remainder) and load dividend into `rax`.
    self.ReserveFixedGpr(masm_x64.Gpr.Rdx)
    try self.PopToFixedGpr(masm_x64.Gpr.Rax)

    // 1. Check divisor == 0 -> `TrapIntDivByZero`.
    self.code.enc.TestRR(w, RegScratch, RegScratch)
    self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIntDivByZero))

    done := self.code.enc.NewLabel()
    if signed {
        // 2. Check divisor == -1 (`INT_MIN / -1` traps `TrapIntOverflow`; `x % -1` returns 0 without trapping!).
        not_neg1 := self.code.enc.NewLabel()
        self.code.enc.AluRI(masm_x64.AluOp.Cmp, w, RegScratch, -1)
        self.code.enc.Jcc(masm_x64.Cond.Ne, not_neg1)
        if is_rem {
            // Wasm spec: `rem_s(x, -1) == 0` for all `x` including `INT_MIN` (never traps!).
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
            self.code.enc.Jmp(done)
        } else {
            // Check `rax == INT_MIN`: `neg rax` overflows (OF=1) iff `rax == INT_MIN`, or compare directly!
            if w == masm_x64.Width.W32 {
                self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, -0x7FFF_FFFF - 1)
            } else {
                // `rdx = 0x8000_0000_0000_0000` (safe since `rdx` is reserved and clobbered by `cqo` below!).
                self.code.enc.MovImm64(masm_x64.Gpr.Rdx, Trunc[i64](F64SignBit))
                self.code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx)
            }
            self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIntOverflow))
        }
        self.code.enc.Bind(not_neg1)
        if w == masm_x64.Width.W32 {
            self.code.enc.Cdq()
        } else {
            self.code.enc.Cqo()
        }
        self.code.enc.UnaryR(masm_x64.UnOp.Idiv, w, RegScratch)
    } else {
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
        self.code.enc.UnaryR(masm_x64.UnOp.Div, w, RegScratch)
    }
    self.code.enc.Bind(done)
    res := if is_rem { masm_x64.Gpr.Rdx } else { masm_x64.Gpr.Rax }
    try self.PushGpr(vt, res)
}

Liftoff.EmitIntClz(mut self, w: masm_x64.Width): WasmCompileError!void {
    vt := if w == masm_x64.Width.W32 { wasm.ValType.I32 } else { wasm.ValType.I64 }
    src := try self.PopToGprRead()
    dst := self.AllocGpr()
    if self.opts.features.Has(cpu.Feature.Lzcnt) {
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Lzcnt, w, dst, src)
    } else {
        is_zero := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.TestRR(w, src, src)
        self.code.enc.Jcc(masm_x64.Cond.E, is_zero)
        self.code.enc.ScanRR(masm_x64.ScanOp.Bsr, w, dst, src)
        xor_mask: i32 = if w == masm_x64.Width.W32 { 31 } else { 63 }
        self.code.enc.AluRI(masm_x64.AluOp.Xor, w, dst, xor_mask)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(is_zero)
        zero_val: i32 = if w == masm_x64.Width.W32 { 32 } else { 64 }
        self.code.enc.MovRI(masm_x64.Width.W32, dst, zero_val)
        self.code.enc.Bind(done)
    }
    try self.PushGpr(vt, dst)
}

Liftoff.EmitIntCtz(mut self, w: masm_x64.Width): WasmCompileError!void {
    vt := if w == masm_x64.Width.W32 { wasm.ValType.I32 } else { wasm.ValType.I64 }
    src := try self.PopToGprRead()
    dst := self.AllocGpr()
    if self.opts.features.Has(cpu.Feature.Bmi1) {
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Tzcnt, w, dst, src)
    } else {
        is_zero := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.TestRR(w, src, src)
        self.code.enc.Jcc(masm_x64.Cond.E, is_zero)
        self.code.enc.ScanRR(masm_x64.ScanOp.Bsf, w, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(is_zero)
        zero_val: i32 = if w == masm_x64.Width.W32 { 32 } else { 64 }
        self.code.enc.MovRI(masm_x64.Width.W32, dst, zero_val)
        self.code.enc.Bind(done)
    }
    try self.PushGpr(vt, dst)
}

Liftoff.EmitIntPopcnt(mut self, w: masm_x64.Width): WasmCompileError!void {
    vt := if w == masm_x64.Width.W32 { wasm.ValType.I32 } else { wasm.ValType.I64 }
    if self.opts.features.Has(cpu.Feature.Popcnt) {
        src := try self.PopToGprRead()
        dst := self.AllocGpr()
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Popcnt, w, dst, src)
        try self.PushGpr(vt, dst)
        return
    }
    // Baseline x86-64 branchless SWAR popcnt (exact for all 32-bit and 64-bit inputs).
    x := try self.PopToGprMut()
    tmp := self.AllocGpr()
    self.PinGpr(tmp)
    if w == masm_x64.Width.W32 {
        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 1)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 0x5555_5555)
        self.code.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W32, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 2)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 0x3333_3333)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, x, 0x3333_3333)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 4)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, x, RegScratch)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, x, 0x0F0F_0F0F)
        self.code.enc.ImulRRI(masm_x64.Width.W32, x, x, 0x0101_0101)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, x, 24)
    } else {
        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 1)
        self.code.enc.MovImm64(tmp, 0x5555_5555_5555_5555)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W64, RegScratch, tmp)
        self.code.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 2)
        self.code.enc.MovImm64(tmp, 0x3333_3333_3333_3333)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W64, RegScratch, tmp)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W64, x, tmp)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 4)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, x, RegScratch)
        self.code.enc.MovImm64(tmp, 0x0F0F_0F0F_0F0F_0F0F)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W64, x, tmp)
        self.code.enc.MovImm64(tmp, 0x0101_0101_0101_0101)
        self.code.enc.ImulRR(masm_x64.Width.W64, x, tmp)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, x, 56)
    }
    try self.PushGpr(vt, x)
}
