// Single-pass WebAssembly Core 2.0 + Tail-Call + Extended-Const + SIMD128 validator (Section 3 & Appendix A.3).
// Enforces exact polymorphic unreachable stack typing, multi-value blocks, `br_table` narrowing,
// module limits, duplicate export rejection, constant expressions, declared `ref.func` set, and DoS caps.

// Operand type entry on the validation stack (`Unknown` is the polymorphic bottom type).
enum StackVal {
    Known(t: ValType)
    Unknown
}

// Structured control frame tracked during single-pass validation (Appendix A.3).
// Plain (zero loans): stores `BlockType` directly and resolves slices on demand from immutable `&WasmModule`.
struct CtrlFrame {
    opcode: u8
    block_type: BlockType
    height: int
    unreachable: bool
}

// Resolves a control frame's `(start_types, end_types)` from `m`.
// For the function root frame (`opcode == 0x00`), start_types is empty and end_types is the function's results.
CtrlFrameSig(m: &WasmModule, f: CtrlFrame): (params: []ValType, results: []ValType) from m {
    sig := m.BlockSig(f.block_type) else {
        return (params: m.single_val_types[0..0], results: m.single_val_types[0..0])
    }
    if f.opcode == 0x00 {
        return (params: m.single_val_types[0..0], results: sig.results)
    }
    return sig
}

// Returns the branch label types of a control frame (`start_types` for `loop`, `end_types` otherwise).
CtrlFrameLabelTypes(m: &WasmModule, f: CtrlFrame): []ValType from m {
    sig := CtrlFrameSig(m, f)
    if f.opcode == OpLoop {
        return sig.params
    }
    return sig.results
}

// Compares two `ValType` slices for exact length and element equality.
ValTypesEqual(a: []ValType, b: []ValType): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

// Dual operand + control stack for Appendix A.3 single-pass function validation.
struct ValStack {
    vals: List[StackVal]
    ctrls: List[CtrlFrame]
}

// Creates a fresh `ValStack` backed by scratch arena `scratch`.
ValStack.New(scratch: &Arena): ValStack from scratch {
    return ValStack(
        vals: List[StackVal].New(scratch),
        ctrls: List[CtrlFrame].New(scratch),
    )
}

// Pushes a `StackVal` onto the operand stack, enforcing the DoS stack cap.
ValStack.PushVal(mut self, v: StackVal, off: u32): WasmError!void {
    if self.vals.Len() >= MaxValStackDepth {
        fail WasmValidateError(offset: off, message: "operand stack overflow")
    }
    try self.vals.Push(v)
}

// Pushes a concrete `ValType` onto the operand stack.
ValStack.PushValType(mut self, t: ValType, off: u32): WasmError!void {
    try self.PushVal(StackVal.Known(t: t), off)
}

// Pushes a slice of `ValType`s in forward order (`ts[0]` deepest, `ts[k-1]` on top).
ValStack.PushValTypes(mut self, ts: []ValType, off: u32): WasmError!void {
    for t in ts {
        try self.PushVal(StackVal.Known(t: t), off)
    }
}

// Pops one operand from the current control frame, respecting polymorphic unreachable height.
ValStack.PopVal(mut self, off: u32): WasmValidateError!StackVal {
    if self.ctrls.Len() == 0 {
        fail WasmValidateError(offset: off, message: "type mismatch: empty control stack")
    }
    top := self.ctrls[self.ctrls.Len() - 1]
    if self.vals.Len() == top.height {
        if top.unreachable {
            return StackVal.Unknown
        }
        fail WasmValidateError(offset: off, message: "type mismatch: operand stack underflow")
    }
    v := self.vals.Pop() else {
        fail WasmValidateError(offset: off, message: "type mismatch: operand stack underflow")
    }
    return v
}

// Pops one operand and verifies it matches `expect` (or is polymorphic `Unknown`).
ValStack.PopValExpect(mut self, expect: ValType, off: u32): WasmValidateError!void {
    actual := try self.PopVal(off)
    match actual {
        .Unknown {}
        .Known(t) {
            if t != expect {
                fail WasmValidateError(offset: off, message: "type mismatch")
            }
        }
    }
}

// Pops a slice of expected `ValType`s in reverse order (`ts[k-1]` popped first from top of stack).
ValStack.PopValTypes(mut self, ts: []ValType, off: u32): WasmValidateError!void {
    var i := ts.Len()
    for i > 0 {
        i -= 1
        try self.PopValExpect(ts[i], off)
    }
}

// Pushes a new structured control frame and pushes its `start_types` onto the operand stack.
ValStack.PushCtrl(mut self, m: &WasmModule, opcode: u8, bt: BlockType, off: u32): WasmError!void {
    if self.ctrls.Len() >= MaxNestingDepth {
        fail WasmValidateError(offset: off, message: "control nesting too deep")
    }
    h := self.vals.Len()
    frame := CtrlFrame(
        opcode: opcode,
        block_type: bt,
        height: h,
        unreachable: false,
    )
    try self.ctrls.Push(frame)
    sig := CtrlFrameSig(m, frame)
    try self.PushValTypes(sig.params, off)
}

// Pops the innermost control frame after verifying exact result types and stack height.
ValStack.PopCtrl(mut self, m: &WasmModule, off: u32): WasmValidateError!CtrlFrame {
    if self.ctrls.Len() == 0 {
        fail WasmValidateError(offset: off, message: "unexpected end")
    }
    top := self.ctrls[self.ctrls.Len() - 1]
    sig := CtrlFrameSig(m, top)
    try self.PopValTypes(sig.results, off)
    if self.vals.Len() != top.height {
        fail WasmValidateError(offset: off, message: "type mismatch: trailing values on operand stack")
    }
    frame := self.ctrls.Pop() else {
        fail WasmValidateError(offset: off, message: "unexpected end")
    }
    return frame
}

// Marks the innermost control frame polymorphic-unreachable and truncates its operand stack to frame height.
ValStack.MarkUnreachable(mut self) {
    if self.ctrls.Len() == 0 {
        return
    }
    idx := self.ctrls.Len() - 1
    h := self.ctrls[idx].height
    self.vals.Truncate(h)
    self.ctrls[idx].unreachable = true
}

// Handles `else` (0x05): closes `if` then-branch and opens `else` branch with identical signature.
ValStack.HandleElse(mut self, m: &WasmModule, off: u32): WasmError!void {
    frame := try self.PopCtrl(m, off)
    if frame.opcode != OpIf {
        fail WasmValidateError(offset: off, message: "unexpected else")
    }
    try self.PushCtrl(m, OpElse, frame.block_type, off)
}

// Handles `end` (0x0B): closes innermost frame; returns true iff the function's root frame just closed.
ValStack.HandleEnd(mut self, m: &WasmModule, off: u32): WasmError!bool {
    frame := try self.PopCtrl(m, off)
    sig := CtrlFrameSig(m, frame)
    if frame.opcode == OpIf {
        // An `if` without `else` implicitly passes `start_types` directly to `end_types`.
        if !ValTypesEqual(sig.params, sig.results) {
            fail WasmValidateError(offset: off, message: "type mismatch: if without else requires matching block types")
        }
    }
    if self.ctrls.Len() == 0 {
        return true
    }
    try self.PushValTypes(sig.results, off)
    return false
}

// Validates `br l`.
ValStack.HandleBr(mut self, m: &WasmModule, depth: u32, off: u32): WasmValidateError!void {
    n := self.ctrls.Len()
    if Cast[u64](depth) >= Cast[u64](n) {
        fail WasmValidateError(offset: off, message: "unknown label")
    }
    lbl_idx := n - 1 - Cast[int](depth)
    lt := CtrlFrameLabelTypes(m, self.ctrls[lbl_idx])
    try self.PopValTypes(lt, off)
    self.MarkUnreachable()
}

// Validates `br_if l`.
ValStack.HandleBrIf(mut self, m: &WasmModule, depth: u32, off: u32): WasmError!void {
    n := self.ctrls.Len()
    if Cast[u64](depth) >= Cast[u64](n) {
        fail WasmValidateError(offset: off, message: "unknown label")
    }
    try self.PopValExpect(ValType.I32, off)
    lbl_idx := n - 1 - Cast[int](depth)
    lt := CtrlFrameLabelTypes(m, self.ctrls[lbl_idx])
    try self.PopValTypes(lt, off)
    try self.PushValTypes(lt, off)
}

// Validates `br_table l* lN` with exact Appendix A.3 polymorphic stack narrowing across targets.
ValStack.HandleBrTable(mut self, m: &WasmModule, targets: []u32, def_depth: u32, off: u32): WasmError!void {
    n := self.ctrls.Len()
    if Cast[u64](def_depth) >= Cast[u64](n) {
        fail WasmValidateError(offset: off, message: "unknown label")
    }
    try self.PopValExpect(ValType.I32, off)
    def_idx := n - 1 - Cast[int](def_depth)
    def_lt := CtrlFrameLabelTypes(m, self.ctrls[def_idx])
    arity := def_lt.Len()
    for lbl in targets {
        if Cast[u64](lbl) >= Cast[u64](n) {
            fail WasmValidateError(offset: off, message: "unknown label")
        }
        lbl_idx := n - 1 - Cast[int](lbl)
        lt := CtrlFrameLabelTypes(m, self.ctrls[lbl_idx])
        if lt.Len() != arity {
            fail WasmValidateError(offset: off, message: "type mismatch: br_table target arity mismatch")
        }
        try self.PopValTypes(lt, off)
        try self.PushValTypes(lt, off)
    }
    try self.PopValTypes(def_lt, off)
    self.MarkUnreachable()
}

// Validates `return` (0x0F).
ValStack.HandleReturn(mut self, m: &WasmModule, off: u32): WasmValidateError!void {
    if self.ctrls.Len() == 0 {
        fail WasmValidateError(offset: off, message: "type mismatch: empty control stack")
    }
    sig := CtrlFrameSig(m, self.ctrls[0])
    try self.PopValTypes(sig.results, off)
    self.MarkUnreachable()
}

// Validates `return_call` / `return_call_indirect` callee result match against caller signature.
ValStack.HandleReturnCall(mut self, m: &WasmModule, params: []ValType, results: []ValType, off: u32): WasmValidateError!void {
    if self.ctrls.Len() == 0 {
        fail WasmValidateError(offset: off, message: "type mismatch: empty control stack")
    }
    caller_res := CtrlFrameSig(m, self.ctrls[0]).results
    if !ValTypesEqual(results, caller_res) {
        fail WasmValidateError(offset: off, message: "type mismatch: return_call result types must match caller")
    }
    try self.PopValTypes(params, off)
    self.MarkUnreachable()
}

// Validates a `Limits` struct against an upper bound `limit_max`.
ValidateLimits(lim: Limits, limit_max: u32, is_memory: bool, off: u32): WasmValidateError!void {
    if lim.min > limit_max {
        if is_memory {
            fail WasmValidateError(offset: off, message: "memory size must be at most 65536 pages (4GiB)")
        }
        fail WasmValidateError(offset: off, message: "limits minimum exceeds maximum bound")
    }
    if mx := lim.max {
        if mx > limit_max {
            if is_memory {
                fail WasmValidateError(offset: off, message: "memory size must be at most 65536 pages (4GiB)")
            }
            fail WasmValidateError(offset: off, message: "limits maximum exceeds maximum bound")
        }
        if lim.min > mx {
            fail WasmValidateError(offset: off, message: "size minimum must not be greater than maximum")
        }
    }
}

// Validates a decoded `ConstExpr` yields exactly `expected_type` under Core 2.0 + extended-const rules.
ValidateConstExpr(
    scratch: &Arena,
    m: &WasmModule,
    expr: &ConstExpr,
    expected: ValType,
    opts: ValidateOptions,
): WasmError!void {
    var stack := List[ValType].New(scratch)
    for op in expr.ops.Items() {
        match op {
            .I32Const(val: _) { try stack.Push(ValType.I32) }
            .I64Const(val: _) { try stack.Push(ValType.I64) }
            .F32Const(bits: _) { try stack.Push(ValType.F32) }
            .F64Const(bits: _) { try stack.Push(ValType.F64) }
            .V128Const(bytes: _) {
                if !opts.simd128 {
                    fail WasmValidateError(offset: expr.offset, message: "SIMD instructions not enabled")
                }
                try stack.Push(ValType.V128)
            }
            .RefNull(ref_type) { try stack.Push(ref_type.ToValType()) }
            .RefFunc(func_idx) {
                if func_idx >= m.TotalFuncs() {
                    fail WasmValidateError(offset: expr.offset, message: "unknown function")
                }
                try stack.Push(ValType.FuncRef)
            }
            .GlobalGet(global_idx) {
                // Core 2.0 Section 3.4.10: constant expressions may only reference immutable imported globals.
                if global_idx >= m.num_imported_globals {
                    fail WasmValidateError(offset: expr.offset, message: "unknown global")
                }
                gt := m.imported_globals[Cast[int](global_idx)]
                if gt.mutable {
                    fail WasmValidateError(offset: expr.offset, message: "constant expression required: global is mutable")
                }
                try stack.Push(gt.val_type)
            }
            .I32Add | .I32Sub | .I32Mul {
                if !opts.extended_const {
                    fail WasmValidateError(offset: expr.offset, message: "constant expression required")
                }
                t1 := stack.Pop() else { fail WasmValidateError(offset: expr.offset, message: "type mismatch") }
                t2 := stack.Pop() else { fail WasmValidateError(offset: expr.offset, message: "type mismatch") }
                if t1 != ValType.I32 || t2 != ValType.I32 {
                    fail WasmValidateError(offset: expr.offset, message: "type mismatch")
                }
                try stack.Push(ValType.I32)
            }
            .I64Add | .I64Sub | .I64Mul {
                if !opts.extended_const {
                    fail WasmValidateError(offset: expr.offset, message: "constant expression required")
                }
                t1 := stack.Pop() else { fail WasmValidateError(offset: expr.offset, message: "type mismatch") }
                t2 := stack.Pop() else { fail WasmValidateError(offset: expr.offset, message: "type mismatch") }
                if t1 != ValType.I64 || t2 != ValType.I64 {
                    fail WasmValidateError(offset: expr.offset, message: "type mismatch")
                }
                try stack.Push(ValType.I64)
            }
        }
    }
    if stack.Len() != 1 || stack[0] != expected {
        fail WasmValidateError(offset: expr.offset, message: "type mismatch in constant expression")
    }
}

// Records all function indices referenced in `expr` into `declared_refs` (Wasm Core 2.0 `C.refs`).
CollectConstExprRefs(expr: &ConstExpr, declared_refs: mut []bool) {
    for op in expr.ops.Items() {
        match op {
            .RefFunc(func_idx) {
                i := Cast[int](func_idx)
                if i < declared_refs.Len() {
                    declared_refs[i] = true
                }
            }
            _ {}
        }
    }
}

// Validates untyped `select` (0x1B): numeric/vector types only (never reference types).
ValidateUntypedSelect(vs: mut ValStack, op_off: u32): WasmError!void {
    try vs.PopValExpect(ValType.I32, op_off)
    v1 := try vs.PopVal(op_off)
    v2 := try vs.PopVal(op_off)
    var res := StackVal.Unknown
    match v1 {
        .Unknown {
            match v2 {
                .Unknown { res = StackVal.Unknown }
                .Known(t: t2) {
                    if t2.IsRef() {
                        fail WasmValidateError(offset: op_off, message: "type mismatch: untyped select requires numeric or vector type")
                    }
                    res = StackVal.Known(t: t2)
                }
            }
        }
        .Known(t: t1) {
            if t1.IsRef() {
                fail WasmValidateError(offset: op_off, message: "type mismatch: untyped select requires numeric or vector type")
            }
            match v2 {
                .Unknown { res = StackVal.Known(t: t1) }
                .Known(t: t2) {
                    if t1 != t2 {
                        fail WasmValidateError(offset: op_off, message: "type mismatch")
                    }
                    res = StackVal.Known(t: t1)
                }
            }
        }
    }
    try vs.PushVal(res, op_off)
}

// Validates typed `select t*` (0x1C): decodes vec(valtype) first, then enforces arity == 1.
ValidateTypedSelect(r: mut BinaryReader, vs: mut ValStack, opts: ValidateOptions, op_off: u32): WasmError!void {
    cnt := try r.ReadU32()
    if Cast[u64](cnt) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: op_off, message: "unexpected end")
    }
    if cnt > MaxFuncResults {
        fail WasmValidateError(offset: op_off, message: "invalid result arity")
    }
    var first_t := ValType.I32
    for i in 0..int(cnt) {
        vt := try r.ReadValType(opts.simd128)
        if i == 0 {
            first_t = vt
        }
    }
    if cnt != 1 {
        fail WasmValidateError(offset: op_off, message: "invalid result arity")
    }
    try vs.PopValExpect(ValType.I32, op_off)
    try vs.PopValExpect(first_t, op_off)
    try vs.PopValExpect(first_t, op_off)
    try vs.PushValType(first_t, op_off)
}

// Validates a single defined function body against its signature index, declared refs, and feature options.
ValidateFunctionBody(
    alloc: &Alloc,
    m: &WasmModule,
    func_type_idx: u32,
    body: &FuncBody,
    declared_refs: []bool,
    opts: ValidateOptions,
): WasmError!void {
    var scratch := try Arena.NewIn(alloc)
    defer scratch.Free()

    ft := &m.types[Cast[int](func_type_idx)]
    // Build flat local type table: [params..., declared locals...].
    total_loc_u64 := Cast[u64](ft.params.Len()) + Cast[u64](body.total_locals)
    if total_loc_u64 > Cast[u64](MaxFuncParams) + Cast[u64](MaxLocals) {
        fail WasmDecodeError(offset: body.body_offset, message: "too many locals")
    }
    var local_types := List[ValType].New(&scratch)
    try local_types.Extend(ft.params.Items())
    for run in body.locals.Items() {
        for _ in 0..Cast[int](run.count) {
            try local_types.Push(run.val_type)
        }
    }

    var vs := ValStack.New(&scratch)
    try vs.PushCtrl(m, 0x00, BlockType.TypeIdx(idx: func_type_idx), body.body_offset)

    var r := BinaryReader.New(body.code.Items(), body.body_offset)
    var targets := List[u32].New(&scratch)

    for !r.IsEof() {
        op_off := r.Offset()
        op := try r.ReadByte()

        if op == OpUnreachable {
            vs.MarkUnreachable()
        } else if op == OpNop {
            // No stack effect.
        } else if op == OpBlock || op == OpLoop || op == OpIf {
            bt := try r.ReadBlockType(opts.simd128)
            sig := m.BlockSig(bt) else {
                fail WasmValidateError(offset: op_off, message: "unknown type")
            }
            if op == OpIf {
                try vs.PopValExpect(ValType.I32, op_off)
            }
            try vs.PopValTypes(sig.params, op_off)
            try vs.PushCtrl(m, op, bt, op_off)
        } else if op == OpElse {
            try vs.HandleElse(m, op_off)
        } else if op == OpEnd {
            done := try vs.HandleEnd(m, op_off)
            if done {
                if !r.IsEof() {
                    fail WasmDecodeError(offset: r.Offset(), message: "END opcode expected")
                }
                return
            }
        } else if op == OpBr {
            lbl := try r.ReadU32()
            try vs.HandleBr(m, lbl, op_off)
        } else if op == OpBrIf {
            lbl := try r.ReadU32()
            try vs.HandleBrIf(m, lbl, op_off)
        } else if op == OpBrTable {
            cnt_off := r.Offset()
            tcnt := try r.ReadU32()
            if tcnt > MaxBrTableTargets {
                fail WasmDecodeError(offset: cnt_off, message: "too many br_table targets")
            }
            if Cast[u64](tcnt) > Cast[u64](r.Remaining()) {
                fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
            }
            targets.Clear()
            for _ in 0..int(tcnt) {
                try targets.Push(try r.ReadU32())
            }
            def_lbl := try r.ReadU32()
            try vs.HandleBrTable(m, targets.Items(), def_lbl, op_off)
        } else if op == OpReturn {
            try vs.HandleReturn(m, op_off)
        } else if op == OpCall {
            fidx := try r.ReadU32()
            callee := m.FuncTypeOf(fidx) else {
                fail WasmValidateError(offset: op_off, message: "unknown function")
            }
            try vs.PopValTypes(callee.params.Items(), op_off)
            try vs.PushValTypes(callee.results.Items(), op_off)
        } else if op == OpCallIndirect {
            // Spec 5.4.1: typeidx first, tableidx second.
            tidx := try r.ReadU32()
            tbl_idx := try r.ReadU32()
            tt := m.TableTypeOf(tbl_idx) else {
                fail WasmValidateError(offset: op_off, message: "unknown table")
            }
            if tt.elem_type != RefType.FuncRef {
                fail WasmValidateError(offset: op_off, message: "type mismatch: call_indirect requires funcref table")
            }
            if Cast[u64](tidx) >= Cast[u64](m.types.Len()) {
                fail WasmValidateError(offset: op_off, message: "unknown type")
            }
            callee := &m.types[int(tidx)]
            try vs.PopValExpect(ValType.I32, op_off)
            try vs.PopValTypes(callee.params.Items(), op_off)
            try vs.PushValTypes(callee.results.Items(), op_off)
        } else if op == OpReturnCall {
            if !opts.tail_call {
                fail WasmValidateError(offset: op_off, message: "tail call instructions not enabled")
            }
            fidx := try r.ReadU32()
            callee := m.FuncTypeOf(fidx) else {
                fail WasmValidateError(offset: op_off, message: "unknown function")
            }
            try vs.HandleReturnCall(m, callee.params.Items(), callee.results.Items(), op_off)
        } else if op == OpReturnCallIndirect {
            if !opts.tail_call {
                fail WasmValidateError(offset: op_off, message: "tail call instructions not enabled")
            }
            tidx := try r.ReadU32()
            tbl_idx := try r.ReadU32()
            tt := m.TableTypeOf(tbl_idx) else {
                fail WasmValidateError(offset: op_off, message: "unknown table")
            }
            if tt.elem_type != RefType.FuncRef {
                fail WasmValidateError(offset: op_off, message: "type mismatch: return_call_indirect requires funcref table")
            }
            if Cast[u64](tidx) >= Cast[u64](m.types.Len()) {
                fail WasmValidateError(offset: op_off, message: "unknown type")
            }
            callee := &m.types[int(tidx)]
            try vs.PopValExpect(ValType.I32, op_off)
            try vs.HandleReturnCall(m, callee.params.Items(), callee.results.Items(), op_off)
        } else if op == OpDrop {
            _ = try vs.PopVal(op_off)
        } else if op == OpSelect {
            try ValidateUntypedSelect(mut vs, op_off)
        } else if op == OpSelectTyped {
            try ValidateTypedSelect(mut r, mut vs, opts, op_off)
        } else if op == OpLocalGet || op == OpLocalSet || op == OpLocalTee {
            lidx := try r.ReadU32()
            if Cast[u64](lidx) >= Cast[u64](local_types.Len()) {
                fail WasmValidateError(offset: op_off, message: "unknown local")
            }
            lt := local_types[int(lidx)]
            if op == OpLocalGet {
                try vs.PushValType(lt, op_off)
            } else if op == OpLocalSet {
                try vs.PopValExpect(lt, op_off)
            } else {
                try vs.PopValExpect(lt, op_off)
                try vs.PushValType(lt, op_off)
            }
        } else if op == OpGlobalGet || op == OpGlobalSet {
            gidx := try r.ReadU32()
            gt := m.GlobalTypeOf(gidx) else {
                fail WasmValidateError(offset: op_off, message: "unknown global")
            }
            if op == OpGlobalGet {
                try vs.PushValType(gt.val_type, op_off)
            } else {
                if !gt.mutable {
                    fail WasmValidateError(offset: op_off, message: "global is immutable")
                }
                try vs.PopValExpect(gt.val_type, op_off)
            }
        } else if op == OpTableGet || op == OpTableSet {
            tbl_idx := try r.ReadU32()
            tt := m.TableTypeOf(tbl_idx) else {
                fail WasmValidateError(offset: op_off, message: "unknown table")
            }
            if op == OpTableGet {
                try vs.PopValExpect(ValType.I32, op_off)
                try vs.PushValType(tt.elem_type.ToValType(), op_off)
            } else {
                try vs.PopValExpect(tt.elem_type.ToValType(), op_off)
                try vs.PopValExpect(ValType.I32, op_off)
            }
        } else if op >= OpI32Load && op <= OpI64Store32 {
            try ValidateScalarMemOp(op, mut r, mut vs, m, opts, op_off)
        } else if op == OpMemorySize {
            _ = try ReadMemIdxImmediate(mut r, m, opts)
            try vs.PushValType(ValType.I32, op_off)
        } else if op == OpMemoryGrow {
            _ = try ReadMemIdxImmediate(mut r, m, opts)
            try vs.PopValExpect(ValType.I32, op_off)
            try vs.PushValType(ValType.I32, op_off)
        } else if op == OpI32Const {
            _ = try r.ReadI32()
            try vs.PushValType(ValType.I32, op_off)
        } else if op == OpI64Const {
            _ = try r.ReadI64()
            try vs.PushValType(ValType.I64, op_off)
        } else if op == OpF32Const {
            _ = try r.ReadF32Bits()
            try vs.PushValType(ValType.F32, op_off)
        } else if op == OpF64Const {
            _ = try r.ReadF64Bits()
            try vs.PushValType(ValType.F64, op_off)
        } else if op >= OpI32Eqz && op <= OpI64Extend32S {
            try ValidateNumericOp(op, mut vs, op_off)
        } else if op == OpRefNull {
            rt := try r.ReadRefType()
            try vs.PushValType(rt.ToValType(), op_off)
        } else if op == OpRefIsNull {
            v := try vs.PopVal(op_off)
            match v {
                .Unknown {}
                .Known(t) {
                    if !t.IsRef() {
                        fail WasmValidateError(offset: op_off, message: "type mismatch: ref.is_null requires reference type")
                    }
                }
            }
            try vs.PushValType(ValType.I32, op_off)
        } else if op == OpRefFunc {
            fidx := try r.ReadU32()
            if fidx >= m.TotalFuncs() {
                fail WasmValidateError(offset: op_off, message: "unknown function")
            }
            if !declared_refs[int(fidx)] {
                fail WasmValidateError(offset: op_off, message: "undeclared function reference")
            }
            try vs.PushValType(ValType.FuncRef, op_off)
        } else if op == OpPrefixFc {
            try ValidateFcOp(mut r, mut vs, m, opts, op_off)
        } else if op == OpPrefixFd {
            try ValidateSimdOp(mut r, mut vs, m, opts, op_off)
        } else {
            fail WasmDecodeError(offset: op_off, message: "illegal opcode")
        }
    }
    fail WasmDecodeError(offset: r.Offset(), message: "unexpected end of section or function")
}

// Validates all module-level constraints and every function body of `m` under `opts`.
ValidateDecodedImpl(alloc: &Alloc, m: &WasmModule, opts: ValidateOptions): WasmError!void {
    var scratch := try Arena.NewIn(alloc)
    defer scratch.Free()

    // 1. Validate imports (type indices, limits).
    for i in 0..m.imports.Len() {
        imp := &m.imports[i]
        match imp.desc {
            .Func(type_idx) {
                if Cast[u64](type_idx) >= Cast[u64](m.types.Len()) {
                    fail WasmValidateError(offset: imp.offset, message: "unknown type")
                }
            }
            .Table(table) {
                try ValidateLimits(table.limits, 0xFFFF_FFFF, false, imp.offset)
            }
            .Memory(mem) {
                try ValidateLimits(mem.limits, MaxMemoryPages, true, imp.offset)
            }
            .Global(global) {
                if global.val_type == ValType.V128 && !opts.simd128 {
                    fail WasmValidateError(offset: imp.offset, message: "SIMD v128 global type not enabled")
                }
            }
        }
    }

    // 2. Validate defined function type indices and code count parity.
    for tidx in m.func_type_indices.Items() {
        if Cast[u64](tidx) >= Cast[u64](m.types.Len()) {
            fail WasmValidateError(offset: 0, message: "unknown type")
        }
    }
    if m.func_type_indices.Len() != m.codes.Len() {
        fail WasmDecodeError(offset: 0, message: "function and code section have inconsistent lengths")
    }

    // 3. Validate defined tables and memories, plus Core 2.0 single-memory constraint.
    for tt in m.tables.Items() {
        try ValidateLimits(tt.limits, 0xFFFF_FFFF, false, 0)
    }
    for mt in m.memories.Items() {
        try ValidateLimits(mt.limits, MaxMemoryPages, true, 0)
    }
    total_mems := m.TotalMemories()
    if !opts.multi_memory && total_mems > 1 {
        fail WasmValidateError(offset: 0, message: "multiple memories")
    }
    if total_mems > MaxMemories {
        fail WasmValidateError(offset: 0, message: "too many memories")
    }

    // 4. Validate globals (initializers use only immutable imported globals).
    for i in 0..m.globals.Len() {
        g := &m.globals[i]
        if g.global_type.val_type == ValType.V128 && !opts.simd128 {
            fail WasmValidateError(offset: g.offset, message: "SIMD v128 global type not enabled")
        }
        try ValidateConstExpr(&scratch, m, &g.init, g.global_type.val_type, opts)
    }

    // 5. Validate exports (unique names and in-bounds indices).
    var seen_exports := Map[str, bool].NewKeyed(&scratch, HashKey.Of(0x9E37_79B9_7F4A_7C15, 0xBF58_476D_1CE4_E5B9))
    for i in 0..m.exports.Len() {
        ex := &m.exports[i]
        ename := ex.name.Str()
        if seen_exports.Has(&ename) {
            fail WasmValidateError(offset: ex.offset, message: "duplicate export name")
        }
        try seen_exports.Set(ename, true)
        match ex.kind {
            .Func {
                if ex.index >= m.TotalFuncs() {
                    fail WasmValidateError(offset: ex.offset, message: "unknown function")
                }
            }
            .Table {
                if ex.index >= m.TotalTables() {
                    fail WasmValidateError(offset: ex.offset, message: "unknown table")
                }
            }
            .Memory {
                if ex.index >= m.TotalMemories() {
                    fail WasmValidateError(offset: ex.offset, message: "unknown memory")
                }
            }
            .Global {
                if ex.index >= m.TotalGlobals() {
                    fail WasmValidateError(offset: ex.offset, message: "unknown global")
                }
            }
        }
    }

    // 6. Validate optional start function (must exist and have signature `[] -> []`).
    if start_idx := m.start_func {
        ft := m.FuncTypeOf(start_idx) else {
            fail WasmValidateError(offset: 0, message: "unknown function")
        }
        if ft.params.Len() != 0 || ft.results.Len() != 0 {
            fail WasmValidateError(offset: 0, message: "start function must have type [] -> []")
        }
    }

    // 7. Validate element segments (table/type match, active i32 offset, element expr types).
    for i in 0..m.elements.Len() {
        seg := &m.elements[i]
        if seg.mode == ElemModeKind.Active {
            tt := m.TableTypeOf(seg.table_idx) else {
                fail WasmValidateError(offset: seg.offset, message: "unknown table")
            }
            if tt.elem_type != seg.elem_type {
                fail WasmValidateError(offset: seg.offset, message: "type mismatch: element segment type does not match table")
            }
            try ValidateConstExpr(&scratch, m, &seg.offset_expr, ValType.I32, opts)
        }
        want_t := seg.elem_type.ToValType()
        for j in 0..seg.init_exprs.Len() {
            try ValidateConstExpr(&scratch, m, &seg.init_exprs[j], want_t, opts)
        }
    }

    // 8. Validate data count parity and data segments.
    if dc := m.data_count {
        if Cast[int](dc) != m.data_segments.Len() {
            fail WasmDecodeError(offset: 0, message: "data count and data section have inconsistent lengths")
        }
    }
    for i in 0..m.data_segments.Len() {
        seg := &m.data_segments[i]
        if seg.mode == DataModeKind.Active {
            if seg.mem_idx >= m.TotalMemories() {
                fail WasmValidateError(offset: seg.offset, message: "unknown memory")
            }
            try ValidateConstExpr(&scratch, m, &seg.offset_expr, ValType.I32, opts)
        }
    }

    // 9. Collect declared function references `C.refs` (globals, elements, exports; excluding start and code).
    total_funcs := Cast[int](m.TotalFuncs())
    var declared_refs := try scratch.Slice[bool](total_funcs)
    for i in 0..m.globals.Len() {
        CollectConstExprRefs(&m.globals[i].init, declared_refs)
    }
    for i in 0..m.elements.Len() {
        seg := &m.elements[i]
        CollectConstExprRefs(&seg.offset_expr, declared_refs)
        for j in 0..seg.init_exprs.Len() {
            CollectConstExprRefs(&seg.init_exprs[j], declared_refs)
        }
    }
    for i in 0..m.exports.Len() {
        ex := &m.exports[i]
        if ex.kind == ExportKind.Func {
            idx := Cast[int](ex.index)
            if idx < declared_refs.Len() {
                declared_refs[idx] = true
            }
        }
    }

    // 10. Single-pass validate every defined function body.
    for i in 0..m.codes.Len() {
        tidx := m.func_type_indices[i]
        try ValidateFunctionBody(alloc, m, tidx, &m.codes[i], declared_refs[..], opts)
    }
}
