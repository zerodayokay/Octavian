// Single-pass WebAssembly Core 2.0 + SIMD128 bytecode -> SSA-with-block-parameters builder.
// Uses a fast O(code_len) pre-scan of modified locals per structured block/loop/if so loop headers
// and merge blocks receive minimal SSA block parameters with zero redundant phis.

import oct_front.wasm

// Structured control-flow frame kind during Wasm -> SSA lowering.
enum CtrlKind {
    FuncRoot
    Block
    Loop
    If
    UnreachableSkip
}

// Pre-scanned deduplicated modified-locals slice for a structured control op at byte offset `pc`.
struct CtrlModRange {
    pc: u32
    off: u32
    len: u32
}

// Active control-flow frame on the builder's structured control stack.
struct BuildCtrlFrame {
    kind: CtrlKind
    block_type: wasm.BlockType
    stack_height: int
    unreachable: bool
    // For `Loop`: loop header block; for `Block`/`If`: merge block; `NoBlock` for `FuncRoot`/`UnreachableSkip`.
    target_blk: BlockId
    // For `If`: else target block.
    else_blk: BlockId
    has_else: bool
    merge_has_pred: bool
    // Range in `Builder.mod_locals_pool` of local indices written inside this frame.
    mod_off: u32
    mod_len: u32
    // For `If`: snapshot in `Builder.saved_vals_pool` of modified locals and block input params at `if` entry.
    saved_locals_off: u32
    saved_params_off: u32
    saved_params_len: u32
}

// Internal stateful builder lowering one Wasm function body into `Func`.
view struct Builder {
    a: &Arena
    opts: BuildOptions
    f: Func
    cur_blk: BlockId
    // Current SSA `ValId` for each Wasm local (params + declared locals).
    locals: List[ValId]
    // `IrType` of each Wasm local.
    local_types: List[IrType]
    // Cached zero constants in `EntryBlock` per `IrType.Tag()` (indexed 0..7; `NoVal` until materialized).
    zero_consts: [8]ValId
    // Value operand stack during structured lowering.
    val_stack: List[ValId]
    // Structured control stack.
    ctrl_stack: List[BuildCtrlFrame]
    // Pre-scanned modified-locals ranges (sorted by `pc`) and flat deduplicated local index pool.
    mod_ranges: List[CtrlModRange]
    mod_locals_pool: List[u32]
    mod_cursor: int
    // Pool storing `If` entry local/param snapshots.
    saved_vals_pool: List[ValId]
    // Reusable scratch argument buffer for building branch/call argument slices.
    scratch_args: List[ValId]
}

// Converts a frontend `wasm.WasmDecodeError` into `WasmIrError.Decode`.
DecodeErr(e: wasm.WasmDecodeError): WasmIrError {
    return WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: e.message)
}

// Reads a Wasm `memarg` immediate (`align`, optional multi-memory `mem_idx`, `mem_offset`).
ReadMemArg(r: mut wasm.BinaryReader, m: &wasm.WasmModule): WasmIrError!(align: u32, mem_idx: u32, mem_offset: u32) {
    align_raw := r.ReadU32() else e { fail DecodeErr(e) }
    var align := align_raw
    var mem_idx: u32 = 0
    if (align_raw & 0x40) != 0 {
        align = align_raw & ~u32(0x40)
        mem_idx = r.ReadU32() else e { fail DecodeErr(e) }
    }
    mem_offset := r.ReadU32() else e { fail DecodeErr(e) }
    if mem_idx >= m.TotalMemories() {
        fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "memory index out of range")
    }
    return (align: align, mem_idx: mem_idx, mem_offset: mem_offset)
}

// Helper: resolves a `BlockType` to `(params, results)` slices from `b.m`, returning typed error if invalid.
ResolveBlockSig(
    m: &wasm.WasmModule,
    bt: wasm.BlockType,
): WasmIrError!(params: []wasm.ValType, results: []wasm.ValType) from m {
    sig := m.BlockSig(bt) else {
        fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "block type index out of range")
    }
    return sig
}

// Helper: returns a cached zero-initialized constant in `EntryBlock` for `ty`.
Builder.ZeroConst(mut self, ty: IrType): WasmIrError!ValId {
    tag := Cast[int](ty.Tag())
    if self.zero_consts[tag] != NoVal {
        return self.zero_consts[tag]
    }
    id := match ty {
        .I32 { try self.f.AppendInst(EntryBlock, IrOp.ConstI32, IrType.I32, NoVals, 0, 0) }
        .I64 { try self.f.AppendInst(EntryBlock, IrOp.ConstI64, IrType.I64, NoVals, 0, 0) }
        .F32 { try self.f.AppendInst(EntryBlock, IrOp.ConstF32, IrType.F32, NoVals, 0, 0) }
        .F64 { try self.f.AppendInst(EntryBlock, IrOp.ConstF64, IrType.F64, NoVals, 0, 0) }
        .V128 {
            cid := try self.f.AddConst128(Const128(lo: 0, hi: 0))
            try self.f.AppendInst(EntryBlock, IrOp.ConstV128, IrType.V128, NoVals, u64(cid), 0)
        }
        .Ref { try self.f.AppendInst(EntryBlock, IrOp.ConstRefNull, IrType.Ref, NoVals, 0, 0) }
        .Void { fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: EntryBlock, inst: NoInst, message: "cannot create void zero constant") }
    }
    v := self.f.insts[Cast[int](id)].result
    self.zero_consts[tag] = v
    return v
}

// Pops one value from `self.val_stack`, returning a typed error on stack underflow.
Builder.PopVal(mut self): WasmIrError!ValId {
    v := self.val_stack.Pop() else {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow")
    }
    return v
}

// Pushes one value onto `self.val_stack`.
Builder.PushVal(mut self, v: ValId): WasmIrError!void {
    self.val_stack.Push(v) else { fail WasmIrError.Oom() }
}

// Pushes the primary result `ValId` of instruction `id` onto `self.val_stack`.
Builder.PushInstResult(mut self, id: InstId): WasmIrError!void {
    rv := self.f.insts[Cast[int](id)].result
    self.val_stack.Push(rv) else { fail WasmIrError.Oom() }
}

// Looks up the pre-scanned modified-locals range `(off, len)` for the control op at `op_pc`.
Builder.LookupModRange(mut self, op_pc: u32): (off: u32, len: u32) {
    for self.mod_cursor < self.mod_ranges.Len() && self.mod_ranges[self.mod_cursor].pc < op_pc {
        self.mod_cursor += 1
    }
    if self.mod_cursor < self.mod_ranges.Len() && self.mod_ranges[self.mod_cursor].pc == op_pc {
        r := self.mod_ranges[self.mod_cursor]
        self.mod_cursor += 1
        return (off: r.off, len: r.len)
    }
    return (off: 0, len: 0)
}

// Builds `[top arity vals from val_stack..., current values of mod_locals[mod_off..mod_off+mod_len]]`
// into `self.f.args_pool` and returns `(off, len)`.
Builder.BuildBranchArgs(
    mut self,
    arity: int,
    pop_vals: bool,
    mod_off: u32,
    mod_len: u32,
): WasmIrError!(off: u32, len: u16) {
    if self.val_stack.Len() < arity {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow on branch")
    }
    base := self.val_stack.Len() - arity
    self.scratch_args.Clear()
    for i in 0..arity {
        self.scratch_args.Push(self.val_stack[base + i]) else { fail WasmIrError.Oom() }
    }
    if pop_vals {
        self.val_stack.Truncate(base)
    }
    mo := Cast[int](mod_off)
    for k in 0..Cast[int](mod_len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        self.scratch_args.Push(self.locals[lidx]) else { fail WasmIrError.Oom() }
    }
    return try self.f.PushArgs(self.scratch_args.Items())
}

// Returns the branch value arity of control frame `frame`: `params.Len()` for `Loop`, `results.Len()` otherwise.
Builder.FrameBranchArity(&self, m: &wasm.WasmModule, frame: &BuildCtrlFrame): WasmIrError!int {
    sig := try ResolveBlockSig(m, frame.block_type)
    return match frame.kind {
        .Loop { sig.params.Len() }
        _ { sig.results.Len() }
    }
}

// Lowers `block bt` (0x02) in reachable code.
Builder.LowerBlock(mut self, m: &wasm.WasmModule, bt: wasm.BlockType, op_pc: u32): WasmIrError!void {
    sig := try ResolveBlockSig(m, bt)
    p_len := sig.params.Len()
    r_len := sig.results.Len()
    if self.val_stack.Len() < p_len {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow entering block")
    }
    mod_r := self.LookupModRange(op_pc)
    merge_blk := try self.f.NewBlock()
    for i in 0..r_len {
        _ = try self.f.AddBlockParam(merge_blk, IrType.FromValType(sig.results[i]))
    }
    mo := Cast[int](mod_r.off)
    for k in 0..Cast[int](mod_r.len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        _ = try self.f.AddBlockParam(merge_blk, self.local_types[lidx])
    }
    self.ctrl_stack.Push(BuildCtrlFrame(
        kind: CtrlKind.Block,
        block_type: bt,
        stack_height: self.val_stack.Len() - p_len,
        unreachable: false,
        target_blk: merge_blk,
        else_blk: NoBlock,
        has_else: false,
        merge_has_pred: false,
        mod_off: mod_r.off,
        mod_len: mod_r.len,
        saved_locals_off: 0,
        saved_params_off: 0,
        saved_params_len: 0,
    )) else {
        fail WasmIrError.Oom()
    }
}

// Lowers `loop bt` (0x03) in reachable code, creating minimal loop-header block parameters.
Builder.LowerLoop(mut self, m: &wasm.WasmModule, bt: wasm.BlockType, op_pc: u32): WasmIrError!void {
    sig := try ResolveBlockSig(m, bt)
    p_len := sig.params.Len()
    if self.val_stack.Len() < p_len {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow entering loop")
    }
    mod_r := self.LookupModRange(op_pc)
    hdr_blk := try self.f.NewBlock()
    for i in 0..p_len {
        _ = try self.f.AddBlockParam(hdr_blk, IrType.FromValType(sig.params[i]))
    }
    mo := Cast[int](mod_r.off)
    for k in 0..Cast[int](mod_r.len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        _ = try self.f.AddBlockParam(hdr_blk, self.local_types[lidx])
    }
    // Emit entry jump from `cur_blk` -> `hdr_blk` passing loop params + entry values of modified locals.
    entry_args := try self.BuildBranchArgs(p_len, true, mod_r.off, mod_r.len)
    self.f.blocks[Cast[int](self.cur_blk)].term = Term.Jump(
        target: hdr_blk,
        args_off: entry_args.off,
        args_len: entry_args.len,
    )
    stack_h := self.val_stack.Len()
    self.cur_blk = hdr_blk
    // Push loop header's param values onto `val_stack` and bind modified locals to header params.
    hdr_p_off := Cast[int](self.f.blocks[Cast[int](hdr_blk)].params_off)
    for i in 0..p_len {
        pv := self.f.param_pool[hdr_p_off + i]
        try self.PushVal(pv)
    }
    for k in 0..Cast[int](mod_r.len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        self.locals[lidx] = self.f.param_pool[hdr_p_off + p_len + k]
    }
    self.ctrl_stack.Push(BuildCtrlFrame(
        kind: CtrlKind.Loop,
        block_type: bt,
        stack_height: stack_h,
        unreachable: false,
        target_blk: hdr_blk,
        else_blk: NoBlock,
        has_else: false,
        merge_has_pred: false,
        mod_off: mod_r.off,
        mod_len: mod_r.len,
        saved_locals_off: 0,
        saved_params_off: 0,
        saved_params_len: 0,
    )) else {
        fail WasmIrError.Oom()
    }
}

// Lowers `if bt` (0x04) in reachable code.
Builder.LowerIf(mut self, m: &wasm.WasmModule, bt: wasm.BlockType, op_pc: u32): WasmIrError!void {
    cond := try self.PopVal()
    sig := try ResolveBlockSig(m, bt)
    p_len := sig.params.Len()
    r_len := sig.results.Len()
    if self.val_stack.Len() < p_len {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "value stack underflow entering if")
    }
    mod_r := self.LookupModRange(op_pc)
    then_blk := try self.f.NewBlock()
    else_blk := try self.f.NewBlock()
    merge_blk := try self.f.NewBlock()
    for i in 0..r_len {
        _ = try self.f.AddBlockParam(merge_blk, IrType.FromValType(sig.results[i]))
    }
    mo := Cast[int](mod_r.off)
    for k in 0..Cast[int](mod_r.len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        _ = try self.f.AddBlockParam(merge_blk, self.local_types[lidx])
    }
    // Snapshot modified locals and `if` input params for the `else` branch.
    saved_loc_off := Trunc[u32](self.saved_vals_pool.Len())
    for k in 0..Cast[int](mod_r.len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        self.saved_vals_pool.Push(self.locals[lidx]) else { fail WasmIrError.Oom() }
    }
    saved_p_off := Trunc[u32](self.saved_vals_pool.Len())
    base := self.val_stack.Len() - p_len
    for i in 0..p_len {
        self.saved_vals_pool.Push(self.val_stack[base + i]) else { fail WasmIrError.Oom() }
    }
    self.f.blocks[Cast[int](self.cur_blk)].term = Term.BrIf(
        cond: cond,
        then_blk: then_blk,
        then_args_off: 0,
        then_args_len: 0,
        else_blk: else_blk,
        else_args_off: 0,
        else_args_len: 0,
    )
    self.cur_blk = then_blk
    self.ctrl_stack.Push(BuildCtrlFrame(
        kind: CtrlKind.If,
        block_type: bt,
        stack_height: base,
        unreachable: false,
        target_blk: merge_blk,
        else_blk: else_blk,
        has_else: false,
        merge_has_pred: false,
        mod_off: mod_r.off,
        mod_len: mod_r.len,
        saved_locals_off: saved_loc_off,
        saved_params_off: saved_p_off,
        saved_params_len: Trunc[u32](p_len),
    )) else {
        fail WasmIrError.Oom()
    }
}

// Lowers `else` (0x05).
Builder.LowerElse(mut self, m: &wasm.WasmModule): WasmIrError!void {
    if self.ctrl_stack.Len() == 0 {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "unexpected else without if")
    }
    top_i := self.ctrl_stack.Len() - 1
    if self.ctrl_stack[top_i].kind == CtrlKind.UnreachableSkip {
        return
    }
    if self.ctrl_stack[top_i].kind != CtrlKind.If || self.ctrl_stack[top_i].has_else {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "unexpected else")
    }
    frame := self.ctrl_stack[top_i]
    sig := try ResolveBlockSig(m, frame.block_type)
    r_len := sig.results.Len()
    if !frame.unreachable {
        args := try self.BuildBranchArgs(r_len, true, frame.mod_off, frame.mod_len)
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.Jump(
            target: frame.target_blk,
            args_off: args.off,
            args_len: args.len,
        )
        self.ctrl_stack[top_i].merge_has_pred = true
    }
    // Switch to `else_blk` and restore `if`-entry locals and input params.
    self.cur_blk = frame.else_blk
    mo := Cast[int](frame.mod_off)
    slo := Cast[int](frame.saved_locals_off)
    for k in 0..Cast[int](frame.mod_len) {
        lidx := Cast[int](self.mod_locals_pool[mo + k])
        self.locals[lidx] = self.saved_vals_pool[slo + k]
    }
    self.val_stack.Truncate(frame.stack_height)
    spo := Cast[int](frame.saved_params_off)
    for i in 0..Cast[int](frame.saved_params_len) {
        sv := self.saved_vals_pool[spo + i]
        try self.PushVal(sv)
    }
    self.ctrl_stack[top_i].has_else = true
    self.ctrl_stack[top_i].unreachable = false
}

// Lowers `end` (0x0B). Returns true when the function's root frame has closed.
Builder.LowerEnd(mut self, m: &wasm.WasmModule): WasmIrError!bool {
    frame := self.ctrl_stack.Pop() else {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "unexpected end")
    }
    if frame.kind == CtrlKind.UnreachableSkip {
        return false
    }
    if frame.kind == CtrlKind.FuncRoot {
        if !frame.unreachable {
            r_len := self.f.result_types.Len()
            ret_args := try self.BuildBranchArgs(r_len, true, 0, 0)
            self.f.blocks[Cast[int](self.cur_blk)].term = Term.Return(
                vals_off: ret_args.off,
                vals_len: ret_args.len,
            )
        }
        return true
    }
    if frame.kind == CtrlKind.Loop {
        if frame.unreachable {
            // Loop never fell through: enclosing frame is dynamically unreachable until else/end.
            if self.ctrl_stack.Len() > 0 {
                self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
            }
            self.cur_blk = NoBlock
        }
        return false
    }
    // `Block` or `If`.
    sig := try ResolveBlockSig(m, frame.block_type)
    r_len := sig.results.Len()
    var has_pred := frame.merge_has_pred
    if !frame.unreachable {
        args := try self.BuildBranchArgs(r_len, true, frame.mod_off, frame.mod_len)
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.Jump(
            target: frame.target_blk,
            args_off: args.off,
            args_len: args.len,
        )
        has_pred = true
    }
    if frame.kind == CtrlKind.If && !frame.has_else {
        // Synthesize pass-through `else_blk -> merge_blk` with `if`-entry params & locals.
        self.scratch_args.Clear()
        spo := Cast[int](frame.saved_params_off)
        for i in 0..Cast[int](frame.saved_params_len) {
            self.scratch_args.Push(self.saved_vals_pool[spo + i]) else { fail WasmIrError.Oom() }
        }
        slo := Cast[int](frame.saved_locals_off)
        for k in 0..Cast[int](frame.mod_len) {
            self.scratch_args.Push(self.saved_vals_pool[slo + k]) else { fail WasmIrError.Oom() }
        }
        else_args := try self.f.PushArgs(self.scratch_args.Items())
        self.f.blocks[Cast[int](frame.else_blk)].term = Term.Jump(
            target: frame.target_blk,
            args_off: else_args.off,
            args_len: else_args.len,
        )
        has_pred = true
    }
    if has_pred {
        self.cur_blk = frame.target_blk
        self.val_stack.Truncate(frame.stack_height)
        mp_off := Cast[int](self.f.blocks[Cast[int](frame.target_blk)].params_off)
        for i in 0..r_len {
            mv := self.f.param_pool[mp_off + i]
            try self.PushVal(mv)
        }
        mo := Cast[int](frame.mod_off)
        for k in 0..Cast[int](frame.mod_len) {
            lidx := Cast[int](self.mod_locals_pool[mo + k])
            self.locals[lidx] = self.f.param_pool[mp_off + r_len + k]
        }
    } else {
        // Neither fallthrough nor any branch reached `merge_blk`: prune it and mark enclosing tail unreachable.
        self.f.blocks[Cast[int](frame.target_blk)].dead = true
        if self.ctrl_stack.Len() > 0 {
            self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
        }
        self.cur_blk = NoBlock
    }
    return false
}

// Lowers `br l` (0x0C).
Builder.LowerBr(mut self, m: &wasm.WasmModule, depth: u32): WasmIrError!void {
    if Cast[int](depth) >= self.ctrl_stack.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "branch depth out of range")
    }
    ti := self.ctrl_stack.Len() - 1 - Cast[int](depth)
    target_frame := self.ctrl_stack[ti]
    arity := try self.FrameBranchArity(m, &target_frame)
    if target_frame.kind == CtrlKind.FuncRoot {
        ret_args := try self.BuildBranchArgs(arity, true, 0, 0)
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.Return(
            vals_off: ret_args.off,
            vals_len: ret_args.len,
        )
    } else {
        br_args := try self.BuildBranchArgs(arity, true, target_frame.mod_off, target_frame.mod_len)
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.Jump(
            target: target_frame.target_blk,
            args_off: br_args.off,
            args_len: br_args.len,
        )
        if target_frame.kind == CtrlKind.Block || target_frame.kind == CtrlKind.If {
            self.ctrl_stack[ti].merge_has_pred = true
        }
    }
    self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
    self.cur_blk = NoBlock
}

// Lowers `br_if l` (0x0D).
Builder.LowerBrIf(mut self, m: &wasm.WasmModule, depth: u32): WasmIrError!void {
    cond := try self.PopVal()
    if Cast[int](depth) >= self.ctrl_stack.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "br_if depth out of range")
    }
    ti := self.ctrl_stack.Len() - 1 - Cast[int](depth)
    target_frame := self.ctrl_stack[ti]
    arity := try self.FrameBranchArity(m, &target_frame)
    fall_blk := try self.f.NewBlock()
    if target_frame.kind == CtrlKind.FuncRoot {
        ret_blk := try self.f.NewBlock()
        ret_args := try self.BuildBranchArgs(arity, false, 0, 0)
        self.f.blocks[Cast[int](ret_blk)].term = Term.Return(
            vals_off: ret_args.off,
            vals_len: ret_args.len,
        )
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.BrIf(
            cond: cond,
            then_blk: ret_blk,
            then_args_off: 0,
            then_args_len: 0,
            else_blk: fall_blk,
            else_args_off: 0,
            else_args_len: 0,
        )
    } else {
        br_args := try self.BuildBranchArgs(arity, false, target_frame.mod_off, target_frame.mod_len)
        if target_frame.kind == CtrlKind.Block || target_frame.kind == CtrlKind.If {
            self.ctrl_stack[ti].merge_has_pred = true
        }
        self.f.blocks[Cast[int](self.cur_blk)].term = Term.BrIf(
            cond: cond,
            then_blk: target_frame.target_blk,
            then_args_off: br_args.off,
            then_args_len: br_args.len,
            else_blk: fall_blk,
            else_args_off: 0,
            else_args_len: 0,
        )
    }
    self.cur_blk = fall_blk
}

// Lowers `br_table l* lN` (0x0E).
Builder.LowerBrTable(mut self, m: &wasm.WasmModule, r: mut wasm.BinaryReader): WasmIrError!void {
    cnt := r.ReadU32() else e { fail DecodeErr(e) }
    if cnt > wasm.MaxBrTableTargets {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "br_table target count exceeds limit")
    }
    idx_val := try self.PopVal()
    var entries := List[JumpTableEntry].New(self.a)
    var cached_ret_blk := NoBlock
    cnt_n := int(cnt)
    for i in 0..cnt_n + 1 {
        depth := r.ReadU32() else e { fail DecodeErr(e) }
        depth_n := int(depth)
        if depth_n >= self.ctrl_stack.Len() {
            fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: self.cur_blk, inst: NoInst, message: "br_table depth out of range")
        }
        ti := self.ctrl_stack.Len() - 1 - depth_n
        tf := self.ctrl_stack[ti]
        arity := try self.FrameBranchArity(m, &tf)
        var entry := JumpTableEntry(target: NoBlock, args_off: 0, args_len: 0)
        if tf.kind == CtrlKind.FuncRoot {
            if cached_ret_blk == NoBlock {
                cached_ret_blk = try self.f.NewBlock()
                ret_args := try self.BuildBranchArgs(arity, false, 0, 0)
                self.f.blocks[Cast[int](cached_ret_blk)].term = Term.Return(
                    vals_off: ret_args.off,
                    vals_len: ret_args.len,
                )
            }
            entry = JumpTableEntry(target: cached_ret_blk, args_off: 0, args_len: 0)
        } else {
            br_args := try self.BuildBranchArgs(arity, false, tf.mod_off, tf.mod_len)
            if tf.kind == CtrlKind.Block || tf.kind == CtrlKind.If {
                self.ctrl_stack[ti].merge_has_pred = true
            }
            entry = JumpTableEntry(target: tf.target_blk, args_off: br_args.off, args_len: br_args.len)
        }
        if i < cnt_n {
            entries.Push(entry) else { fail WasmIrError.Oom() }
        } else {
            jt_id := try self.f.AddJumpTable(entries.Items(), entry)
            self.f.blocks[Cast[int](self.cur_blk)].term = Term.BrTable(index: idx_val, jt_id: jt_id)
        }
    }
    self.ctrl_stack[self.ctrl_stack.Len() - 1].unreachable = true
    self.cur_blk = NoBlock
}

/// Builds a verified SSA-with-block-parameters `Func` in arena `a` from validated module `m`'s
/// defined function `defined_func_idx` (`0..m.codes.Len()-1`).
export BuildFunc(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: BuildOptions,
): WasmIrError!Func from a {
    di := Cast[int](defined_func_idx)
    if di >= m.codes.Len() || di >= m.func_type_indices.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.InvalidFuncIdx, block: NoBlock, inst: NoInst, message: "defined function index out of range")
    }
    type_idx := m.func_type_indices[di]
    ti := Cast[int](type_idx)
    if ti >= m.types.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.InvalidModule, block: NoBlock, inst: NoInst, message: "function type index out of range")
    }
    ft := &m.types[ti]
    body := &m.codes[di]
    func_idx := m.num_imported_funcs +% defined_func_idx

    // Total locals = params + declared body locals.
    total_locals_u64 := Cast[u64](ft.params.Len()) +% Cast[u64](body.total_locals)
    if total_locals_u64 > Cast[u64](wasm.MaxFuncParams + wasm.MaxLocals) {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "local count exceeds limit")
    }
    total_locals := Trunc[u32](total_locals_u64)

    var f := try Func.New(a, func_idx, defined_func_idx, type_idx, opts)
    var locals := List[ValId].New(a)
    var local_types := List[IrType].New(a)

    // Populate function param & result types and create `EntryBlock` SSA parameters.
    for i in 0..ft.params.Len() {
        it := IrType.FromValType(ft.params[i])
        f.param_types.Push(it) else { fail WasmIrError.Oom() }
        pv := try f.AddBlockParam(EntryBlock, it)
        locals.Push(pv) else { fail WasmIrError.Oom() }
        local_types.Push(it) else { fail WasmIrError.Oom() }
    }
    for i in 0..ft.results.Len() {
        f.result_types.Push(IrType.FromValType(ft.results[i])) else { fail WasmIrError.Oom() }
    }

    // Pre-scan modified locals across structured regions for minimal SSA.
    (ranges: scan_ranges, pool: scan_pool) := try ScanModifiedLocals(a, body.code.Items(), total_locals)

    var b := Builder(
        a: a,
        opts: opts,
        f: f,
        cur_blk: EntryBlock,
        locals: locals,
        local_types: local_types,
        zero_consts: [NoVal; 8],
        val_stack: List[ValId].New(a),
        ctrl_stack: List[BuildCtrlFrame].New(a),
        mod_ranges: scan_ranges,
        mod_locals_pool: scan_pool,
        mod_cursor: 0,
        saved_vals_pool: List[ValId].New(a),
        scratch_args: List[ValId].New(a),
    )

    // Initialize declared body locals to cached zero constants in `EntryBlock`.
    for ri in 0..body.locals.Len() {
        decl := body.locals[ri]
        it := IrType.FromValType(decl.val_type)
        zv := try b.ZeroConst(it)
        for _ in 0..Cast[int](decl.count) {
            b.locals.Push(zv) else { fail WasmIrError.Oom() }
            b.local_types.Push(it) else { fail WasmIrError.Oom() }
        }
    }

    // Push the function root control frame.
    b.ctrl_stack.Push(BuildCtrlFrame(
        kind: CtrlKind.FuncRoot,
        block_type: wasm.BlockType.TypeIdx(idx: type_idx),
        stack_height: 0,
        unreachable: false,
        target_blk: NoBlock,
        else_blk: NoBlock,
        has_else: false,
        merge_has_pred: false,
        mod_off: 0,
        mod_len: 0,
        saved_locals_off: 0,
        saved_params_off: 0,
        saved_params_len: 0,
    )) else {
        fail WasmIrError.Oom()
    }

    var r := wasm.BinaryReader.New(body.code.Items(), body.body_offset)
    var closed := false
    for !r.IsEof() {
        op_pc := Trunc[u32](r.pos)
        op := r.ReadByte() else e { fail DecodeErr(e) }

        if op == wasm.OpElse {
            try b.LowerElse(m)
            continue
        }
        if op == wasm.OpEnd {
            closed = try b.LowerEnd(m)
            if closed {
                break
            }
            continue
        }

        // Skip instructions in dynamically unreachable tails without emitting dead IR.
        is_unreach := b.ctrl_stack.Len() > 0 && b.ctrl_stack[b.ctrl_stack.Len() - 1].unreachable
        if is_unreach {
            if op == wasm.OpBlock || op == wasm.OpLoop || op == wasm.OpIf {
                _ = r.ReadBlockType(true) else e { fail DecodeErr(e) }
                b.ctrl_stack.Push(BuildCtrlFrame(
                    kind: CtrlKind.UnreachableSkip,
                    block_type: wasm.BlockType.Empty,
                    stack_height: b.val_stack.Len(),
                    unreachable: true,
                    target_blk: NoBlock,
                    else_blk: NoBlock,
                    has_else: false,
                    merge_has_pred: false,
                    mod_off: 0,
                    mod_len: 0,
                    saved_locals_off: 0,
                    saved_params_off: 0,
                    saved_params_len: 0,
                )) else {
                    fail WasmIrError.Oom()
                }
            } else {
                try SkipInstructionImmediates(mut r, op)
            }
            continue
        }

        // Structured control & branch instructions.
        if op == wasm.OpUnreachable {
            b.f.blocks[Cast[int](b.cur_blk)].term = Term.Trap(trap_kind: TrapUnreachable)
            b.ctrl_stack[b.ctrl_stack.Len() - 1].unreachable = true
            b.cur_blk = NoBlock
            continue
        }
        if op == wasm.OpNop {
            continue
        }
        if op == wasm.OpBlock {
            bt := r.ReadBlockType(true) else e { fail DecodeErr(e) }
            try b.LowerBlock(m, bt, op_pc)
            continue
        }
        if op == wasm.OpLoop {
            bt := r.ReadBlockType(true) else e { fail DecodeErr(e) }
            try b.LowerLoop(m, bt, op_pc)
            continue
        }
        if op == wasm.OpIf {
            bt := r.ReadBlockType(true) else e { fail DecodeErr(e) }
            try b.LowerIf(m, bt, op_pc)
            continue
        }
        if op == wasm.OpBr {
            d := r.ReadU32() else e { fail DecodeErr(e) }
            try b.LowerBr(m, d)
            continue
        }
        if op == wasm.OpBrIf {
            d := r.ReadU32() else e { fail DecodeErr(e) }
            try b.LowerBrIf(m, d)
            continue
        }
        if op == wasm.OpBrTable {
            try b.LowerBrTable(m, mut r)
            continue
        }
        if op == wasm.OpReturn {
            r_len := b.f.result_types.Len()
            ret_args := try b.BuildBranchArgs(r_len, true, 0, 0)
            b.f.blocks[Cast[int](b.cur_blk)].term = Term.Return(
                vals_off: ret_args.off,
                vals_len: ret_args.len,
            )
            b.ctrl_stack[b.ctrl_stack.Len() - 1].unreachable = true
            b.cur_blk = NoBlock
            continue
        }

        // All remaining scalar, call, memory, reference, `0xFC`, and `0xFD` SIMD128 instructions.
        if op == wasm.OpPrefixFd {
            try b.LowerSimdOp(m, mut r)
        } else {
            try b.LowerScalarOp(m, op, mut r)
        }
    }

    if !closed {
        fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "function body missing closing end")
    }

    // Build CFG edges, RPO, dominators, loop metadata, and initial use counts.
    Builder(
        a: _,
        opts: _,
        f: built_f,
        cur_blk: _,
        locals: _,
        local_types: _,
        zero_consts: _,
        val_stack: _,
        ctrl_stack: _,
        mod_ranges: _,
        mod_locals_pool: _,
        mod_cursor: _,
        saved_vals_pool: _,
        scratch_args: _,
    ) := b
    var out := built_f
    try ComputeCfg(a, mut out)
    out.RecomputeUseCounts()
    return out
}
