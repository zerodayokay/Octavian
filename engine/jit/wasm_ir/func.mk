// Arena-allocated SSA Function (`Func`), `Block`, `Inst`, `ValInfo`, `Term`, and `JumpTable`
// storage with O(1) linked instruction surgery, O(1) value aliasing, and zero-copy pool views.

/// Metadata for a single SSA value (`ValId`).
export struct ValInfo {
    /// Value type (`I32`, `I64`, `F32`, `F64`, `V128`, `Ref`).
    export ty: IrType
    /// Basic block in which this value is defined.
    export def_block: BlockId
    /// Defining instruction ID, or `NoInst` if this value is a block parameter.
    export def_inst: InstId
    /// Index of this value within its defining block's params (`def_inst == NoInst`) or instruction's results.
    export result_idx: u16
    /// Current use count across live instructions and terminators (refreshed by `RecomputeUseCounts`).
    export use_count: u32
    /// Forwarding alias set during optimization passes (`NoVal` when unaliased; compacted by `ApplyAliases`).
    export alias: ValId
}

/// Compact SSA instruction stored in `Func.insts` and doubly linked inside its owning `Block`.
export struct Inst {
    /// Operation code.
    export op: IrOp
    /// Primary result type (`Void` for void ops; first result's type for multi-value calls).
    export ty: IrType
    /// Bitmask of `InstFlag*` properties.
    export flags: u16
    /// Owning basic block (`NoBlock` when unlinked/dead).
    export block: BlockId
    /// Previous instruction in `block`, or `NoInst`.
    export prev: InstId
    /// Next instruction in `block`, or `NoInst`.
    export next: InstId
    /// Offset into `Func.args_pool` for this instruction's input operands.
    export args_off: u32
    /// Number of input operands in `Func.args_pool`.
    export args_len: u16
    /// Number of additional results beyond `result` (non-zero only for multi-value `Call`/`CallIndirect`).
    export results_extra_len: u16
    /// Offset into `Func.extra_results_pool` for results `1..results_extra_len`.
    export results_extra_off: u32
    /// Primary result `ValId`, or `NoVal` if `ty == IrType.Void`.
    export result: ValId
    /// Secondary 32-bit immediate (align/mem_idx/lane/sub, table_dst, scale, type_idx).
    export imm2: u32
    /// Primary 64-bit immediate (i32/i64/f32/f64 bits, mem_offset, global/func/table/type idx, const128_id, simd_sub).
    export imm: u64
}

/// One target entry of a `br_table` jump table, carrying target block and branch-argument slice.
export struct JumpTableEntry {
    /// Destination basic block.
    export target: BlockId
    /// Offset into `Func.args_pool` for destination block-parameter arguments.
    export args_off: u32
    /// Number of branch arguments passed to `target`.
    export args_len: u16
}

/// Jump table descriptor referenced by `Term.BrTable`.
export struct JumpTable {
    /// Offset into `Func.jt_entries` for indexed entries `0..entries_len-1`.
    export entries_off: u32
    /// Number of indexed jump-table entries (excluding `default_entry`).
    export entries_len: u32
    /// Default target taken when `index >= entries_len`.
    export default_entry: JumpTableEntry
}

/// Basic-block terminator instruction.
export enum Term {
    /// Unset terminator (valid only while block is actively under construction).
    None
    /// Unconditional branch to `target` passing `args_pool[args_off..args_off+args_len]`.
    Jump(target: BlockId, args_off: u32, args_len: u16)
    /// Conditional branch on `cond != 0` (`I32`).
    BrIf(
        cond: ValId,
        then_blk: BlockId,
        then_args_off: u32,
        then_args_len: u16,
        else_blk: BlockId,
        else_args_off: u32,
        else_args_len: u16,
    )
    /// Fused 32-bit integer compare-and-branch (`lhs cc rhs`).
    BrCmpI32(
        cc: u8,
        lhs: ValId,
        rhs: ValId,
        then_blk: BlockId,
        then_args_off: u32,
        then_args_len: u16,
        else_blk: BlockId,
        else_args_off: u32,
        else_args_len: u16,
    )
    /// Fused 64-bit integer compare-and-branch (`lhs cc rhs`).
    BrCmpI64(
        cc: u8,
        lhs: ValId,
        rhs: ValId,
        then_blk: BlockId,
        then_args_off: u32,
        then_args_len: u16,
        else_blk: BlockId,
        else_args_off: u32,
        else_args_len: u16,
    )
    /// Indexed multi-way branch (`br_table`) using `Func.jump_tables[jt_id]`.
    BrTable(index: ValId, jt_id: JumpTableId)
    /// Function return with 0, 1, or N values in `args_pool[vals_off..vals_off+vals_len]`.
    Return(vals_off: u32, vals_len: u16)
    /// Direct tail call `return_call func_idx`.
    ReturnCall(func_idx: u32, args_off: u32, args_len: u16)
    /// Indirect tail call `return_call_indirect type_idx table_idx`.
    ReturnCallIndirect(type_idx: u32, table_idx: u32, callee: ValId, args_off: u32, args_len: u16)
    /// Unconditional WebAssembly trap (`Trap*` kind).
    Trap(trap_kind: u8)
}

/// Basic block in SSA-with-block-parameters form.
export struct Block {
    /// Offset into `Func.param_pool` for this block's SSA parameters.
    export params_off: u32
    /// Number of SSA block parameters.
    export params_len: u16
    /// Allocated capacity of this block's slice inside `Func.param_pool`.
    export params_cap: u16
    /// First instruction in this block's doubly linked list, or `NoInst`.
    export first_inst: InstId
    /// Last instruction in this block's doubly linked list, or `NoInst`.
    export last_inst: InstId
    /// Number of live instructions currently linked in this block.
    export inst_count: u32
    /// Offset into `Func.pred_pool` for predecessor block IDs.
    export preds_off: u32
    /// Number of incoming predecessor edges (counting multiplicity).
    export preds_len: u32
    /// Offset into `Func.succ_pool` for successor block IDs.
    export succs_off: u32
    /// Number of outgoing successor edges (counting multiplicity).
    export succs_len: u32
    /// Block terminator.
    export term: Term
    /// True iff this block is the header of at least one natural loop.
    export is_loop_header: bool
    /// Natural loop nesting depth (`0` outside loops).
    export loop_depth: u16
    /// Enclosing innermost loop header block ID, or `NoBlock` outside loops.
    export loop_header: BlockId
    /// Immediate dominator (`EntryBlock` for entry, `NoBlock` for unreachable/dead).
    export idom: BlockId
    /// Position in `Func.rpo_order`, or `NoIndex` if unreachable.
    export rpo_index: u32
    /// Dominator-tree DFS entry timestamp for O(1) dominance queries.
    export dom_pre: u32
    /// Dominator-tree DFS exit timestamp for O(1) dominance queries.
    export dom_post: u32
    /// True iff this block has been pruned/merged and removed from the CFG.
    export dead: bool
}

/// Arena-allocated SSA function IR for WebAssembly Core 2.0 + SIMD128.
export view struct Func {
    /// Module-level function index (including imported functions).
    export func_idx: u32
    /// Zero-based index into `WasmModule.codes`.
    export defined_func_idx: u32
    /// Index into `WasmModule.types` for this function's signature.
    export type_idx: u32
    /// Wasm parameter types (matching `EntryBlock` params `0..param_types.Len()-1`).
    export param_types: List[IrType]
    /// Wasm result types (matching every `Term.Return`).
    export result_types: List[IrType]
    /// Basic block pool (`blocks[0]` is `EntryBlock`).
    export blocks: List[Block]
    /// Instruction pool.
    export insts: List[Inst]
    /// SSA value metadata pool.
    export values: List[ValInfo]
    /// Flat operand pool for instructions, terminators, and jump-table entries.
    export args_pool: List[ValId]
    /// Flat pool for results `1..N-1` of multi-value calls.
    export extra_results_pool: List[ValId]
    /// Flat pool for basic-block SSA parameter lists.
    export param_pool: List[ValId]
    /// Flat pool for predecessor block lists (rebuilt by `RebuildEdges`).
    export pred_pool: List[BlockId]
    /// Flat pool for successor block lists (rebuilt by `RebuildEdges`).
    export succ_pool: List[BlockId]
    /// 128-bit constant pool (`v128.const` and `i8x16.shuffle` masks).
    export consts128: List[Const128]
    /// Jump table descriptors for `Term.BrTable`.
    export jump_tables: List[JumpTable]
    /// Jump table target entries referenced by `jump_tables`.
    export jt_entries: List[JumpTableEntry]
    /// Reachable blocks in reverse post-order (populated by `ComputeCfg`).
    export rpo_order: List[BlockId]
    /// True when compiled targeting 10 GiB guard-region memory 0.
    export guarded_memory: bool
    /// Configured maximum pages for memory 0.
    export mem0_max_pages: u32
    /// Per-function instruction budget ceiling.
    export max_insts: u32
    /// Per-function basic-block budget ceiling.
    export max_blocks: u32
    // Backing compile arena (shared ref for scratch allocations in verifier/passes).
    arena: &Arena
}

/// Allocates an empty `Func` inside arena `a` with an empty `EntryBlock` (block 0).
export Func.New(
    a: &Arena,
    func_idx: u32,
    defined_func_idx: u32,
    type_idx: u32,
    opts: BuildOptions,
): WasmIrError!Func from a {
    var f := Func(
        func_idx: func_idx,
        defined_func_idx: defined_func_idx,
        type_idx: type_idx,
        param_types: List[IrType].New(a),
        result_types: List[IrType].New(a),
        blocks: List[Block].New(a),
        insts: List[Inst].New(a),
        values: List[ValInfo].New(a),
        args_pool: List[ValId].New(a),
        extra_results_pool: List[ValId].New(a),
        param_pool: List[ValId].New(a),
        pred_pool: List[BlockId].New(a),
        succ_pool: List[BlockId].New(a),
        consts128: List[Const128].New(a),
        jump_tables: List[JumpTable].New(a),
        jt_entries: List[JumpTableEntry].New(a),
        rpo_order: List[BlockId].New(a),
        guarded_memory: opts.guarded_memory,
        mem0_max_pages: opts.mem0_max_pages,
        max_insts: if opts.max_insts > 0 { opts.max_insts } else { DefaultMaxInsts },
        max_blocks: if opts.max_blocks > 0 { opts.max_blocks } else { DefaultMaxBlocks },
        arena: a,
    )
    _ = try f.NewBlock()
    return f
}

/// Appends a fresh basic block to `self` and returns its `BlockId`.
export Func.NewBlock(mut self): WasmIrError!BlockId {
    if Cast[u32](self.blocks.Len()) >= self.max_blocks {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "basic block limit exceeded")
    }
    id := Trunc[BlockId](self.blocks.Len())
    self.blocks.Push(Block(
        params_off: 0,
        params_len: 0,
        params_cap: 0,
        first_inst: NoInst,
        last_inst: NoInst,
        inst_count: 0,
        preds_off: 0,
        preds_len: 0,
        succs_off: 0,
        succs_len: 0,
        term: Term.None,
        is_loop_header: false,
        loop_depth: 0,
        loop_header: NoBlock,
        idom: NoBlock,
        rpo_index: NoIndex,
        dom_pre: NoIndex,
        dom_post: NoIndex,
        dead: false,
    )) else {
        fail WasmIrError.Oom()
    }
    return id
}

/// Allocates a new `ValId` in `self.values`.
AllocVal(f: mut Func, ty: IrType, def_block: BlockId, def_inst: InstId, result_idx: u16): WasmIrError!ValId {
    id := Trunc[ValId](f.values.Len())
    f.values.Push(ValInfo(
        ty: ty,
        def_block: def_block,
        def_inst: def_inst,
        result_idx: result_idx,
        use_count: 0,
        alias: NoVal,
    )) else {
        fail WasmIrError.Oom()
    }
    return id
}

/// Appends a new SSA block parameter of type `ty` to block `b` and returns its `ValId`.
export Func.AddBlockParam(mut self, b: BlockId, ty: IrType): WasmIrError!ValId {
    bi := Cast[int](b)
    if bi >= self.blocks.Len() {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: b, inst: NoInst, message: "block id out of range")
    }
    if ty == IrType.Void {
        fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: b, inst: NoInst, message: "block parameter cannot be void")
    }
    cur_len := self.blocks[bi].params_len
    if cur_len == 0xFFFF {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "block parameter count overflow")
    }
    v := try AllocVal(self, ty, b, NoInst, cur_len)
    if cur_len < self.blocks[bi].params_cap {
        slot := Cast[int](self.blocks[bi].params_off) + Cast[int](cur_len)
        self.param_pool[slot] = v
        self.blocks[bi].params_len = cur_len + 1
        return v
    }
    new_cap: u32 = if self.blocks[bi].params_cap == 0 { 4 } else { u32(self.blocks[bi].params_cap) * 2 }
    capped_u16: u16 = if new_cap > 0xFFFF { 0xFFFF } else { Trunc[u16](new_cap) }
    new_off := Trunc[u32](self.param_pool.Len())
    old_off := Cast[int](self.blocks[bi].params_off)
    for k in 0..Cast[int](cur_len) {
        old_v := self.param_pool[old_off + k]
        self.param_pool.Push(old_v) else { fail WasmIrError.Oom() }
    }
    self.param_pool.Push(v) else { fail WasmIrError.Oom() }
    for _ in Cast[int](cur_len) + 1..Cast[int](capped_u16) {
        self.param_pool.Push(NoVal) else { fail WasmIrError.Oom() }
    }
    self.blocks[bi].params_off = new_off
    self.blocks[bi].params_len = cur_len + 1
    self.blocks[bi].params_cap = capped_u16
    return v
}

/// Appends `vals` into `self.args_pool` and returns `(off, len)`.
export Func.PushArgs(mut self, vals: []ValId): WasmIrError!(off: u32, len: u16) {
    if vals.Len() == 0 {
        return (off: 0, len: 0)
    }
    if vals.Len() > 0xFFFF {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "argument list exceeds 65535 operands")
    }
    off := Trunc[u32](self.args_pool.Len())
    self.args_pool.Extend(vals) else { fail WasmIrError.Oom() }
    return (off: off, len: Trunc[u16](vals.Len()))
}

/// Interns or appends a 128-bit constant into `self.consts128` and returns its `Const128Id`.
export Func.AddConst128(mut self, c: Const128): WasmIrError!Const128Id {
    // Small linear scan deduplicates common constants (zero, splats, shuffle masks) cheaply.
    limit := if self.consts128.Len() > 64 { 64 } else { self.consts128.Len() }
    for i in 0..limit {
        if self.consts128[i].Equals(c) {
            return Trunc[Const128Id](i)
        }
    }
    id := Trunc[Const128Id](self.consts128.Len())
    self.consts128.Push(c) else { fail WasmIrError.Oom() }
    return id
}

/// Adds a jump table with `entries` and `default_entry`, returning its `JumpTableId`.
export Func.AddJumpTable(mut self, entries: []JumpTableEntry, default_entry: JumpTableEntry): WasmIrError!JumpTableId {
    off := Trunc[u32](self.jt_entries.Len())
    self.jt_entries.Extend(entries) else { fail WasmIrError.Oom() }
    id := Trunc[JumpTableId](self.jump_tables.Len())
    self.jump_tables.Push(JumpTable(
        entries_off: off,
        entries_len: Trunc[u32](entries.Len()),
        default_entry: default_entry,
    )) else {
        fail WasmIrError.Oom()
    }
    return id
}

/// Allocates a new instruction (initially unlinked) with primary result type `ty` and optional `extra_result_types`.
export Func.AllocInst(
    mut self,
    b: BlockId,
    op: IrOp,
    ty: IrType,
    flags: u16,
    args: []ValId,
    imm: u64,
    imm2: u32,
    extra_result_types: []IrType,
): WasmIrError!InstId {
    if Cast[u32](self.insts.Len()) >= self.max_insts {
        fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "instruction limit exceeded")
    }
    id := Trunc[InstId](self.insts.Len())
    arg_span := try self.PushArgs(args)
    var res_val := NoVal
    if ty != IrType.Void {
        res_val = try AllocVal(self, ty, b, id, 0)
    }
    var extra_off: u32 = 0
    var extra_len: u16 = 0
    if extra_result_types.Len() > 0 {
        if extra_result_types.Len() > 0xFFFF {
            fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "too many multi-value results")
        }
        extra_off = Trunc[u32](self.extra_results_pool.Len())
        extra_len = Trunc[u16](extra_result_types.Len())
        for i in 0..extra_result_types.Len() {
            ev := try AllocVal(self, extra_result_types[i], b, id, Trunc[u16](i + 1))
            self.extra_results_pool.Push(ev) else { fail WasmIrError.Oom() }
        }
    }
    self.insts.Push(Inst(
        op: op,
        ty: ty,
        flags: flags,
        block: NoBlock,
        prev: NoInst,
        next: NoInst,
        args_off: arg_span.off,
        args_len: arg_span.len,
        results_extra_len: extra_len,
        results_extra_off: extra_off,
        result: res_val,
        imm2: imm2,
        imm: imm,
    )) else {
        fail WasmIrError.Oom()
    }
    return id
}

/// Links an unlinked instruction `id` to the end of block `b`.
export Func.LinkInstEnd(mut self, b: BlockId, id: InstId) {
    bi := Cast[int](b)
    ii := Cast[int](id)
    last := self.blocks[bi].last_inst
    self.insts[ii].block = b
    self.insts[ii].prev = last
    self.insts[ii].next = NoInst
    if last == NoInst {
        self.blocks[bi].first_inst = id
    } else {
        self.insts[Cast[int](last)].next = id
    }
    self.blocks[bi].last_inst = id
    self.blocks[bi].inst_count += 1
}

/// Links an unlinked instruction `id` immediately before `before_id` in `before_id`'s block.
export Func.LinkInstBefore(mut self, before_id: InstId, id: InstId) {
    b := self.insts[Cast[int](before_id)].block
    bi := Cast[int](b)
    ii := Cast[int](id)
    prev := self.insts[Cast[int](before_id)].prev
    self.insts[ii].block = b
    self.insts[ii].prev = prev
    self.insts[ii].next = before_id
    self.insts[Cast[int](before_id)].prev = id
    if prev == NoInst {
        self.blocks[bi].first_inst = id
    } else {
        self.insts[Cast[int](prev)].next = id
    }
    self.blocks[bi].inst_count += 1
}

/// Unlinks `id` from its owning block without marking it dead (used by `MoveInstToBlockEnd` and `RemoveInst`).
export Func.UnlinkInst(mut self, id: InstId) {
    ii := Cast[int](id)
    b := self.insts[ii].block
    if b == NoBlock {
        return
    }
    bi := Cast[int](b)
    prev := self.insts[ii].prev
    next := self.insts[ii].next
    if prev == NoInst {
        self.blocks[bi].first_inst = next
    } else {
        self.insts[Cast[int](prev)].next = next
    }
    if next == NoInst {
        self.blocks[bi].last_inst = prev
    } else {
        self.insts[Cast[int](next)].prev = prev
    }
    self.insts[ii].block = NoBlock
    self.insts[ii].prev = NoInst
    self.insts[ii].next = NoInst
    if self.blocks[bi].inst_count > 0 {
        self.blocks[bi].inst_count -= 1
    }
}

/// Removes instruction `id` from its block and sets `InstFlagDead`.
export Func.RemoveInst(mut self, id: InstId) {
    self.UnlinkInst(id)
    self.insts[Cast[int](id)].flags = self.insts[Cast[int](id)].flags | InstFlagDead
}

/// Moves live instruction `id` to the end of `dst_blk` and updates its result `ValInfo.def_block`.
export Func.MoveInstToBlockEnd(mut self, id: InstId, dst_blk: BlockId) {
    self.UnlinkInst(id)
    self.LinkInstEnd(dst_blk, id)
    ii := Cast[int](id)
    if self.insts[ii].result != NoVal {
        self.values[Cast[int](self.insts[ii].result)].def_block = dst_blk
    }
    ex_off := Cast[int](self.insts[ii].results_extra_off)
    for k in 0..Cast[int](self.insts[ii].results_extra_len) {
        ev := self.extra_results_pool[ex_off + k]
        self.values[Cast[int](ev)].def_block = dst_blk
    }
}

/// Convenience helper: allocates and appends a single- or void-result instruction to block `b`.
export Func.AppendInst(
    mut self,
    b: BlockId,
    op: IrOp,
    ty: IrType,
    args: []ValId,
    imm: u64,
    imm2: u32,
): WasmIrError!InstId {
    empty_types: [0]IrType = []
    id := try self.AllocInst(b, op, ty, DefaultFlags(op), args, imm, imm2, empty_types[..])
    self.LinkInstEnd(b, id)
    return id
}

/// Convenience helper: allocates and appends an instruction with explicit flags to block `b`.
export Func.AppendInstFlags(
    mut self,
    b: BlockId,
    op: IrOp,
    ty: IrType,
    flags: u16,
    args: []ValId,
    imm: u64,
    imm2: u32,
): WasmIrError!InstId {
    empty_types: [0]IrType = []
    id := try self.AllocInst(b, op, ty, flags, args, imm, imm2, empty_types[..])
    self.LinkInstEnd(b, id)
    return id
}

/// Convenience helper: allocates and inserts a single- or void-result instruction immediately before `before_id`.
export Func.InsertInstBefore(
    mut self,
    before_id: InstId,
    op: IrOp,
    ty: IrType,
    args: []ValId,
    imm: u64,
    imm2: u32,
): WasmIrError!InstId {
    b := self.insts[Cast[int](before_id)].block
    empty_types: [0]IrType = []
    id := try self.AllocInst(b, op, ty, DefaultFlags(op), args, imm, imm2, empty_types[..])
    self.LinkInstBefore(before_id, id)
    return id
}

// --- Zero-Copy Slice Accessors & Queries ---

/// Returns block `b`'s SSA parameter `ValId` slice.
export Func.BlockParams(&self, b: BlockId): []ValId from self {
    blk := &self.blocks[Cast[int](b)]
    if blk.params_len == 0 {
        return NoVals
    }
    off := Cast[int](blk.params_off)
    return self.param_pool.Items()[off..off + Cast[int](blk.params_len)]
}

/// Returns block `b`'s predecessor `BlockId` slice (valid after `RebuildEdges` / `ComputeCfg`).
export Func.BlockPreds(&self, b: BlockId): []BlockId from self {
    blk := &self.blocks[Cast[int](b)]
    if blk.preds_len == 0 {
        return self.pred_pool.Items()[0..0]
    }
    off := Cast[int](blk.preds_off)
    return self.pred_pool.Items()[off..off + Cast[int](blk.preds_len)]
}

/// Returns block `b`'s successor `BlockId` slice (valid after `RebuildEdges` / `ComputeCfg`).
export Func.BlockSuccs(&self, b: BlockId): []BlockId from self {
    blk := &self.blocks[Cast[int](b)]
    if blk.succs_len == 0 {
        return self.succ_pool.Items()[0..0]
    }
    off := Cast[int](blk.succs_off)
    return self.succ_pool.Items()[off..off + Cast[int](blk.succs_len)]
}

/// Returns instruction `id`'s input operand `ValId` slice.
export Func.InstArgs(&self, id: InstId): []ValId from self {
    inst := &self.insts[Cast[int](id)]
    if inst.args_len == 0 {
        return NoVals
    }
    off := Cast[int](inst.args_off)
    return self.args_pool.Items()[off..off + Cast[int](inst.args_len)]
}

/// Returns a slice of `ValId`s from `args_pool[off..off+len]`.
export Func.ArgSlice(&self, off: u32, len: u16): []ValId from self {
    if len == 0 {
        return NoVals
    }
    s := Cast[int](off)
    return self.args_pool.Items()[s..s + Cast[int](len)]
}

/// Returns the number of SSA result values defined by instruction `id` (0, 1, or N for multi-value calls).
export Func.InstResultCount(&self, id: InstId): int {
    inst := &self.insts[Cast[int](id)]
    if inst.result == NoVal {
        return 0
    }
    return 1 + Cast[int](inst.results_extra_len)
}

/// Returns the `idx`-th result `ValId` of instruction `id`, or `NoVal` if out of range.
export Func.InstResultAt(&self, id: InstId, idx: int): ValId {
    inst := &self.insts[Cast[int](id)]
    if idx < 0 || inst.result == NoVal {
        return NoVal
    }
    if idx == 0 {
        return inst.result
    }
    ex_i := idx - 1
    if ex_i >= Cast[int](inst.results_extra_len) {
        return NoVal
    }
    return self.extra_results_pool[Cast[int](inst.results_extra_off) + ex_i]
}

/// Returns the `IrType` of SSA value `v` (`Void` if `v == NoVal`).
export Func.ValType(&self, v: ValId): IrType {
    if v == NoVal || Cast[int](v) >= self.values.Len() {
        return IrType.Void
    }
    return self.values[Cast[int](v)].ty
}

/// Returns the `JumpTableEntry` slice for indexed cases of `jt_id`.
export Func.JumpTableEntries(&self, jt_id: JumpTableId): []JumpTableEntry from self {
    jt := &self.jump_tables[Cast[int](jt_id)]
    if jt.entries_len == 0 {
        return self.jt_entries.Items()[0..0]
    }
    off := Cast[int](jt.entries_off)
    return self.jt_entries.Items()[off..off + Cast[int](jt.entries_len)]
}

/// Returns true iff block `a` dominates block `b` in O(1) using `dom_pre`/`dom_post` computed by `ComputeCfg`.
export Func.Dominates(&self, a: BlockId, b: BlockId): bool {
    if a == b {
        return true
    }
    ba := &self.blocks[Cast[int](a)]
    bb := &self.blocks[Cast[int](b)]
    if ba.dom_pre == NoIndex || bb.dom_pre == NoIndex {
        return false
    }
    return ba.dom_pre <= bb.dom_pre && bb.dom_post <= ba.dom_post
}

/// Returns the total number of live (non-dead) instructions across all non-dead blocks.
export Func.LiveInstCount(&self): u32 {
    var total: u32 = 0
    for bi in 0..self.blocks.Len() {
        if !self.blocks[bi].dead {
            total += self.blocks[bi].inst_count
        }
    }
    return total
}

/// Returns the number of live (non-dead) basic blocks.
export Func.LiveBlockCount(&self): u32 {
    var total: u32 = 0
    for bi in 0..self.blocks.Len() {
        if !self.blocks[bi].dead {
            total += 1
        }
    }
    return total
}

// --- Value Aliasing & Use-Count Maintenance ---

/// Follows alias chains from `v` to its canonical representative `ValId` (with path bound preventing cycles).
export Func.ResolveVal(&self, v: ValId): ValId {
    if v == NoVal || Cast[int](v) >= self.values.Len() {
        return v
    }
    var cur := v
    for _ in 0..64 {
        nxt := self.values[Cast[int](cur)].alias
        if nxt == NoVal || nxt == cur {
            return cur
        }
        cur = nxt
    }
    return cur
}

/// Records an SSA replacement `old_val -> new_val` (resolved transitively); callers compact via `ApplyAliases`.
export Func.SetAlias(mut self, old_val: ValId, new_val: ValId) {
    target := self.ResolveVal(new_val)
    if old_val == NoVal || target == NoVal || old_val == target {
        return
    }
    self.values[Cast[int](old_val)].alias = target
}

/// Rewrites every aliased operand in all live instructions, terminators, and jump tables, then clears all alias flags.
export Func.ApplyAliases(mut self) {
    // Rewrite every live instruction's operands in place.
    for bi in 0..self.blocks.Len() {
        if self.blocks[bi].dead {
            continue
        }
        var id := self.blocks[bi].first_inst
        for id != NoInst {
            inst := &self.insts[Cast[int](id)]
            off := Cast[int](inst.args_off)
            cnt := Cast[int](inst.args_len)
            next := inst.next
            for k in 0..cnt {
                v := self.args_pool[off + k]
                r := self.ResolveVal(v)
                if r != v {
                    self.args_pool[off + k] = r
                }
            }
            id = next
        }
        // Rewrite terminator operands and branch arguments.
        cur_term := self.blocks[bi].term
        self.blocks[bi].term = RewriteTermAliases(self, cur_term)
    }
    for vi in 0..self.values.Len() {
        self.values[vi].alias = NoVal
    }
}

// Helper: resolves all `ValId`s in a block terminator (and its jump table if `BrTable`).
RewriteTermAliases(f: mut Func, term: Term): Term {
    return match term {
        .None { Term.None }
        .Trap(trap_kind) { Term.Trap(trap_kind: trap_kind) }
        .Jump(target, args_off, args_len) {
            RewriteArgSpanAliases(f, args_off, args_len)
            Term.Jump(target: target, args_off: args_off, args_len: args_len)
        }
        .BrIf(cond, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nc := f.ResolveVal(cond)
            RewriteArgSpanAliases(f, then_args_off, then_args_len)
            RewriteArgSpanAliases(f, else_args_off, else_args_len)
            Term.BrIf(
                cond: nc,
                then_blk: then_blk,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: else_blk,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrCmpI32(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nl := f.ResolveVal(lhs)
            nr := f.ResolveVal(rhs)
            RewriteArgSpanAliases(f, then_args_off, then_args_len)
            RewriteArgSpanAliases(f, else_args_off, else_args_len)
            Term.BrCmpI32(
                cc: cc,
                lhs: nl,
                rhs: nr,
                then_blk: then_blk,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: else_blk,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrCmpI64(cc, lhs, rhs, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
            nl := f.ResolveVal(lhs)
            nr := f.ResolveVal(rhs)
            RewriteArgSpanAliases(f, then_args_off, then_args_len)
            RewriteArgSpanAliases(f, else_args_off, else_args_len)
            Term.BrCmpI64(
                cc: cc,
                lhs: nl,
                rhs: nr,
                then_blk: then_blk,
                then_args_off: then_args_off,
                then_args_len: then_args_len,
                else_blk: else_blk,
                else_args_off: else_args_off,
                else_args_len: else_args_len,
            )
        }
        .BrTable(index, jt_id) {
            ni := f.ResolveVal(index)
            jti := Cast[int](jt_id)
            off := Cast[int](f.jump_tables[jti].entries_off)
            cnt := Cast[int](f.jump_tables[jti].entries_len)
            for k in 0..cnt {
                e := f.jt_entries[off + k]
                RewriteArgSpanAliases(f, e.args_off, e.args_len)
            }
            def_e := f.jump_tables[jti].default_entry
            RewriteArgSpanAliases(f, def_e.args_off, def_e.args_len)
            Term.BrTable(index: ni, jt_id: jt_id)
        }
        .Return(vals_off, vals_len) {
            RewriteArgSpanAliases(f, vals_off, vals_len)
            Term.Return(vals_off: vals_off, vals_len: vals_len)
        }
        .ReturnCall(func_idx, args_off, args_len) {
            RewriteArgSpanAliases(f, args_off, args_len)
            Term.ReturnCall(func_idx: func_idx, args_off: args_off, args_len: args_len)
        }
        .ReturnCallIndirect(type_idx, table_idx, callee, args_off, args_len) {
            nc := f.ResolveVal(callee)
            RewriteArgSpanAliases(f, args_off, args_len)
            Term.ReturnCallIndirect(
                type_idx: type_idx,
                table_idx: table_idx,
                callee: nc,
                args_off: args_off,
                args_len: args_len,
            )
        }
    }
}

RewriteArgSpanAliases(f: mut Func, off: u32, len: u16) {
    s := Cast[int](off)
    for k in 0..Cast[int](len) {
        v := f.args_pool[s + k]
        r := f.ResolveVal(v)
        if r != v {
            f.args_pool[s + k] = r
        }
    }
}

/// Recomputes exact `ValInfo.use_count` across all live instructions and terminators.
export Func.RecomputeUseCounts(mut self) {
    for vi in 0..self.values.Len() {
        self.values[vi].use_count = 0
    }
    for bi in 0..self.blocks.Len() {
        if self.blocks[bi].dead {
            continue
        }
        var id := self.blocks[bi].first_inst
        for id != NoInst {
            off := Cast[int](self.insts[Cast[int](id)].args_off)
            cnt := Cast[int](self.insts[Cast[int](id)].args_len)
            next := self.insts[Cast[int](id)].next
            for k in 0..cnt {
                av := self.args_pool[off + k]
                BumpValUse(self, av)
            }
            id = next
        }
        cur_term := self.blocks[bi].term
        CountTermUses(self, cur_term)
    }
}

BumpValUse(f: mut Func, v: ValId) {
    if v != NoVal && Cast[int](v) < f.values.Len() {
        f.values[Cast[int](v)].use_count += 1
    }
}

BumpArgSpanUses(f: mut Func, off: u32, len: u16) {
    s := Cast[int](off)
    for k in 0..Cast[int](len) {
        av := f.args_pool[s + k]
        BumpValUse(f, av)
    }
}

CountTermUses(f: mut Func, term: Term) {
    match term {
        .None | .Trap(trap_kind: _) {}
        .Jump(target: _, args_off, args_len) {
            BumpArgSpanUses(f, args_off, args_len)
        }
        .BrIf(cond, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            BumpValUse(f, cond)
            BumpArgSpanUses(f, then_args_off, then_args_len)
            BumpArgSpanUses(f, else_args_off, else_args_len)
        }
        .BrCmpI32(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            BumpValUse(f, lhs)
            BumpValUse(f, rhs)
            BumpArgSpanUses(f, then_args_off, then_args_len)
            BumpArgSpanUses(f, else_args_off, else_args_len)
        }
        .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
            BumpValUse(f, lhs)
            BumpValUse(f, rhs)
            BumpArgSpanUses(f, then_args_off, then_args_len)
            BumpArgSpanUses(f, else_args_off, else_args_len)
        }
        .BrTable(index, jt_id) {
            BumpValUse(f, index)
            jti := Cast[int](jt_id)
            off := Cast[int](f.jump_tables[jti].entries_off)
            cnt := Cast[int](f.jump_tables[jti].entries_len)
            for k in 0..cnt {
                e := f.jt_entries[off + k]
                BumpArgSpanUses(f, e.args_off, e.args_len)
            }
            def_e := f.jump_tables[jti].default_entry
            BumpArgSpanUses(f, def_e.args_off, def_e.args_len)
        }
        .Return(vals_off, vals_len) {
            BumpArgSpanUses(f, vals_off, vals_len)
        }
        .ReturnCall(func_idx: _, args_off, args_len) {
            BumpArgSpanUses(f, args_off, args_len)
        }
        .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
            BumpValUse(f, callee)
            BumpArgSpanUses(f, args_off, args_len)
        }
    }
}
