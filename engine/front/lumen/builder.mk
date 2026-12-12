// Why: bytecode emission needs a mutable assembler that accumulates instructions, labels, side tables,
// and constants before fixing jump widths.
//
// What: LabelId, PendingSwitchCase, and CodeBuilder (New, Emit, EmitJump, EmitCondJump, EmitLoop,
// EmitForInNext, EmitSwitchTable, AddHandler, MarkSource, AddSuspend, AddCapture, MarkTdzReg, AddName,
// Build).
//
// How: collects pending instructions with label references, allocates deduplicated constants and
// feedback slots, runs monotonic iterative jump relaxation until widths stabilize, and resolves all
// side tables into an immutable CodeRecord.

import spectrum.ops
import spectrum.sem

/// Opaque label handle used for forward/backward branch targets before jump relaxation.
export struct LabelId {
    /// Index into CodeBuilder.labels.
    export id: u32
}

/// Pending switch branch case using a LabelId before jump relaxation.
export struct PendingSwitchCase {
    /// True for SwitchStr (str_atom key), false for SwitchInt / SwitchCompletion (int_key).
    export is_str: bool
    /// Integer or completion kind key when is_str is false.
    export int_key: i32
    /// Atom index key when is_str is true.
    export str_atom: u32
    /// Target label resolved to bytecode offset after jump relaxation.
    export target_label: LabelId
}

struct PendingInstr {
    op: ops.Op
    operand_count: u8
    operands: [5]Operand
    has_jump: bool
    jump_op_idx: u8
    jump_label: LabelId
    width: OperandWidth
}

struct PendingHandler {
    start_label: LabelId
    end_label: LabelId
    handler_label: LabelId
    kind: HandlerKind
}

struct PendingSource {
    instr_idx: u32
    source_pos: u32
    is_stmt: bool
}

struct PendingSuspend {
    instr_idx: u32
    bitmap_off: u32
    bitmap_bits: u16
}

struct PendingSwitch {
    const_idx: u32
    default_label: LabelId
    cases_start: int
    cases_len: int
}

/// Lumen function bytecode assembler with constant pool, table builders, and iterative jump relaxation.
export view struct CodeBuilder {
    arena: &Arena
    /// Function compilation kind.
    export kind: FunctionKind
    /// Compilation/runtime flag bits.
    export flags: u16
    /// Declared parameter count A.
    export param_count: u16
    /// Local register count.
    export local_count: u16
    /// Total register count R.
    export reg_count: u16
    /// Function.prototype.length.
    export length: u16
    /// Function name atom index.
    export name_atom: u32
    /// Source span start byte offset.
    export source_start: u32
    /// Source span byte length.
    export source_len: u32
    /// Deduplicated constant pool under construction.
    export consts: ConstPool
    /// Number of relaxation passes taken by the most recent Build() call.
    export last_relax_passes: int
    instrs: List[PendingInstr]
    labels: List[int]
    slots: List[sem.SlotKind]
    handlers: List[PendingHandler]
    sources: List[PendingSource]
    suspends: List[PendingSuspend]
    suspend_bitmaps: List[u8]
    captures: List[CaptureDesc]
    tdz_regs: List[u16]
    // The captures and names whose binding has a TDZ (MarkTdzCapture, MarkTdzName).
    tdz_caps: List[u32]
    tdz_name_marks: List[u32]
    // The names whose binding is immutable (MarkConstName; D3`).
    const_name_marks: List[u32]
    names: List[NameSlot]
    switches: List[PendingSwitch]
    switch_cases: List[PendingSwitchCase]
}

/// Creates a new CodeBuilder backed by arena `a` for a function of `kind` and `param_count` A.
export CodeBuilder.New(a: &Arena, kind: FunctionKind, param_count: u16): CodeBuilder {
    return CodeBuilder(
        arena: a,
        kind: kind,
        flags: 0,
        param_count: param_count,
        local_count: 0,
        reg_count: 0,
        length: param_count,
        name_atom: 0,
        source_start: 0,
        source_len: 0,
        consts: ConstPool.New(a),
        last_relax_passes: 0,
        instrs: List[PendingInstr].New(a),
        labels: List[int].New(a),
        slots: List[sem.SlotKind].New(a),
        handlers: List[PendingHandler].New(a),
        sources: List[PendingSource].New(a),
        suspends: List[PendingSuspend].New(a),
        suspend_bitmaps: List[u8].New(a),
        captures: List[CaptureDesc].New(a),
        tdz_regs: List[u16].New(a),
        tdz_caps: List[u32].New(a),
        tdz_name_marks: List[u32].New(a),
        const_name_marks: List[u32].New(a),
        names: List[NameSlot].New(a),
        switches: List[PendingSwitch].New(a),
        switch_cases: List[PendingSwitchCase].New(a),
    )
}

/// Sets the function flags bitmask (FlagStrict, FlagUsesThis, etc.).
export CodeBuilder.SetFlags(mut self, flags: u16) {
    self.flags = flags
}

/// Sets local and total register counts (local_count <= reg_count).
export CodeBuilder.SetRegisters(mut self, local_count: u16, reg_count: u16) {
    self.local_count = local_count
    self.reg_count = reg_count
}

/// Sets Function.prototype.length.
export CodeBuilder.SetLength(mut self, length: u16) {
    self.length = length
}

/// Sets the function name atom and source span for Function.prototype.toString.
export CodeBuilder.SetMetadata(mut self, name_atom: u32, source_start: u32, source_len: u32) {
    self.name_atom = name_atom
    self.source_start = source_start
    self.source_len = source_len
}

/// Returns the number of instructions emitted so far (used for empty-range checks).
export CodeBuilder.InstrCount(&self): int {
    return self.instrs.Len()
}

/// Allocates a feedback slot of `kind` and returns its slot index.
export CodeBuilder.AllocSlot(mut self, kind: sem.SlotKind): OutOfMemory!u32 {
    idx := Trunc[u32](self.slots.Len())
    try self.slots.Push(kind)
    return idx
}

/// Allocates a new unbound LabelId for a branch, handler, or switch target.
export CodeBuilder.NewLabel(mut self): OutOfMemory!LabelId {
    id := Trunc[u32](self.labels.Len())
    try self.labels.Push(-1)
    return LabelId(id: id)
}

/// Binds `lbl` to the current instruction index (next instruction to be emitted).
export CodeBuilder.BindLabel(mut self, lbl: LabelId): LumenError!void {
    i := Cast[int](lbl.id)
    if i < 0 || i >= self.labels.Len() {
        fail InvalidLabel
    }
    if self.labels.Items()[i] >= 0 {
        fail DuplicateLabel
    }
    self.labels.ItemsMut()[i] = self.instrs.Len()
}

/// Emits an instruction without a LabelId target (non-jump, or pre-resolved Jump operand),
/// returning its instruction index.
export CodeBuilder.Emit(mut self, op: ops.Op, operands: []Operand): LumenError!u32 {
    w := try MinInstructionWidth(op, operands)
    zero_op := Operand(kind: sem.OperandKind.None, val: 0, count: 0)
    var fixed: [5]Operand = [zero_op, zero_op, zero_op, zero_op, zero_op]
    for i in 0..operands.Len() {
        fixed[i] = operands[i]
    }
    idx := Trunc[u32](self.instrs.Len())
    try self.instrs.Push(PendingInstr(
        op: op,
        operand_count: Trunc[u8](operands.Len()),
        operands: fixed,
        has_jump: false,
        jump_op_idx: 0,
        jump_label: LabelId(id: 0),
        width: w,
    ))
    return idx
}

// Emits an instruction whose Jump operand at `jump_pos` targets `target_label`.
CodeBuilder.EmitWithLabel(
    mut self,
    op: ops.Op,
    operands: []Operand,
    jump_pos: u8,
    target_label: LabelId,
): LumenError!u32 {
    lid := Cast[int](target_label.id)
    if lid < 0 || lid >= self.labels.Len() {
        fail InvalidLabel
    }
    w := try MinInstructionWidth(op, operands)
    zero_op := Operand(kind: sem.OperandKind.None, val: 0, count: 0)
    var fixed: [5]Operand = [zero_op, zero_op, zero_op, zero_op, zero_op]
    for i in 0..operands.Len() {
        fixed[i] = operands[i]
    }
    idx := Trunc[u32](self.instrs.Len())
    try self.instrs.Push(PendingInstr(
        op: op,
        operand_count: Trunc[u8](operands.Len()),
        operands: fixed,
        has_jump: true,
        jump_op_idx: jump_pos,
        jump_label: target_label,
        width: w,
    ))
    return idx
}

/// Emits an unconditional jump (`Jmp`) targeting `target` with iterative relaxation.
export CodeBuilder.EmitJump(mut self, target: LabelId): LumenError!u32 {
    ops_arr := [OpJump(0)]
    return try self.EmitWithLabel(ops.Op.Jmp, &ops_arr, 0, target)
}

/// Emits a conditional jump (`JmpTrue`, `JmpFalse`, `JmpNullish`, `JmpUndef`) targeting `target`.
export CodeBuilder.EmitCondJump(mut self, op: ops.Op, cond_reg: u32, target: LabelId): LumenError!u32 {
    meta := ops.OpMetaOf(op)
    if meta.operand_count != 2 || meta.operands[0] != sem.OperandKind.Reg || meta.operands[1] != sem.OperandKind.Jump {
        fail BadOperandCount
    }
    ops_arr := [OpReg(cond_reg), OpJump(0)]
    return try self.EmitWithLabel(op, &ops_arr, 1, target)
}

/// Emits a `Loop` backward jump instruction targeting `header` with feedback `slot`.
export CodeBuilder.EmitLoop(mut self, header: LabelId, slot: u32): LumenError!u32 {
    ops_arr := [OpJump(0), OpSlot(slot)]
    return try self.EmitWithLabel(ops.Op.Loop, &ops_arr, 0, header)
}

/// Emits a `ForInNext` instruction jumping to `done_target` when exhausted.
export CodeBuilder.EmitForInNext(
    mut self,
    dst: u32,
    state_reg: u32,
    done_target: LabelId,
    slot: u32,
): LumenError!u32 {
    ops_arr := [OpReg(dst), OpReg(state_reg), OpJump(0), OpSlot(slot)]
    return try self.EmitWithLabel(ops.Op.ForInNext, &ops_arr, 2, done_target)
}

/// Allocates a SwitchTable constant-pool entry whose label targets are patched after jump relaxation.
export CodeBuilder.EmitSwitchTable(
    mut self,
    default_target: LabelId,
    cases: []PendingSwitchCase,
): LumenError!u32 {
    if Cast[int](default_target.id) >= self.labels.Len() {
        fail InvalidLabel
    }
    for c in cases {
        if Cast[int](c.target_label.id) >= self.labels.Len() {
            fail InvalidLabel
        }
    }
    cases_start := self.switch_cases.Len()
    var placeholders := List[SwitchCase].New(self.arena)
    for c in cases {
        try self.switch_cases.Push(c)
        try placeholders.Push(SwitchCase(is_str: c.is_str, int_key: c.int_key, str_atom: c.str_atom, target_pc: 0))
    }
    const_idx := try self.consts.AddSwitchTable(self.arena, 0, placeholders.Items())
    try self.switches.Push(PendingSwitch(
        const_idx: const_idx,
        default_label: default_target,
        cases_start: cases_start,
        cases_len: cases.Len(),
    ))
    return const_idx
}

/// Records an exception/finally handler covering [start_lbl, end_lbl) jumping to `handler_lbl`.
export CodeBuilder.AddHandler(
    mut self,
    start_lbl: LabelId,
    end_lbl: LabelId,
    handler_lbl: LabelId,
    kind: HandlerKind,
): LumenError!void {
    if Cast[int](start_lbl.id) >= self.labels.Len() || Cast[int](end_lbl.id) >= self.labels.Len() || Cast[int](handler_lbl.id) >= self.labels.Len() {
        fail InvalidLabel
    }
    try self.handlers.Push(PendingHandler(
        start_label: start_lbl,
        end_label: end_lbl,
        handler_label: handler_lbl,
        kind: kind,
    ))
}

/// Records a source-position entry for the next instruction to be emitted.
export CodeBuilder.MarkSource(mut self, source_pos: u32, is_stmt: bool): OutOfMemory!void {
    try self.sources.Push(PendingSource(
        instr_idx: Trunc[u32](self.instrs.Len()),
        source_pos: source_pos,
        is_stmt: is_stmt,
    ))
}

/// Records a source-position entry attached to instruction index `instr_idx`.
export CodeBuilder.MarkSourceAt(mut self, instr_idx: u32, source_pos: u32, is_stmt: bool): OutOfMemory!void {
    try self.sources.Push(PendingSource(
        instr_idx: instr_idx,
        source_pos: source_pos,
        is_stmt: is_stmt,
    ))
}

/// Records a generator/async suspend point at `instr_idx` with live register indices `live_regs`.
export CodeBuilder.AddSuspend(mut self, instr_idx: u32, live_regs: []u16): OutOfMemory!u32 {
    bitmap_bits := self.reg_count
    byte_count := (Cast[int](bitmap_bits) + 7) / 8
    off := Trunc[u32](self.suspend_bitmaps.Len())
    for _ in 0..byte_count {
        try self.suspend_bitmaps.Push(0)
    }
    bm := self.suspend_bitmaps.ItemsMut()
    for r in live_regs {
        if r < bitmap_bits {
            b_idx := Cast[int](off) + (Cast[int](r) / 8)
            bit := Trunc[u8](Cast[int](r) % 8)
            bm[b_idx] = bm[b_idx] | (u8(1) << bit)
        }
    }
    s_idx := Trunc[u32](self.suspends.Len())
    try self.suspends.Push(PendingSuspend(
        instr_idx: instr_idx,
        bitmap_off: off,
        bitmap_bits: bitmap_bits,
    ))
    return s_idx
}

/// Appends a closure capture descriptor and returns its capture slot index.
export CodeBuilder.AddCapture(
    mut self,
    kind: CaptureKind,
    src_kind: CaptureSrc,
    index: u32,
): OutOfMemory!u16 {
    cap_idx := Trunc[u16](self.captures.Len())
    try self.captures.Push(CaptureDesc(kind: kind, src_kind: src_kind, index: index))
    return cap_idx
}

/// Marks register `reg` as belonging to the function's TDZ register bitmap (LV14).
export CodeBuilder.MarkTdzReg(mut self, reg: u16): OutOfMemory!void {
    try self.tdz_regs.Push(reg)
}

/// Marks capture descriptor `cap` TDZ-capable because its binding has a temporal dead zone.
export CodeBuilder.MarkTdzCapture(mut self, cap: u16): OutOfMemory!void {
    try self.tdz_caps.Push(u32(cap))
}

/// Marks `names` entry `name` TDZ-capable because its binding has a temporal dead zone.
export CodeBuilder.MarkTdzName(mut self, name: u32): OutOfMemory!void {
    try self.tdz_name_marks.Push(name)
}

/// Marks `names` entry `name` immutable: its binding is `const`, `using` or an import.
export CodeBuilder.MarkConstName(mut self, name: u32): OutOfMemory!void {
    try self.const_name_marks.Push(name)
}

/// Appends a scope/binding name metadata entry.
export CodeBuilder.AddName(mut self, atom: u32, place: NamePlace, index: u32): OutOfMemory!void {
    try self.names.Push(NameSlot(atom: atom, place: place, index: index))
}

// Validates that label `lbl` is in bounds and bound, returning its bound instruction index.
CodeBuilder.ResolveLabelInstr(&self, lbl: LabelId): LumenError!int {
    i := Cast[int](lbl.id)
    if i < 0 || i >= self.labels.Len() {
        fail InvalidLabel
    }
    pos := self.labels.Items()[i]
    if pos < 0 || pos > self.instrs.Len() {
        fail UnboundLabel
    }
    return pos
}

/// Finalizes the function by validating labels, running monotonic iterative jump relaxation,
/// emitting the bytecode stream, and resolving all side tables into an immutable CodeRecord.
export CodeBuilder.Build(mut self): LumenError!CodeRecord from self {
    if 8 + Cast[int](self.param_count) + Cast[int](self.reg_count) >= MaxFrameCells {
        fail FrameLimitExceeded
    }
    if self.local_count > self.reg_count {
        fail BadRecordHeader
    }

    n := self.instrs.Len()
    // 1. Validate all labels before relaxation.
    for i in 0..n {
        if self.instrs.Items()[i].has_jump {
            _ = try self.ResolveLabelInstr(self.instrs.Items()[i].jump_label)
        }
    }
    for h in self.handlers.Items() {
        _ = try self.ResolveLabelInstr(h.start_label)
        _ = try self.ResolveLabelInstr(h.end_label)
        _ = try self.ResolveLabelInstr(h.handler_label)
    }
    for sw in self.switches.Items() {
        _ = try self.ResolveLabelInstr(sw.default_label)
    }
    for sc in self.switch_cases.Items() {
        _ = try self.ResolveLabelInstr(sc.target_label)
    }

    // 2. Iterative monotonic jump relaxation.
    // Each jump starts at its minimum non-jump operand width and can widen at most twice
    // (Narrow -> Wide -> ExtraWide), so fixed-point convergence is guaranteed.
    var offsets := List[u32].New(self.arena)
    for _ in 0..(n + 1) {
        try offsets.Push(0)
    }
    max_passes := 2 * n + 2
    var passes := 0
    var converged := false
    for passes < max_passes {
        passes += 1
        var pc: u32 = 0
        offs_mut := offsets.ItemsMut()
        for i in 0..n {
            offs_mut[i] = pc
            ins := self.instrs.Items()[i]
            pc += InstructionSize(ins.op, ins.width)
        }
        offs_mut[n] = pc

        var grew := false
        for i in 0..n {
            ins := self.instrs.Items()[i]
            if !ins.has_jump {
                continue
            }
            target_idx := self.labels.Items()[Cast[int](ins.jump_label.id)]
            rel := i64(offsets.Items()[target_idx]) - i64(offsets.Items()[i])
            needed := try MinWidthSigned(rel)
            if OperandWidthRank(needed) > OperandWidthRank(ins.width) {
                self.instrs.ItemsMut()[i].width = needed
                grew = true
            }
        }
        if !grew {
            converged = true
            break
        }
    }
    if !converged {
        fail RelaxationOverflow
    }
    self.last_relax_passes = passes

    // 3. Emit final bytecode stream with relaxed widths and resolved jump offsets.
    var code := List[u8].New(self.arena)
    for i in 0..n {
        ins := self.instrs.Items()[i]
        var ops_buf := ins.operands
        if ins.has_jump {
            target_idx := self.labels.Items()[Cast[int](ins.jump_label.id)]
            rel := i64(offsets.Items()[target_idx]) - i64(offsets.Items()[i])
            jpos := Cast[int](ins.jump_op_idx)
            ops_buf[jpos] = OpJump(Trunc[i32](rel))
        }
        cnt := Cast[int](ins.operand_count)
        _ = try EncodeInstructionWithWidth(ins.op, ops_buf[0..cnt], ins.width, mut code)
    }

    // 4. Patch switch jump tables in the constant pool.
    for sw in self.switches.Items() {
        def_idx := self.labels.Items()[Cast[int](sw.default_label.id)]
        def_pc := offsets.Items()[def_idx]
        var resolved_cases := List[SwitchCase].New(self.arena)
        for k in 0..sw.cases_len {
            pc_case := self.switch_cases.Items()[sw.cases_start + k]
            t_idx := self.labels.Items()[Cast[int](pc_case.target_label.id)]
            t_pc := offsets.Items()[t_idx]
            try resolved_cases.Push(SwitchCase(
                is_str: pc_case.is_str,
                int_key: pc_case.int_key,
                str_atom: pc_case.str_atom,
                target_pc: t_pc,
            ))
        }
        try self.consts.PatchSwitchTable(self.arena, sw.const_idx, def_pc, resolved_cases.Items())
    }

    // 5. Resolve exception/finally handlers.
    var resolved_handlers := List[ExceptionHandler].New(self.arena)
    for h in self.handlers.Items() {
        s_idx := self.labels.Items()[Cast[int](h.start_label.id)]
        e_idx := self.labels.Items()[Cast[int](h.end_label.id)]
        h_idx := self.labels.Items()[Cast[int](h.handler_label.id)]
        try resolved_handlers.Push(ExceptionHandler(
            start_pc: offsets.Items()[s_idx],
            end_pc: offsets.Items()[e_idx],
            handler_pc: offsets.Items()[h_idx],
            kind: h.kind,
        ))
    }

    // 6. Resolve suspend table entries.
    var resolved_suspends := List[SuspendEntry].New(self.arena)
    for s in self.suspends.Items() {
        idx := Cast[int](s.instr_idx)
        if idx < 0 || idx >= n {
            fail BadRecordTable
        }
        try resolved_suspends.Push(SuspendEntry(
            suspend_pc: offsets.Items()[idx],
            resume_pc: offsets.Items()[idx + 1],
            live_bitmap_off: s.bitmap_off,
            live_bitmap_bits: s.bitmap_bits,
        ))
    }

    // 7. Build the TDZ bitmaps: R bits for the registers, one bit per capture and per name.
    var tdz_bitmap := try NewBitmap(self.arena, Cast[int](self.reg_count))
    for r in self.tdz_regs.Items() {
        if r < self.reg_count {
            SetBit(tdz_bitmap.ItemsMut(), Cast[int](r))
        }
    }
    tdz_captures := try MarksBitmap(self.arena, self.captures.Len(), self.tdz_caps.Items())
    tdz_names := try MarksBitmap(self.arena, self.names.Len(), self.tdz_name_marks.Items())
    const_names := try MarksBitmap(self.arena, self.names.Len(), self.const_name_marks.Items())

    // 8. Resolve and encode source position map. Every entry names an
    // instruction: a mark with none after it would sit at code_len, which LV15 rejects.
    var resolved_positions := List[SourceMapEntry].New(self.arena)
    for sp in self.sources.Items() {
        idx := Cast[int](sp.instr_idx)
        if idx < 0 || idx >= n {
            fail BadSourceMap
        }
        try resolved_positions.Push(SourceMapEntry(
            pc: offsets.Items()[idx],
            source_pos: sp.source_pos,
            is_stmt: sp.is_stmt,
        ))
    }
    var positions_encoded := List[u8].New(self.arena)
    try EncodeSourceMap(self.arena, resolved_positions.Items(), mut positions_encoded)

    // 9. Copy slots, captures, suspend_bitmaps, names, and consts into finalized CodeRecord.
    var final_slots := List[sem.SlotKind].New(self.arena)
    for sk in self.slots.Items() {
        try final_slots.Push(sk)
    }
    var final_sb := List[u8].New(self.arena)
    for b in self.suspend_bitmaps.Items() {
        try final_sb.Push(b)
    }
    var final_caps := List[CaptureDesc].New(self.arena)
    for c in self.captures.Items() {
        try final_caps.Push(c)
    }
    var final_names := List[NameSlot].New(self.arena)
    for nm in self.names.Items() {
        try final_names.Push(nm)
    }
    var final_consts := ConstPool.New(self.arena)
    for e in self.consts.entries.Items() {
        try final_consts.entries.Push(e)
    }
    for b in self.consts.blob.Items() {
        try final_consts.blob.Push(b)
    }

    return CodeRecord(
        kind: self.kind,
        flags: self.flags,
        param_count: self.param_count,
        local_count: self.local_count,
        reg_count: self.reg_count,
        length: self.length,
        name_atom: self.name_atom,
        source_start: self.source_start,
        source_len: self.source_len,
        code: code,
        consts: final_consts,
        slots: final_slots,
        handlers: resolved_handlers,
        suspends: resolved_suspends,
        suspend_bitmaps: final_sb,
        captures: final_caps,
        tdz_bitmap: tdz_bitmap,
        tdz_captures: tdz_captures,
        tdz_names: tdz_names,
        const_names: const_names,
        positions: resolved_positions,
        positions_encoded: positions_encoded,
        names: final_names,
    )
}

// A bitmap of `bits` bits with each mark below `bits` set.
MarksBitmap(a: &Arena, bits: int, marks: []u32): OutOfMemory!List[u8] from a {
    var bm := try NewBitmap(a, bits)
    for m in marks {
        if int(m) < bits {
            SetBit(bm.ItemsMut(), int(m))
        }
    }
    return bm
}
