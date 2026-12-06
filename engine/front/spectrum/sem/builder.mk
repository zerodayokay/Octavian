// Why: Spectrum definitions need an arena-backed builder that enforces structural, typing,
// guard-ordering, and GC-lifetime rules as steps are recorded.
//
// What: Sem (New, Reset, Begin, Operand, Slot, Case, IcCase, Otherwise, SetError, Failed, Error,
// Record, ExpectType, and step/case metadata accessors).
//
// How: allocates definition lists in the caller's arena without holding a Gen loan and checks arity,
// types, guard-before-effect ordering, and no-ref-across-collect on every Record call.

/// Spectrum definition builder backed by EvalArena() (or a test arena).
/// Holds no loan on Gen so g.Emit and g.Fail can be called while Sem lives.
export view struct Sem {
    arena: &Arena
    cur_op: int
    operand_mask: u16
    next_val: u16
    slot_kind: SlotKind
    op_meta: OperandRow
    meta_set: bool
    case_list: List[CaseRec]
    step_list: List[Step]
    fb_name: str
    has_err: bool
    err_msg: str
}

/// Creates a new Sem builder backed by arena a (pass EvalArena() in generators, sys.arena in tests).
export Sem.New(a: &Arena): Sem from a {
    return Sem(
        arena: a,
        cur_op: 0,
        operand_mask: 0,
        next_val: 1,
        slot_kind: SlotKind.None,
        op_meta: EmptyOperandRow(),
        meta_set: false,
        case_list: List[CaseRec].New(a),
        step_list: List[Step].New(a),
        fb_name: "",
        has_err: false,
        err_msg: "",
    )
}

/// Clears the builder for recording the next operation without freeing arena storage.
export Sem.Reset(mut self) {
    self.cur_op = 0
    self.operand_mask = 0
    self.next_val = 1
    self.slot_kind = SlotKind.None
    self.op_meta = EmptyOperandRow()
    self.meta_set = false
    self.case_list.Clear()
    self.step_list.Clear()
    self.fb_name = ""
    self.has_err = false
    self.err_msg = ""
}

/// Marks the builder as failed with an error message stored in the builder's arena.
export Sem.SetError(mut self, msg: str into self) {
    if !self.has_err {
        self.has_err = true
        self.err_msg = msg
    }
}

/// Returns true iff any Sem validation check failed.
export Sem.Failed(&self): bool {
    return self.has_err
}

/// Returns the recorded error message (empty if !Failed()).
export Sem.Error(&self): str from self {
    return self.err_msg
}

/// Returns the operation id passed to Begin.
export Sem.OpId(&self): int {
    return self.cur_op
}

/// Returns the declared fallback function name on Rt.
export Sem.Fallback(&self): str from self {
    return self.fb_name
}

/// Returns the recorded feedback slot kind.
export Sem.SlotKindVal(&self): SlotKind {
    return self.slot_kind
}

/// Attaches Lumen operand/verifier metadata to the current definition.
export Sem.SetMeta(mut self, row: OperandRow into self) {
    self.op_meta = row
    self.meta_set = true
}

/// Returns true iff operand metadata has been attached to the current definition.
export Sem.HasMeta(&self): bool {
    return self.meta_set
}

/// Returns the attached Lumen operand metadata row (empty row if unset).
export Sem.Meta(&self): OperandRow from self {
    return self.op_meta
}

/// Returns the slice of recorded cases.
export Sem.Cases(&self): []CaseRec from self {
    return self.case_list.Items()
}

/// Returns the slice of recorded steps across all cases.
export Sem.Steps(&self): []Step from self {
    return self.step_list.Items()
}

/// Returns the number of recorded cases.
export Sem.CaseCount(&self): int {
    return self.case_list.Len()
}

/// Returns the number of recorded steps.
export Sem.StepCount(&self): int {
    return self.step_list.Len()
}

/// Computes the union of effects across all recorded cases and the fallback.
export Sem.TotalEffects(&self): u32 {
    var acc: u32 = EffPure
    for c in self.case_list.Items() {
        acc = acc | c.effects
    }
    if self.fb_name.Len() > 0 {
        fb_eff := LookupRtEffects(self.fb_name) else { EffScript }
        acc = acc | fb_eff
    }
    return acc
}

/// Opens a definition for operation id op_id.
export Sem.Begin(mut self, op_id: int) {
    self.Reset()
    self.cur_op = op_id
}

/// Declares the value of operand `idx` of the op's Row (its index in Lumen order, the destination included;
/// 3.7), typed as a boxed Value. Consumers bind the value to that Row operand whatever order operands are declared in.
export Sem.Operand(mut self, idx: int): Val {
    if idx < 0 || idx > 15 {
        self.SetError("operand index out of range")
        return NullVal(SemType.Value, false)
    }
    // With the Row attached, the index is checked now; otherwise generation validates DeclaredOperands.
    if self.meta_set && idx >= Cast[int](self.op_meta.operand_count) {
        self.SetError("X2 violation: Operand names an operand index its Row does not have")
        return NullVal(SemType.Value, false)
    }
    id := self.next_val
    self.next_val = self.next_val +% 1
    self.operand_mask = self.operand_mask | (u16(1) << Trunc[u16](idx))
    return Val(id: id, ty: SemType.Value, is_operand: true, is_param: false, def_step: 0, operand: Trunc[u8](idx))
}

/// The Row operand indices this definition declared with Operand, bit i for operand i.
export Sem.DeclaredOperands(&self): u16 {
    return self.operand_mask
}

/// Declares the operation's feedback slot kind.
export Sem.Slot(mut self, k: SlotKind): Val {
    if self.meta_set && self.op_meta.slot_kind != k {
        self.SetError("X2 violation: Slot kind disagrees with opcode metadata")
    }
    self.slot_kind = k
    id := self.next_val
    self.next_val = self.next_val +% 1
    return Val(id: id, ty: SemType.Word, is_operand: true, is_param: false, def_step: 0, operand: NoOperand)
}

/// Opens a regular fast-path case with its human-readable name and feedback bits.
export Sem.Case(mut self, name: str into self, records: u32): Case {
    cid := Trunc[u16](self.case_list.Len())
    self.case_list.Push(CaseRec(
        name: name,
        is_ic: false,
        feedback: records,
        has_effect: false,
        last_collect_step: -1,
        effects: EffPure,
        terminated: false,
    )) else {
        self.SetError("out of memory pushing case")
        return Case(id: 0, is_ic: false)
    }
    return Case(id: cid, is_ic: false)
}

/// Opens an inline-cache case.
export Sem.IcCase(mut self, name: str into self, records: u32): Case {
    cid := Trunc[u16](self.case_list.Len())
    self.case_list.Push(CaseRec(
        name: name,
        is_ic: true,
        feedback: records,
        has_effect: false,
        last_collect_step: -1,
        effects: EffPure,
        terminated: false,
    )) else {
        self.SetError("out of memory pushing IC case")
        return Case(id: 0, is_ic: true)
    }
    return Case(id: cid, is_ic: true)
}

/// Declares the generic fallback static method name on Rt.
export Sem.Otherwise(mut self, fallback: str into self) {
    self.fb_name = fallback
}

// Checks that v has expected SemType.
Sem.ExpectType(mut self, v: Val, want: SemType, msg: str into self) {
    if v.ty != want {
        self.SetError(msg)
    }
}

// Checks exact argument count for a typed step wrapper.
Sem.ExpectArgs(mut self, args: []Val, want: int, msg: str into self): bool {
    if args.Len() != want {
        self.SetError(msg)
        return false
    }
    return true
}

// Internal helper recording a step while enforcing no steps after terminator, guards before effects, and no ref across collect.
Sem.Record(mut self, c: Case, op: StepOp, out_ty: SemType, args: []Val, name: str into self, imm: i64, eff: u32, is_param: bool): Val {
    cid := Cast[int](c.id)
    if cid < 0 || cid >= self.case_list.Len() {
        self.SetError("invalid case handle")
        return NullVal(out_ty, is_param)
    }
    cs := self.case_list.ItemsMut()
    if cs[cid].terminated {
        self.SetError("X1 violation: step recorded after case terminator")
        return NullVal(out_ty, is_param)
    }
    // Guards (including fused-guard pure steps) must precede side effects.
    if CanFailStep(op) && cs[cid].has_effect {
        self.SetError("X8 violation: guard recorded after effectful step")
        return NullVal(out_ty, is_param)
    }
    // Reference-typed Vals cannot be used after MayCollect unless they are frame operands.
    // Values produced by last_collect_step itself (def_step == last_col) are valid after the collection.
    last_col := cs[cid].last_collect_step
    if last_col >= 0 {
        for a in args {
            if IsRefType(a.ty) && !a.is_operand && Cast[int](a.def_step) < last_col {
                self.SetError("X12 violation: reference-typed Val used after MayCollect")
                return NullVal(out_ty, is_param)
            }
        }
    }
    if args.Len() > 4 {
        self.SetError("X2 violation: step accepts at most 4 arguments")
        return NullVal(out_ty, is_param)
    }
    step_idx := self.step_list.Len()
    id := self.next_val
    self.next_val = self.next_val +% 1
    res := Val(id: id, ty: out_ty, is_operand: false, is_param: is_param, def_step: Trunc[u16](step_idx), operand: NoOperand)
    zero_v := NullVal(SemType.Value, false)
    var packed: [4]Val = [zero_v, zero_v, zero_v, zero_v]
    n := args.Len()
    var i: int = 0
    for i < n {
        packed[i] = args[i]
        i = i + 1
    }
    self.step_list.Push(Step(
        case_id: c.id,
        op: op,
        result: res,
        args: packed,
        arg_count: Trunc[u8](n),
        name: name,
        imm: imm,
        effects: eff,
    )) else {
        self.SetError("out of memory pushing step")
        return res
    }
    cs[cid].effects = cs[cid].effects | eff
    if (eff & EffGuardBarrier) != 0 {
        cs[cid].has_effect = true
    }
    if (eff & EffMayCollect) != 0 {
        cs[cid].last_collect_step = step_idx
    }
    return res
}
