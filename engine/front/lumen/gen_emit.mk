// Why: instruction emission must attach accurate source positions to throwing operations, manage
// temporary registers LIFO, and track local TDZ state.
//
// What: FnGen emission, temporary-register stack, source-position marking, and intra-block TDZ
// tracking primitives.
//
// How: routes all opcodes through OpRow to record source positions when can_throw is set,
// allocates/frees temporaries in strict LIFO order, and clears the single-register TDZ cache across
// branches.

import std.build
import spectrum.ops

// Emits `op` with `operands`; an opcode that can throw or call gets a position entry at its
// own offset, naming the node being generated.
FnGen.Op(mut self, op: ops.Op, operands: []Operand): GenError!void {
    try self.OpRow(op, ops.OpMetaOf(op).can_throw, operands)
}

// Op with the row's can-throw bit already looked up.
FnGen.OpRow(mut self, op: ops.Op, can_throw: bool, operands: []Operand): GenError!void {
    idx := try self.cb.Emit(op, operands)
    if can_throw {
        try self.cb.MarkSourceAt(idx, self.pos, false)
    }
    self.tdz_checked = NoReg
}

// Emits `op`, whose last operand is its own feedback slot (LV6), with `operands` before it: one
// row lookup gives the slot's kind and the position entry.
FnGen.Slotted(mut self, op: ops.Op, operands: mut []Operand): GenError!void {
    row := ops.OpMetaOf(op)
    operands[operands.Len() - 1] = OpSlot(try self.cb.AllocSlot(row.slot_kind))
    try self.OpRow(op, row.can_throw, operands[..])
}

// S2 to S4: a slotted opcode with that many operands before its slot; E0 to E4: an opcode
// without a slot and with that many operands.
FnGen.S2(mut self, op: ops.Op, o0: Operand, o1: Operand): GenError!void {
    var v := [o0, o1, OpSlot(0)]
    try self.Slotted(op, mut v[..])
}

FnGen.S3(mut self, op: ops.Op, o0: Operand, o1: Operand, o2: Operand): GenError!void {
    var v := [o0, o1, o2, OpSlot(0)]
    try self.Slotted(op, mut v[..])
}

FnGen.S4(mut self, op: ops.Op, o0: Operand, o1: Operand, o2: Operand, o3: Operand): GenError!void {
    var v := [o0, o1, o2, o3, OpSlot(0)]
    try self.Slotted(op, mut v[..])
}

FnGen.E0(mut self, op: ops.Op): GenError!void {
    var none_ops: [0]Operand = []
    try self.Op(op, none_ops[..])
}

FnGen.E1(mut self, op: ops.Op, o0: Operand): GenError!void {
    v := [o0]
    try self.Op(op, v[..])
}

FnGen.E2(mut self, op: ops.Op, o0: Operand, o1: Operand): GenError!void {
    v := [o0, o1]
    try self.Op(op, v[..])
}

FnGen.E3(mut self, op: ops.Op, o0: Operand, o1: Operand, o2: Operand): GenError!void {
    v := [o0, o1, o2]
    try self.Op(op, v[..])
}

FnGen.E4(mut self, op: ops.Op, o0: Operand, o1: Operand, o2: Operand, o3: Operand): GenError!void {
    v := [o0, o1, o2, o3]
    try self.Op(op, v[..])
}

// Emits a conditional jump on `reg` to `target`; JmpTrue and JmpFalse are throwing rows, so
// they get their position entry just as Op provides.
FnGen.CondJump(mut self, op: ops.Op, reg: u32, target: LabelId): GenError!void {
    idx := try self.cb.EmitCondJump(op, reg, target)
    if ops.OpMetaOf(op).can_throw {
        try self.cb.MarkSourceAt(idx, self.pos, false)
    }
}

// Emits the `Loop` back to `head` (the loop's single backward jump), a poll that can throw.
FnGen.LoopTo(mut self, head: LabelId): GenError!void {
    s := try self.cb.AllocSlot(ops.OpMetaOf(ops.Op.Loop).slot_kind)
    idx := try self.cb.EmitLoop(head, s)
    try self.cb.MarkSourceAt(idx, self.pos, false)
}

// Emits an unconditional forward jump.
FnGen.Jump(mut self, target: LabelId): GenError!void {
    _ = try self.cb.EmitJump(target)
}

// A new unbound label.
FnGen.Label(mut self): GenError!LabelId {
    return try self.cb.NewLabel()
}

// Binds `l` to the next instruction.
FnGen.Bind(mut self, l: LabelId): GenError!void {
    try self.cb.BindLabel(l)
}

// Marks a statement start at the next instruction.
FnGen.MarkStmt(mut self, pos: u32): GenError!void {
    self.pos = pos
    try self.cb.MarkSource(pos, true)
}

// Takes the next temporary register from the top of the temporary stack.
FnGen.Temp(mut self): GenError!u32 {
    r := self.temp_base + self.temp_top
    if r >= 0xFFFF {
        fail FrameLimitExceeded
    }
    self.temp_top += 1
    if self.temp_top > self.temp_max {
        self.temp_max = self.temp_top
    }
    return r
}

// Frees temporary `r`, the newest: temporaries are freed last in, first out.
FnGen.Free(mut self, r: u32) {
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT TEMP-LIFO: the generator frees the newest live temporary first.
        Assert(r + 1 == self.temp_base + self.temp_top)
    }
    self.temp_top = r - self.temp_base
}

// Frees temporary `r` and every temporary above it (a run).
FnGen.FreeFrom(mut self, r: u32) {
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT TEMP-LIFO: a run is freed whole, after everything above it.
        Assert(r >= self.temp_base && r < self.temp_base + self.temp_top)
    }
    self.temp_top = r - self.temp_base
}

// Releases `v` if it is a temporary.
FnGen.Release(mut self, v: Val) {
    if v.temp {
        self.Free(v.reg)
    }
}

// The constant-pool index of Prism atom `atom`, naming the agent's atom of the unit's AtomMap;
// the one place a name's atom constant is made.
FnGen.AtomK(mut self, atom: u32): GenError!Operand {
    return OpConst(try self.cb.consts.AddAtom(self.map.Of(atom), self.unit.atoms.Name(atom)))
}

// The int32 equal to `v`, if it is one; -0 is not (an Imm cannot hold it).
Int32Of(v: f64): ?i32 {
    if v >= -2_147_483_648.0 && v <= 2_147_483_647.0 && f64(Cast[i32](v)) == v && !(v == 0.0 && v.Bits() != 0) {
        return some(Cast[i32](v))
    }
    return none
}

// Loads the number `v` into `dst`: LdInt for an int32, else a double constant.
FnGen.LoadNumber(mut self, dst: u32, v: f64): GenError!void {
    if i := Int32Of(v) {
        try self.E2(ops.Op.LdInt, OpReg(dst), OpImm(i))
        return
    }
    k := try self.cb.consts.AddFloat(v)
    try self.E2(ops.Op.LdConst, OpReg(dst), OpConst(k))
}

// Moves `src` into `dst` unless they are the same register.
FnGen.Move(mut self, dst: u32, src: u32): GenError!void {
    if dst == src {
        return
    }
    if build.Profile != build.ProfileKind.Release {
        // Ensures LV14's dataflow converges within loop depth + 2 rounds:
        // INVARIANT LV14-MOVE: no Mov copies the hole out of a TDZ register.
        Assert(!self.MayHoldHole(src))
    }
    try self.E2(ops.Op.Mov, OpReg(dst), OpReg(src))
}

// Whether register `r` may hold the hole here: the hole carrier, or the TDZ register of a
// declaration not known to have run that no CheckTdz has just checked (checked builds only).
FnGen.MayHoldHole(&self, r: u32): bool {
    if r == self.lay.hole_reg {
        return true
    }
    base := self.lay.params + 1
    if r < base || r == self.tdz_checked || int(r - base) >= self.tdz_of.Len() {
        return false
    }
    d := self.tdz_of[int(r - base)]
    return d >= 0 && !self.inited[int(d)]
}
