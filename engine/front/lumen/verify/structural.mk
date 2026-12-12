// Why: executing unverified bytecode is unsafe; every record must pass header bounds, instruction
// decoding, register/slot/constant bounds, and isolation rules first.
//
// What: Verifier structural pass methods (CheckHeader, ScanCode, CheckReg, CheckRegRun, CheckConst,
// CheckSlot, CheckIsolatedInstr).
//
// How: validates header invariants (LV1), performs one linear instruction scan checking LV2 and
// LV4-LV9, and queues jump targets and closure sites for table verification.

import lumen
import lumen.rows
import spectrum.ops
import spectrum.sem

// LV1: A, R, every count and offset lie inside the record, and the frame of 8 + A + R cells is
// below the per-frame cap.
Verifier.CheckHeader(mut self, rec: &lumen.CodeRecord): Rejected!void {
    r := int(rec.reg_count)
    n := rec.code.Len()
    if rec.FrameCells() >= lumen.MaxFrameCells || rec.local_count > rec.reg_count || n == 0 || n > 0xFFFF_FFFF {
        try self.Reject(Rule.HeaderBounds, 0)
        return
    }
    // The TDZ set is a bitmap of exactly R bits (2.1), with no bit at or above R.
    tdz := rec.tdz_bitmap.Items()
    if tdz.Len() != (r + 7) / 8 || (r % 8 != 0 && tdz[tdz.Len() - 1] >> (r % 8) != 0) {
        try self.Reject(Rule.HeaderBounds, 0)
        return
    }
    if rec.captures.Len() > 0xFFFF {
        try self.Reject(Rule.HeaderBounds, 0)
        return
    }
    is_isolated := (rec.flags & lumen.FlagIsolated) != 0
    if is_isolated {
        match rec.kind {
            .Script | .Module | .StaticBlock | .FieldInit | .BaseCtor | .DerivedCtor {
                try self.Reject(Rule.FunctionKind, 0)
                return
            }
            _ {}
        }
        if (rec.flags & (lumen.FlagUsesDynEnv | lumen.FlagNeedsHomeObject | lumen.FlagHasDirectEval)) != 0 {
            try self.Reject(Rule.FunctionKind, 0)
            return
        }
    }
    for cap in rec.captures.Items() {
        if cap.kind == lumen.CaptureKind.ImportCell || cap.src_kind == lumen.CaptureSrc.ImportCell {
            if !is_isolated || cap.kind != lumen.CaptureKind.ImportCell || cap.src_kind != lumen.CaptureSrc.ImportCell {
                try self.Reject(Rule.Captures, 0)
                return
            }
            ce := rec.consts.Get(cap.index) else {
                try self.Reject(Rule.TableIndexes, 0)
                return
            }
            if ce.tag != lumen.ConstTag.ImportCell {
                try self.Reject(Rule.Constants, 0)
                return
            }
        }
    }
    blob_len := rec.consts.blob.Len()
    for e in rec.consts.entries.Items() {
        if int(e.blob_off) + int(e.blob_len) > blob_len {
            try self.Reject(Rule.HeaderBounds, 0)
            return
        }
    }
    bitmap_len := rec.suspend_bitmaps.Len()
    for s in rec.suspends.Items() {
        if int(s.live_bitmap_off) + (int(s.live_bitmap_bits) + 7) / 8 > bitmap_len {
            try self.Reject(Rule.HeaderBounds, s.suspend_pc)
            return
        }
    }
}

// Resets the per-record state: the structural pass's fields and buffers, the TDZ map, and LV14's
// round counts, which stay 0 when the record skips LV14.
Verifier.ResetScan(mut self, rec: &lumen.CodeRecord): OutOfMemory!void {
    n := rec.code.Len()
    self.frame = 1 + i64(rec.param_count) + i64(rec.reg_count)
    self.kind_bit = lumen.FunctionKindBit(rec.kind)
    self.strict = rec.flags & lumen.FlagStrict != 0
    self.flow.rounds = 0
    self.flow.bound = 0
    try Refill(mut self.starts, WordsFor(n), 0)
    try Refill(mut self.leaders, WordsFor(n), 0)
    try Refill(mut self.slot_used, WordsFor(rec.slots.Len()), 0)
    try Refill(mut self.const_used, WordsFor(rec.consts.Len()), 0)
    self.targets.Clear()
    self.sites.Clear()
    self.site_reads.Clear()
    self.site_read_end.Clear()
    self.seen_suspends.Clear()
    self.has_loop = false
    try self.tdz.Build(rec)
    try self.cells.Build(rec, self.frame)
}

// LV2 and LV4 to LV9: decodes every instruction from 0 to code_len once. Every byte belongs to
// exactly one instruction (each decode starts where the last one ended), and the last
// instruction cannot fall through.
Verifier.ScanCode(mut self, rec: &lumen.CodeRecord, limits: &Limits): VerifyError!void {
    try self.ResetScan(rec)
    code := rec.code.Items()
    n := code.Len()
    // Borrow the generated table once: `&rows.OpRows[i]` would copy the row into a temporary.
    table := &rows.OpRows
    var pc := 0
    var last_term := false
    for pc < n {
        ins := lumen.DecodeInstruction(code, Trunc[u32](pc)) else {
            try self.Reject(Rule.Decoding, Trunc[u32](pc))
            return
        }
        // OCT: Break exists only in debug copies, which LV16 checks against their base.
        if ins.op == ops.Op.Break {
            try self.Reject(Rule.Decoding, ins.pc)
            return
        }
        SetBit(self.starts.ItemsMut(), pc)
        row := &table[int(OpcodeAt(code, pc))]
        try self.CheckPlacement(rec, &ins, row)
        try self.CheckOperands(rec, limits, &ins, row)
        next := pc + int(ins.len)
        if ins.op == ops.Op.Yield || ins.op == ops.Op.YieldResult || ins.op == ops.Op.Await {
            try self.seen_suspends.Push(SeenSuspend(
                pc: ins.pc,
                next_pc: Trunc[u32](next),
                index: Trunc[u32](ins.operands[2].val),
                is_yield: ins.op != ops.Op.Await,
            ))
        }
        // The instruction after a branch or a terminator starts a block (LV13, LV14).
        if next < n && (row.is_terminator || HasBranch(&ins, row)) {
            SetBit(self.leaders.ItemsMut(), next)
        }
        last_term = row.is_terminator
        pc = next
    }
    if !last_term {
        try self.Reject(Rule.Decoding, Trunc[u32](n))
    }
}

// The opcode byte of the instruction that starts at `pc`, after its prefix if it has one. `pc`
// starts an instruction LV2 decoded, so both bytes lie inside `code`.
OpcodeAt(code: []u8, pc: int): u8 {
    b := code[pc]
    return if b == lumen.PrefixWide || b == lumen.PrefixExtraWide { code[pc + 1] } else { b }
}

// Whether the instruction can transfer control other than by falling through: a Jump operand
// or a switch table (derived from single-source `ops.OpSpecs`).
HasBranch(ins: &lumen.DecodedInstr, row: &sem.OperandRow): bool {
    _ = row
    return ops.OpIsSwitch(ins.op) || ops.OpHasJump(ins.op)
}

// Whether `op` jumps through a switch-table constant (derived from single-source `ops.OpSpecs`).
IsSwitch(op: ops.Op): bool {
    return ops.OpIsSwitch(op)
}

// LV8: the opcode is allowed in the record's function kind (the row's mask) and under its flags.
Verifier.CheckPlacement(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, row: &sem.OperandRow): Rejected!void {
    module_op := ins.op == ops.Op.LdModuleVar || ins.op == ops.Op.StModuleVar || ins.op == ops.Op.ImportMeta
    in_module := rec.kind == lumen.FunctionKind.Module || (rec.flags & lumen.FlagInModule) != 0
    if !(module_op && in_module) && self.kind_bit & row.fn_mask == 0 {
        try self.Reject(Rule.FunctionKind, ins.pc)
        return
    }
    ok := match ins.op {
        // CoerceThis only in sloppy functions (the mask excludes arrows), as the first instruction.
        ops.Op.CoerceThis { !self.strict && ins.pc == 0 }
        ops.Op.CreateArgs {
            mode := ins.operands[1].val
            flags := rec.flags & lumen.FlagArgsMask
            mapped := !self.strict && rec.flags & lumen.FlagSimpleParams != 0
            if mode == i64(lumen.ArgsMapped) {
                mapped && flags == lumen.FlagArgsMapped
            } else {
                !mapped && mode == i64(lumen.ArgsUnmapped) && flags == lumen.FlagArgsUnmapped
            }
        }
        // GetSuper and SetSuper only with a home object.
        ops.Op.LdSuperBase | ops.Op.GetSuper | ops.Op.SetSuper | ops.Op.GetSuperKeyed | ops.Op.SetSuperKeyed {
            rec.flags & lumen.FlagNeedsHomeObject != 0
        }
        // Only sloppy code may introduce a with or a variable environment.
        ops.Op.PushWith | ops.Op.PushEvalScope {
            !self.strict && rec.flags & lumen.FlagUsesDynEnv != 0 && rec.flags & lumen.FlagIsolated == 0
        }
        ops.Op.InitEvalFunction {
            !self.strict && rec.kind == lumen.FunctionKind.Eval && rec.flags & lumen.FlagUsesDynEnv != 0 &&
                rec.flags & lumen.FlagIsolated == 0 && ins.operands[0].val == 1
        }
        // Dynamic name lookups/stores allowed whenever the body captures or owns a DynEnv chain,
        // including strict functions/classes lexically nested inside a sloppy `with` (O05A/O05B).
        ops.Op.LdName | ops.Op.TypeOfName | ops.Op.DeleteName | ops.Op.StName |
            ops.Op.ResolveName | ops.Op.LdResolvedName | ops.Op.StResolvedName | ops.Op.WithBaseObject | ops.Op.PushStaticScope {
            rec.flags & lumen.FlagUsesDynEnv != 0 && rec.flags & lumen.FlagIsolated == 0
        }
        // An isolated function must not perform direct module-env accesses, dynamic import, or super accesses.
        ops.Op.LdSuperConstructor | ops.Op.SuperCall | ops.Op.SuperCallSpread {
            rec.flags & lumen.FlagIsolated == 0 && (rec.kind == lumen.FunctionKind.DerivedCtor || rec.flags & lumen.FlagEvalSuperCall != 0)
        }
        ops.Op.BindThis { rec.kind == lumen.FunctionKind.DerivedCtor }
        ops.Op.LdModuleVar | ops.Op.StModuleVar | ops.Op.ModuleBody | ops.Op.ImportMeta | ops.Op.DynamicImport {
            rec.flags & lumen.FlagIsolated == 0
        }
        _ { true }
    }
    if !ok {
        try self.Reject(Rule.FunctionKind, ins.pc)
    }
}

// LV4 to LV7 and LV9 over each operand by its row kind, queueing targets and closure sites.
Verifier.CheckOperands(mut self, rec: &lumen.CodeRecord, limits: &Limits, ins: &lumen.DecodedInstr, row: &sem.OperandRow): VerifyError!void {
    for i in 0..int(ins.operand_count) {
        opr := ins.operands[i]
        v := opr.val
        match row.operands[i] {
            sem.OperandKind.Reg {
                writes := row.write_mask & (u8(1) << i) != 0
                try self.CheckReg(ins, v, writes)
                try self.CheckCellReg(ins, i, v, writes)
            }
            sem.OperandKind.RegRun {
                if v + i64(opr.count) > self.frame {
                    try self.Reject(Rule.Registers, ins.pc)
                    return
                }
            }
            sem.OperandKind.Const {
                try self.CheckConst(rec, ins, v, row.const_kinds[i])
            }
            sem.OperandKind.Slot {
                try self.CheckSlot(rec, ins, v, row.slot_kind)
            }
            sem.OperandKind.Jump {
                try self.QueueTarget(rec, ins.pc, i64(ins.pc) + v, row.is_backward_jump)
                if row.is_backward_jump {
                    self.has_loop = true
                }
            }
            sem.OperandKind.Intrinsic {
                if v >= i64(limits.intrinsics) {
                    try self.Reject(Rule.TableIndexes, ins.pc)
                    return
                }
            }
            sem.OperandKind.Capture {
                try self.CheckCapture(rec, ins, v)
                try self.CheckCellCapture(rec, ins, v)
            }
            sem.OperandKind.Index {
                if v >= IndexBound(rec, limits, ins.op) {
                    try self.Reject(Rule.TableIndexes, ins.pc)
                    return
                }
            }
            _ {}
        }
    }
    if ins.op == ops.Op.CreateArgs {
        cells := ins.operands[2]
        d := ins.operands[0].val
        expected := if ins.operands[1].val == i64(lumen.ArgsMapped) { u32(rec.param_count) } else { 0 }
        if cells.count != expected || (cells.count > 0 && (cells.val <= i64(rec.param_count) || (d >= cells.val && d < cells.val + i64(cells.count)))) {
            try self.Reject(Rule.OperandTypes, ins.pc)
        }
    }
    // LV9: `rec` names a run of three registers: iterator, next method, done (2.3).
    if rec_at := RecOperand(ins.op) {
        if ins.operands[rec_at].val + 3 > self.frame {
            try self.Reject(Rule.OperandTypes, ins.pc)
        }
    }
}

// LV4 for one Reg operand, and LV14's structural half: LdHole writes only a TDZ register.
Verifier.CheckReg(mut self, ins: &lumen.DecodedInstr, v: i64, writes: bool): Rejected!void {
    if v >= self.frame {
        try self.Reject(Rule.Registers, ins.pc)
        return
    }
    // Register 0 (`this`) is written only by BindThis and CoerceThis (whose write has no operand).
    if writes && v == 0 && ins.op != ops.Op.BindThis {
        try self.Reject(Rule.Registers, ins.pc)
        return
    }
    if ins.op == ops.Op.LdHole && self.tdz.Dense(v).IsNone() {
        try self.Reject(Rule.Tdz, ins.pc)
    }
}

// LV5: the index lies inside the pool and names the kind the row requires. A function constant
// is a closure site, whose captures LV12 checks once the walk is done; a switch table's targets
// are queued for LV3 and LV13.
Verifier.CheckConst(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, v: i64, want: sem.ConstKind): VerifyError!void {
    e := rec.consts.Get(Trunc[u32](v)) else {
        try self.Reject(Rule.Constants, ins.pc)
        return
    }
    if !lumen.ConstTagMatches(e.tag, want) {
        try self.Reject(Rule.Constants, ins.pc)
        return
    }
    if e.tag != lumen.ConstTag.Function && e.tag != lumen.ConstTag.SwitchTable {
        return
    }
    // A function or switch-table constant is named by one instruction: the generator makes one
    // per site, and a second use would make LV12's, LV14's and the switch edges' cost grow
    // with uses times table size instead of with the record.
    c := int(v)
    if HasBit(self.const_used.Items(), c) {
        try self.Reject(Rule.Constants, ins.pc)
        return
    }
    SetBit(self.const_used.ItemsMut(), c)
    if e.tag == lumen.ConstTag.SwitchTable {
        try self.QueueSwitchTargets(rec, ins, e)
    } else {
        try self.sites.Push(ClosureSite(pc: ins.pc, fn_index: e.u32_a))
    }
}

// LV6: the slot lies inside the slot array, has the opcode's kind, and no other instruction
// uses it, so each site has its own ledger.
Verifier.CheckSlot(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, v: i64, want: sem.SlotKind): Rejected!void {
    if v >= i64(rec.slots.Len()) {
        try self.Reject(Rule.Slots, ins.pc)
        return
    }
    s := int(v)
    if rec.slots.Items()[s] != want || HasBit(self.slot_used.Items(), s) {
        try self.Reject(Rule.Slots, ins.pc)
        return
    }
    SetBit(self.slot_used.ItemsMut(), s)
}

// LV7: the capture lies inside the closure's captured slots; LdCapture names a value capture,
// and the cell opcodes a cell capture.
Verifier.CheckCapture(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, v: i64): Rejected!void {
    if v >= i64(rec.captures.Len()) {
        try self.Reject(Rule.TableIndexes, ins.pc)
        return
    }
    kind := rec.captures.Items()[int(v)].kind
    is_isolated := (rec.flags & lumen.FlagIsolated) != 0
    ok := match ins.op {
        ops.Op.LdCapture { kind == lumen.CaptureKind.Value }
        ops.Op.LdCell | ops.Op.StCell | ops.Op.StCellChecked { kind == lumen.CaptureKind.Cell }
        ops.Op.LdCellChecked {
            kind == lumen.CaptureKind.Cell || (is_isolated && kind == lumen.CaptureKind.ImportCell)
        }
        _ { true }
    }
    if !ok {
        try self.Reject(Rule.TableIndexes, ins.pc)
    }
}

// The exclusive bound of an `Index` operand of `op`: its per-function or per-realm table.
IndexBound(rec: &lumen.CodeRecord, limits: &Limits, op: ops.Op): i64 {
    return match op {
        ops.Op.CallRuntime { i64(limits.runtime_fns) }
        ops.Op.LdModuleVar | ops.Op.StModuleVar { i64(limits.module_vars) }
        ops.Op.ThrowConstAssign | ops.Op.ThrowTypeError | ops.Op.ThrowReferenceError { i64(limits.messages) }
        ops.Op.Yield | ops.Op.YieldResult | ops.Op.Await { i64(rec.suspends.Len()) }
        _ { 0 }
    }
}

// The operand index of the three-register `rec` run of an iteration opcode, if it has one.
RecOperand(op: ops.Op): ?int {
    return match op {
        ops.Op.GetIterator | ops.Op.GetAsyncIterator | ops.Op.IterClose | ops.Op.IterCloseQuiet { some(0) }
        ops.Op.IterNext { some(1) }
        _ { none }
    }
}

// Whether `op` writes its whole `rec` run rather than reading it.
WritesRec(op: ops.Op): bool {
    return op == ops.Op.GetIterator || op == ops.Op.GetAsyncIterator
}
