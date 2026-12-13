// Why: Drives stepped Helios IR graph construction over Lumen bytecode blocks in reverse post-order and cleans up unreachable blocks and trivial phis.
// What: `BuildLowering`, `BuildGeneric`, `BuildPass[L, V]` (`New`, `Builder`, `BuilderMut`, `SteppedPass`), and `BuildTrivialPhi`.
// How: Steps through prepass scanning, RPO block lowering via `BuildLowering` (emitting `Unreached` exits for cold blocks and generic calls for fallback ops), unreachable block pruning, and iterative trivial-phi elimination.

import helios_ir
import layout
import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops

/// Lowering hook invoked once per bytecode except for driver-owned control ops
/// control ops it lowers itself (`Jmp`, `Loop`, `Return`, `Nop`). It appends to `b.Block()` (and may end it and
/// continue in blocks of its own, leaving `b.Block()` the one the bytecode's successor continues from), reads
/// registers with `b.Reg`, writes them with `b.SetReg`, makes calls with `b.Call` and guards with `b.Speculate`.
/// For a conditional jump (`JmpTrue`, `JmpFalse`, `JmpNullish`, `JmpUndef`) it returns the `Bit` node that is 1
/// when the jump is taken; otherwise `helios_ir.NoNode`.
export interface BuildLowering {
    /// Lowers instruction `ins` at `b`'s current block.
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId
}

/// The stub lowering: every bytecode but a conditional jump's test is the generic call of its Spectrum operation.
export struct BuildGeneric {
    /// Unused; a lowering of no state.
    export unused: u8
}

// The phases of a build.
enum BldPhase {
    Leaders
    Blocks
    Live
    Rows
    Order
    Build
    Unreachable
    Phis
    Done
}

/// Graph building as a stepped pass: one unit is one instruction scanned, one block of a liveness sweep,
/// one bytecode lowered, or one phi examined (the reverse post-order and the unreachable-block sweep, each
/// O(blocks), are one unit). The builder `b` must have entered its entry block (`EnterDefault`,
/// or `Enter` with the cursor filled) before the first step; the build starts at the bytecode block holding
/// `start_pc` (0, or an OSR loop header, or a resume point).
export view struct BuildPass[L: BuildLowering, V: ValidityCells] {
    arena: &Arena
    b: Builder
    lower: L
    cells: V
    start_pc: u32
    phase: BldPhase
    cursor: int
    pc: u32
    grew: bool
    k: int
}

/// The pass for builder `b` with hook `lower` and cells `cells`, scratch in `a`.
export BuildPass[L, V].New(a: &Arena, b: Builder, lower: L, cells: V, start_pc: u32): BuildPass[L, V] from a, b, lower, cells {
    return BuildPass[L, V](arena: a, b: b, lower: lower, cells: cells, start_pc: start_pc, phase: BldPhase.Leaders, cursor: 0, pc: 0, grew: false, k: -1)
}

/// The builder: its `deps`, ledger record, marks and handler blocks once the pass is done.
export BuildPass[L, V].Builder(&self): &Builder from self {
    return &self.b
}

/// The builder, for a lowering that runs after the pass (an inliner continuing in the caller).
export BuildPass[L, V].BuilderMut(mut self): mut Builder from self {
    return mut self.b
}

impl[L: BuildLowering, V: ValidityCells] SteppedPass for BuildPass[L, V] {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if self.phase == BldPhase.Done {
                return StepResult.Done
            }
            try self.Unit(g)
            left -= 1
        }
        return if self.phase == BldPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// One unit of work in the current phase.
BuildPass[L, V].Unit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    rec := self.b.input.rec
    match self.phase {
        .Leaders {
            if self.cursor == 0 && self.pc == 0 {
                try self.b.cfg.BeginLeaders(rec)
            }
            self.pc = try self.b.cfg.LeaderStep(rec, self.pc)
            self.cursor += 1
            if int(self.pc) >= rec.code.Len() {
                try self.b.cfg.FinishLeaders()
                self.Next(BldPhase.Blocks)
            }
        }
        .Blocks {
            try self.b.cfg.BlockStep(&self.b.input, self.b.frame.code, self.cursor)
            self.cursor += 1
            if self.cursor == self.b.cfg.pcs.Len() {
                try self.b.cfg.FinishBlocks(rec)
                self.Next(BldPhase.Live)
                self.cursor = self.b.cfg.BlockCount() - 1
            }
        }
        .Live {
            // Sweeps run from the last block to the first, since most edges run forward; a sweep that grew
            // nothing ends the phase.
            if self.b.cfg.LiveStep(self.cursor) {
                self.grew = true
            }
            self.cursor -= 1
            if self.cursor < 0 {
                if self.grew {
                    self.grew = false
                    self.cursor = self.b.cfg.BlockCount() - 1
                } else {
                    self.Next(BldPhase.Rows)
                }
            }
        }
        .Rows {
            try self.RowsUnit(rec)
        }
        .Order {
            try self.Begin(g)
            self.Next(BldPhase.Build)
        }
        .Build {
            try self.BuildUnit(g)
        }
        .Unreachable {
            try BldRemoveUnreachable(g, self.arena)
            self.Next(BldPhase.Phis)
        }
        .Phis {
            try self.PhiUnit(g)
        }
        .Done {}
    }
}

// One instruction of the live table: each block's rows from its live-out back to its first instruction.
BuildPass[L, V].RowsUnit(mut self, rec: &lumen.CodeRecord): layout.CompileError!void {
    b := Trunc[u32](self.cursor)
    if self.k < 0 {
        self.k = self.b.cfg.RowsBegin(b) - 1
    }
    try self.b.cfg.RowStep(rec, b, self.k)
    self.k -= 1
    if self.k < 0 {
        self.cursor += 1
        if self.cursor == self.b.cfg.BlockCount() {
            self.Next(BldPhase.Order)
        }
    }
}

// Moves to `phase` with its cursor at 0.
BuildPass[L, V].Next(mut self, phase: BldPhase) {
    self.phase = phase
    self.cursor = 0
    self.k = -1
}

// The reverse post-order from the start block, the per-block tables, and the edge from the entry block into the
// start block.
BuildPass[L, V].Begin(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    start := self.b.cfg.BlockOf(self.start_pc)
    if start == BuildNoBc || self.b.cfg.StartPc(start) != self.start_pc || self.b.cur == helios_ir.NoBlock {
        fail BldBad()
    }
    try self.b.cfg.Order(self.arena, start)
    nb := self.b.cfg.BlockCount()
    try BldFill(mut self.b.bc_ir, nb, helios_ir.NoBlock)
    try BldFill(mut self.b.bc_vals, nb, BuildNoBc)
    try BldFill(mut self.b.bc_state, nb, BldNotYet)
    try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, &[start])
}

// One bytecode of the block at the cursor of the reverse post-order, or the block's entry.
BuildPass[L, V].BuildUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    rpo := self.b.cfg.Rpo()
    if self.cursor == rpo.Len() {
        cleanup := self.b.frame.ret_block == helios_ir.NoBlock
        self.Next(if cleanup { BldPhase.Unreachable } else { BldPhase.Done })
        return
    }
    t := rpo[self.cursor]
    if self.k < 0 {
        // A block no edge reached (its predecessors all exited) is not built, and no edge may reach it later.
        if self.b.bc_ir[int(t)] == helios_ir.NoBlock {
            self.b.bc_state[int(t)] = BldPassed
            self.cursor += 1
            return
        }
        try self.b.EnterBc(g, t)
        if self.b.cfg.NeverRan(t) && !self.b.cfg.HeldUnreached(t) {
            try self.UnreachedExit(g, t)
            self.cursor += 1
            return
        }
        self.k = 0
    }
    n := self.b.cfg.Pcs(t).Len()
    pc := self.b.cfg.Pcs(t)[self.k]
    ins := lumen.DecodeInstruction(BldCode(&self.b), pc) else { fail BldBad() }
    try self.b.BeginBytecode(&*g, self.k, pc)
    self.b.no_next = !BldFalls(&ins)
    cond := try self.LowerOne(g, &ins)
    self.b.EndBytecode()
    if self.k == n - 1 {
        try self.EndBlock(g, t, &ins, cond)
        self.k = -1
        self.cursor += 1
        return
    }
    self.k += 1
}

// The bytecode of the builder's record.
BldCode(b: &Builder): []u8 from b {
    return b.input.rec.code.Items()
}

// Emits an `Unreached` exit for cold block `t`, whose sites never ran: an `Exit` at the block's start, with the site of its
// first site, so the shim records the ledger bit there.
BuildPass[L, V].UnreachedExit(mut self, g: mut helios_ir.Graph, t: u32): layout.CompileError!void {
    pc := self.b.cfg.StartPc(t)
    try self.b.BeginBytecode(&*g, 0, pc)
    fs := try self.b.EagerState(g)
    x := try g.SetExit(self.b.cur, helios_ir.CheckKind.Unreached, fs)
    try g.SetSite(x, self.b.frame.code, self.b.cfg.FirstSite(t))
    self.b.cur = helios_ir.NoBlock
}

// Lowers one bytecode: the hook, but for the control ops the driver lowers alone.
BuildPass[L, V].LowerOne(mut self, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    return match ins.op {
        ops.Op.Jmp | ops.Op.Loop | ops.Op.Return | ops.Op.Nop | ops.Op.SwitchInt { helios_ir.NoNode }
        ops.Op.BindThis | ops.Op.CoerceThis {
            // OCT: both write register 0; CoerceThis's destination is implicit.
            fail BldUnsupported()
        }
        _ { try self.lower.Lower(mut self.b, g, &self.cells, ins) }
    }
}

// Ends bytecode block `t`, whose last instruction is `ins` (`cond` its jump test), by its control op.
BuildPass[L, V].EndBlock(mut self, g: mut helios_ir.Graph, t: u32, ins: &lumen.DecodedInstr, cond: helios_ir.NodeId): layout.CompileError!void {
    if self.b.cur == helios_ir.NoBlock {
        fail BldBad()
    }
    if ins.op == ops.Op.SwitchInt {
        try self.EndSwitchInt(g, t, ins)
        return
    }
    // The successors, copied out of the prepass (a block ending in one of the ops below has at most two).
    ns := self.b.cfg.Succs(t).Len()
    if ns > 2 {
        fail BldBad()
    }
    var two: [2]u32 = [BuildNoBc, BuildNoBc]
    for i in 0..ns {
        two[i] = self.b.cfg.Succs(t)[i]
    }
    succs := two[0..ns]
    match ins.op {
        ops.Op.Jmp {
            try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, &[succs[0]])
        }
        ops.Op.JmpTrue | ops.Op.JmpFalse | ops.Op.JmpNullish | ops.Op.JmpUndef {
            // The successors are the fall-through, then the target.
            if cond == helios_ir.NoNode || succs.Len() != 2 {
                fail BldBad()
            }
            try self.b.EndTo(g, helios_ir.Op.Branch, &[cond], &[succs[1], succs[0]])
        }
        ops.Op.Loop {
            try self.BackEdge(g, t)
        }
        ops.Op.Return {
            try self.EndReturn(g, ins)
        }
        ops.Op.Throw | ops.Op.ReThrow {
            // OCT: the generic throw call always returns EXC, which its sentinel test already sent on; its normal
            // continuation is never taken, and ends at the frame's EXC block.
            exc := try self.b.ExcBlock(g)
            _ = try g.SetJump(self.b.cur, exc)
            self.b.cur = helios_ir.NoBlock
        }
        _ {
            if BldEndsBlock(ins) || succs.Len() != 1 {
                // OCT: other control ops (switch tables, for-in, completions, generators) are not lowered directly here; reject them.
                fail BldUnsupported()
            }
            try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, succs)
        }
    }
}

// A `SwitchInt s, k`: handles Int32 and integer-valued Double (including -0.0 === 0) selectors by ECMA-262 `===`
// without runtime calls, routing all non-matching/non-integer values to the default block (`O12A`).
BuildPass[L, V].EndSwitchInt(mut self, g: mut helios_ir.Graph, t: u32, ins: &lumen.DecodedInstr): layout.CompileError!void {
    sw := BldSwitchIntBlob(self.b.input.rec, ins) else { fail BldBad() }
    raw_succs := self.b.cfg.Succs(t)
    if raw_succs.Len() != sw.count + 1 {
        fail BldBad()
    }
    var targets := List[u32].New(self.arena)
    for sb in raw_succs {
        targets.Push(sb) else { fail BldOom() }
    }
    def_bc := targets[sw.count]
    if sw.count == 0 {
        try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, &[def_bc])
        return
    }
    var keys := List[u32].New(self.arena)
    for i in 0..sw.count {
        key_u32 := bits.ReadU32LE(sw.blob, i * 9 + 1) else { fail BldBad() }
        keys.Push(key_u32) else { fail BldOom() }
    }
    sel := try self.b.Reg(int(ins.operands[0].val))
    entry_blk := self.b.cur
    blk_i32 := try g.AddBlock()
    blk_chk_dbl := try g.AddBlock()
    blk_dbl := try g.AddBlock()
    blk_sw := try g.AddBlock()
    blk_def := try g.AddBlock()
    is_i32 := try g.AddImm(entry_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), &[sel])
    _ = try g.SetBranch(entry_blk, is_i32, blk_i32, blk_chk_dbl)
    i_val := try g.Add(blk_i32, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[sel])
    _ = try g.SetJump(blk_i32, blk_sw)
    is_dbl := try g.AddImm(blk_chk_dbl, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Double)), &[sel])
    _ = try g.SetBranch(blk_chk_dbl, is_dbl, blk_dbl, blk_def)
    f_val := try g.Add(blk_dbl, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[sel])
    trunc_val := try g.Add(blk_dbl, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, &[f_val])
    back_f := try g.Add(blk_dbl, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, &[trunc_val])
    eq_f := try g.Add(blk_dbl, helios_ir.Op.Float64Eq, helios_ir.Rep.Bit, &[f_val, back_f])
    _ = try g.SetBranch(blk_dbl, eq_f, blk_sw, blk_def)
    self.b.SetBlock(blk_def)
    try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, &[def_bc])
    sw_phi := try g.AddPhi(blk_sw, helios_ir.Rep.Int32)
    try g.SetInput(sw_phi, 0, i_val)
    try g.SetInput(sw_phi, 1, trunc_val)
    self.b.SetBlock(blk_sw)
    try self.b.EndSwitch(g, sw_phi, keys.Items(), targets.Items())
}

// A `Loop`: emits the back-edge poll with the loop header's frame state, then the edge to the header,
// filling its phis' back-edge operands.
BuildPass[L, V].BackEdge(mut self, g: mut helios_ir.Graph, t: u32): layout.CompileError!void {
    h := self.b.cfg.LoopTarget(t)
    if h == BuildNoBc {
        fail BldBad()
    }
    fs := try self.b.StateAtBlock(g, h)
    poll := try g.Add(self.b.cur, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFlags(poll, helios_ir.CallMayCollect)
    try g.SetFrameState(poll, fs)
    try self.b.EndTo(g, helios_ir.Op.Jump, helios_ir.NoInputs, &[h])
}

// A `Return` of its operand: a `Return` node, or, in an inlined frame, the jump to the inliner's join block with
// the value as its phi's operand.
BuildPass[L, V].EndReturn(mut self, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!void {
    v := try self.b.Reg(int(ins.operands[0].val))
    f := self.b.frame
    if f.ret_block == helios_ir.NoBlock {
        _ = try g.SetReturn(self.b.cur, v)
    } else {
        _ = try g.SetJump(self.b.cur, f.ret_block)
        np := int(g.BlockAt(f.ret_block).npreds)
        if f.ret_phi != helios_ir.NoNode {
            try g.SetInput(f.ret_phi, np - 1, v)
        }
    }
    self.b.cur = helios_ir.NoBlock
}

// One phi of a trivial-phi sweep (Braun et al.) over the phis the builder made: a phi whose operands are
// one node, or that node and the phi itself, is replaced by that node and removed; sweeps repeat until one removes
// nothing, which takes at most the depth of the longest chain of trivial phis plus one.
BuildPass[L, V].PhiUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    if self.cursor == self.b.phis.Len() {
        if !self.grew {
            self.Next(BldPhase.Done)
            return
        }
        self.grew = false
        self.cursor = 0
        return
    }
    n := self.b.phis[self.cursor]
    self.cursor += 1
    if !helios_ir.IsLiveNode(&*g, n) {
        return
    }
    same := BuildTrivialPhi(&*g, n)
    if same != helios_ir.NoNode {
        try g.ReplaceUses(n, same)
        try g.Remove(n)
        self.grew = true
    }
}

/// The node phi `p` stands for when it is trivial (every operand that node or `p` itself), else `NoNode`.
export BuildTrivialPhi(g: &helios_ir.Graph, p: helios_ir.NodeId): helios_ir.NodeId {
    var same := helios_ir.NoNode
    for k in 0..g.InputCount(p) {
        v := g.Input(p, k)
        if v == p || v == same {
            continue
        }
        if same != helios_ir.NoNode || v == helios_ir.NoNode {
            return helios_ir.NoNode
        }
        same = v
    }
    return same
}

// Removes every block the entry cannot reach, with its edges and their phi operands.
BldRemoveUnreachable(g: mut helios_ir.Graph, a: &Arena): layout.CompileError!void {
    rpo := try helios_ir.ComputeRpo(&*g, a)
    for i in 0..g.BlockCount() {
        b := Trunc[u32](i)
        if !g.BlockAt(b).dead && !rpo.Reachable(b) {
            try g.RemoveBlock(b)
        }
    }
}

impl BuildLowering for BuildGeneric {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        return try BldLowerGeneric(b, g, ins)
    }
}

// Generic fallback lowering of one bytecode: a conditional jump's test is ToBoolean or a tag test;
// every other op is `CallGeneric` of its opcode over the registers it reads, with `may_collect` and
// `may_run_script`, and `may_throw` when its row can throw (the prepass makes a handler's
// registers live only there), its result written to its destination register. OCTAVIAN: `frame_cells` ops
// receive only their register operands here and rely on Spectrum lowering for cell access.
BldLowerGeneric(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    blk := b.Block()
    match ins.op {
        ops.Op.JmpTrue {
            return try g.Add(blk, helios_ir.Op.ToBoolean, helios_ir.Rep.Bit, &[try b.Reg(int(ins.operands[0].val))])
        }
        ops.Op.JmpFalse {
            t := try g.Add(blk, helios_ir.Op.ToBoolean, helios_ir.Rep.Bit, &[try b.Reg(int(ins.operands[0].val))])
            return try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[t])
        }
        ops.Op.JmpNullish {
            return try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Nullish)), &[try b.Reg(int(ins.operands[0].val))])
        }
        ops.Op.JmpUndef {
            return try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Undefined)), &[try b.Reg(int(ins.operands[0].val))])
        }
        _ {}
    }
    match ins.op {
        .GetIterator { try BldIterOpen(b, g, ins) }
        .IterNext { try BldIterStep(b, g, ins) }
        .IterClose | .IterCloseQuiet { try BldIterClose(b, g, ins) }
        .GetPending { try BldGetPending(b, g, ins) }
        .GetAsyncIterator { fail BldUnsupported() }
        _ { return try BldLowerSingle(b, g, ins) }
    }
    return helios_ir.NoNode
}

BldLowerSingle(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    u := try BldUseDef(ins, b.RegCount())
    var dest := helios_ir.NoReg
    if u.wn > 1 || (u.wn == 1 && u.whi[0] != u.wlo[0] + 1) {
        // OCT: multi-result ops are left to Spectrum lowering.
        fail BldUnsupported()
    }
    if u.wn == 1 {
        dest = u.wlo[0]
    }
    var flags := helios_ir.CallMayCollect | helios_ir.CallMayRunScript
    if u.throws {
        flags = flags | helios_ir.CallMayThrow
    }
    c := try b.CallGenericOf(g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)), flags, dest)
    if dest != helios_ir.NoReg {
        try b.SetReg(int(dest), c)
    }
    return helios_ir.NoNode
}

// `Call` of the shim `op` (`CallGeneric` of `ins`'s opcode, or the lowering's `CallStub` probe; immediate `imm`) over
// the registers `ins` names and reads, in operand order (a run's registers in order), gathered in the builder's
// scratch list rather than a list per bytecode.
Builder.CallGenericOf(mut self, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, op: helios_ir.Op, imm: u64, flags: u8, dest: u32): layout.CompileError!helios_ir.NodeId {
    fs := try self.LazyState(g, dest)
    self.args.Clear()
    row := BldRow(ins)
    for i in 0..int(ins.operand_count) {
        opr := ins.operands[i]
        match row.operands[i] {
            .Reg {
                if row.write_mask & (u8(1) << Trunc[u8](i)) == 0 {
                    v := try self.Reg(int(opr.val))
                    self.args.Push(v) else { fail BldOom() }
                }
            }
            .RegRun {
                for r in int(opr.val)..int(opr.val) + int(opr.count) {
                    v := try self.Reg(r)
                    self.args.Push(v) else { fail BldOom() }
                }
            }
            _ {}
        }
    }
    c := try g.AddImm(self.cur, op, helios_ir.Rep.Tagged, imm, self.args.Items())
    return try self.FinishCall(g, c, flags, fs)
}
