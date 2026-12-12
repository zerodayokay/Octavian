// Why: Implements the Spectrum bytecode lowering hook (`BuildLowering`) that drives case planning, IC dispatch, and generic fallbacks for Helios IR.
// What: `LowState`, `LowSpectrum[S]` (`New`, `BuildLowering`), `LowClusterLive` (`New`, `BuildLowering`), and `LowProbeImm`.
// How: Plans each bytecode whole before emitting: checks bound host fast entries, lowers IC chains (`icx.mk`) or feedback-taken Spectrum cases (`low_step.mk`), joins pick results via phi, and routes misses or unlowered ops to `CaseMiss`/`IcMiss` exits or generic/stub-probe calls.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// A value of the operation being lowered: its node once made, or a stub param's constant; a shape (LoadShape's
// result) also names its object, so a shape guard checks the object and the load is made only if a test reads it.
struct LowVal {
    node: helios_ir.NodeId
    konst: u64
    is_konst: bool
    obj: helios_ir.NodeId
}

// The empty value.
LowNoVal(): LowVal {
    return LowVal(node: helios_ir.NoNode, konst: 0, is_konst: false, obj: helios_ir.NoNode)
}

// One path into the join block: the block that ends there and the value it brings.
struct LowPred {
    block: helios_ir.BlockId
    value: helios_ir.NodeId
}

// One pick: a case of the definition, and for an IC case the stub whose params it runs with.
struct LowPick {
    case: u16
    stub: ic.StubRecord
}

// How the bytecode is lowered, once planned.
enum LowPlan {
    // Generic call lowering of the whole bytecode.
    Generic
    // The picks, then the tail.
    Picks
    // Shape-table probe as a call (a long or megamorphic chain).
    Probe
}

// Validity cells that hold none: the speculations this lowering makes carry no cell (the plan decides GuardValid's).
struct LowNoCells {
    unused: u8
}

impl ValidityCells for LowNoCells {
    Holds(&self, cell: Assumption): bool {
        return false
    }
}

/// The per-bytecode state of the lowering, its lists reused from bytecode to bytecode.
export view struct LowState {
    arena: &Arena
    vals: List[LowVal]
    preds: List[LowPred]
    picks: List[LowPick]
    args: List[helios_ir.NodeId]
    // Each case's step span and each step's param ordinal (low_plan.mk's `LowIndexSteps`).
    spans: List[LowSpan]
    ordinals: List[u8]
    // The bytecode's destination register, or NoReg; the miss kind (CaseMiss or IcMiss); whether guards are checks
    // or branches.
    dest: u32
    miss: helios_ir.CheckKind
    checks: bool
    // The tail is the generic call: the ledger holds the miss kind or the generic path ran (FbAny).
    tail_generic: bool
    // Where a failing guard of the current pick goes (made at first use), the tail's generic and miss blocks.
    next_pick: helios_ir.BlockId
    last: bool
    gen_block: helios_ir.BlockId
    miss_block: helios_ir.BlockId
    // The prelude's shared guarded operand and its shape word (icx.mk), or NoNode.
    pre_node: helios_ir.NodeId
    pre_shape: helios_ir.NodeId
    // The builtin call intrinsics' function indexes (low_builtin.mk), resolved at the first call that needs them.
    builtins: LowBuiltinOrds
}

/// The Spectrum lowering over source `src`: `impl BuildLowering`.
export view struct LowSpectrum[S: LowSource] {
    src: S
    st: LowState
}

/// The lowering over `src`, its lists in `a`.
export LowSpectrum[S].New(a: &Arena, src: S): LowSpectrum[S] from a, src {
    st := LowState(
        arena: a,
        vals: List[LowVal].New(a),
        preds: List[LowPred].New(a),
        picks: List[LowPick].New(a),
        args: List[helios_ir.NodeId].New(a),
        spans: List[LowSpan].New(a),
        ordinals: List[u8].New(a),
        dest: helios_ir.NoReg,
        miss: helios_ir.CheckKind.CaseMiss,
        checks: false,
        tail_generic: false,
        next_pick: helios_ir.NoBlock,
        last: false,
        gen_block: helios_ir.NoBlock,
        miss_block: helios_ir.NoBlock,
        pre_node: helios_ir.NoNode,
        pre_shape: helios_ir.NoNode,
        builtins: LowBuiltinOrdsUnresolved(),
    )
    return LowSpectrum[S](src: src, st: st)
}

impl[S: LowSource] BuildLowering for LowSpectrum[S] {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        if LowIsCondJump(ins.op) {
            // OCT: the driver's direct test (see the file comment).
            return try BldLowerGeneric(b, g, ins)
        }
        if try LowSpecialOp(mut self.st, &self.src, b, g, cells, ins) {
            return helios_ir.NoNode
        }
        if ins.op == ops.Op.CallIntrinsic && try LowAtomicsCall(&self.src, b, g, cells, ins) {
            return helios_ir.NoNode
        }
        if try LowRayProp(mut self.st, &self.src, b, g, cells, ins) {
            return helios_ir.NoNode
        }
        if try LowRayKeyed(mut self.st, &self.src, b, g, cells, ins) {
            return helios_ir.NoNode
        }
        if LowGlobalOp(ins.op) {
            // Global ops without a safe live global validity cell fall back to the generic handler.
            return try BldLowerGeneric(b, g, ins)
        }
        rows := self.src.Rows(ins.op) else { return try BldLowerGeneric(b, g, ins) }
        plan := try LowPlanOp(mut self.st, &self.src, &*b, cells, &rows, ins)
        match plan {
            .Generic { return try BldLowerGeneric(b, g, ins) }
            .Probe { try LowEmitProbe(mut self.st, b, g, &rows, ins) }
            .Picks { try LowEmitPicks(mut self.st, b, g, &rows, ins) }
        }
        return helios_ir.NoNode
    }
}

/// Copyable `Plain` live Spectrum lowering over `LowClusterSource` for `InlinePass`, `HeliosO1BuildPipeline`,
/// and `HeliosO2BuildPipeline` (`O12A`): holds only the immutable `LowClusterSource` and allocates scratch in `b.arena`.
export plain view struct LowClusterLive {
    /// Immutable feedback, IC, shape, and global-cell source.
    export src: LowClusterSource
}

/// Creates a `Plain` live Spectrum lowering over `src`.
export LowClusterLive.New(src: LowClusterSource): LowClusterLive from src {
    return LowClusterLive(src: src)
}

impl BuildLowering for LowClusterLive {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        var low := LowSpectrum[LowClusterSource].New(b.arena, self.src)
        return try low.Lower(b, g, cells, ins)
    }
}

// The error an exhausted arena becomes.
LowOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The error a broken lowering invariant (a recording or a plan the lowering cannot have made) becomes.
LowBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// ---- The plan ----

// Plans bytecode `ins` of operation `rows` at `b`'s site: the destination, the picks, the tail. O(steps).
LowPlanOp[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: &Builder, cells: &V, rows: &LowRows, ins: &lumen.DecodedInstr): layout.CompileError!LowPlan {
    if !try LowBeginOp(st, b, rows, ins) {
        return LowPlan.Generic
    }
    slot := LowSlotOf(rows, ins)
    prof := if s := slot { b.input.Profile(s) } else { BuildEmptyProfile() }
    if rows.ic_kind != LowNoIcKind && prof.ic_head != BuildNoStub {
        st.miss = helios_ir.CheckKind.IcMiss
        return try LowPlanChain(st, src, b, cells, rows, prof.ic_head)
    }
    st.miss = helios_ir.CheckKind.CaseMiss
    // The Number case accepts both Int32 and Double inputs. When both
    // paths are hot, one numeric operation avoids a diamond and a boxed
    // join. Keep the overflow check for a purely integer site.
    numeric := prof.types == (sem.FbInt32 | sem.FbDouble) && match ins.op {
        .Mul | .BitAnd | .BitXor | .BitOr { true }
        _ { false }
    }
    for c in 0..rows.cases.Len() {
        cr := rows.cases[c]
        if numeric && cr.feedback == sem.FbInt32 { continue }
        if cr.is_ic || !LowTaken(cr.feedback, prof.types) {
            continue
        }
        if !LowCaseOk(&*st, rows, c, false) {
            return LowPlan.Generic
        }
        st.picks.Push(LowPick(case: Trunc[u16](c), stub: LowGenericRecord(0))) else { fail LowOom() }
    }
    if st.picks.Len() == 0 {
        return LowPlan.Generic
    }
    // OCT: the tail is the generic call instead of a CaseMiss exit where that exit
    // could only repeat: the generic path ran at this site (FbAny), or the bytecode has no slot, so no ledger word
    // can ever retire its guards, or the ledger holds CaseMiss.
    st.tail_generic = slot.IsNone() || (prof.types & sem.FbAny) != 0 || b.SiteHolds(st.miss)
    st.checks = st.picks.Len() == 1 && !st.tail_generic
    return LowPlan.Picks
}

// Resets the per-bytecode state for `rows` at `ins`: its destination, matching generic lowering (an
// iteration record or several results are refused, as there), the value table, the case spans. False when the
// bytecode is not one this lowering takes.
LowBeginOp(st: mut LowState, b: &Builder, rows: &LowRows, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    st.picks.Clear()
    st.preds.Clear()
    st.vals.Clear()
    st.vals.Resize(rows.nvals, LowNoVal()) else { fail LowOom() }
    st.next_pick = helios_ir.NoBlock
    st.last = false
    st.gen_block = helios_ir.NoBlock
    st.miss_block = helios_ir.NoBlock
    st.pre_node = helios_ir.NoNode
    st.pre_shape = helios_ir.NoNode
    st.checks = false
    st.tail_generic = false
    st.dest = helios_ir.NoReg
    if BldRecOperand(ins.op) >= 0 {
        return false
    }
    u := try BldUseDef(ins, b.RegCount())
    if u.wn > 1 || (u.wn == 1 && u.whi[0] != u.wlo[0] + 1) {
        return false
    }
    if u.wn == 1 {
        st.dest = u.wlo[0]
    }
    try LowIndexSteps(st, rows)
    return true
}

// True when the realm and cell both have to be resolved by the generic operation.
LowGlobalOp(op: ops.Op): bool {
    return match op {
        ops.Op.GetGlobal | ops.Op.SetGlobal | ops.Op.TypeOfGlobal | ops.Op.DeclareGlobals | ops.Op.InitGlobalLexical | ops.Op.DeleteGlobal { true }
        _ { false }
    }
}

// True for the conditional jumps, whose test the driver takes from the hook (`BuildLowering`).
LowIsCondJump(op: ops.Op): bool {
    return match op {
        ops.Op.JmpTrue | ops.Op.JmpFalse | ops.Op.JmpNullish | ops.Op.JmpUndef { true }
        _ { false }
    }
}

// The feedback slot of `ins` (its `Slot` operand), or none for an operation with no slot.
LowSlotOf(rows: &LowRows, ins: &lumen.DecodedInstr): ?u32 {
    for i in 0..int(ins.operand_count) {
        if rows.meta.operands[i] == sem.OperandKind.Slot {
            return some(Trunc[u32](ins.operands[i].val))
        }
    }
    return none
}

// True when a case recording `feedback` was taken at a site that saw `types`.
// OCT: a case that records nothing (`FbNone`: the conversions') cannot be told apart, so it counts as taken.
LowTaken(feedback: u32, types: u32): bool {
    return feedback == sem.FbNone || (feedback & types) != 0
}

// ---- Emission ----

// Emits the prelude, the picks and the tail, then the join.
LowEmitPicks(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, rows: &LowRows, ins: &lumen.DecodedInstr): layout.CompileError!void {
    try LowEmitPrelude(st, b, g, rows, ins)
    n := st.picks.Len()
    for i in 0..n {
        pick := st.picks[i]
        st.next_pick = helios_ir.NoBlock
        st.last = i == n - 1
        try LowEmitCase(st, b, g, rows, ins, &pick)
        if st.last {
            break
        }
        if st.next_pick == helios_ir.NoBlock {
            // No guard of this pick can fail: the later picks and the tail are never reached.
            break
        }
        b.SetBlock(st.next_pick)
    }
    if st.gen_block != helios_ir.NoBlock {
        b.SetBlock(st.gen_block)
        try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)))
    }
    try LowJoin(st, b, g)
}

// The block a failing guard of the current pick goes to: the next pick's entry, or after the last pick the tail
// (the generic call, or the miss exit).
LowFailTarget(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph): layout.CompileError!helios_ir.BlockId {
    if !st.last {
        if st.next_pick == helios_ir.NoBlock {
            st.next_pick = try g.AddBlock()
        }
        return st.next_pick
    }
    if st.tail_generic {
        return try LowGenBlock(st, g)
    }
    if st.miss_block == helios_ir.NoBlock {
        st.miss_block = try g.AddBlock()
        fs := try b.EagerState(g)
        _ = try g.SetExit(st.miss_block, st.miss, fs)
    }
    return st.miss_block
}

// The generic-call block, made at first use (its call is emitted after the picks): the tail, or where a runtime
// call that answered Fallback continues.
LowGenBlock(st: mut LowState, g: mut helios_ir.Graph): layout.CompileError!helios_ir.BlockId {
    if st.gen_block == helios_ir.NoBlock {
        st.gen_block = try g.AddBlock()
    }
    return st.gen_block
}

// The generic call `op` (immediate `imm`) of the bytecode over the registers it reads, in the current block, as a
// path into the join (fallback `Otherwise`: may collect and run script, so it may write anything; may throw when the
// bytecode's row can throw, since the prepass makes a handler's registers live only there).
LowEmitGenericCall(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, op: helios_ir.Op, imm: u64): layout.CompileError!void {
    var flags := helios_ir.CallMayCollect | helios_ir.CallMayRunScript
    if BldRow(ins).can_throw {
        flags = flags | helios_ir.CallMayThrow
    }
    // A call's location set is every location (`Graph.Make`'s default).
    c := try b.CallGenericOf(g, ins, op, imm, flags, st.dest)
    try LowAddPred(st, b.Block(), c)
}

// Shape-table probe of a long or megamorphic chain: a `CallStub` of the kind's megamorphic record.
LowEmitProbe(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, rows: &LowRows, ins: &lumen.DecodedInstr): layout.CompileError!void {
    try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallStub, LowProbeImm(rows.ic_kind))
    try LowJoin(st, b, g)
}

/// The immediate of the `CallStub` that probes stub kind `kind`'s shape tables: the kind in the high word, the
/// kind's megamorphic record in the low one (record indexes are per kind).
export LowProbeImm(kind: u8): u64 {
    return (u64(kind) << 32) | u64(ic.MegamorphicStub)
}

// Records a path into the join.
LowAddPred(st: mut LowState, blk: helios_ir.BlockId, v: helios_ir.NodeId): layout.CompileError!void {
    st.preds.Push(LowPred(block: blk, value: v)) else { fail LowOom() }
}

// Joins the paths: one path continues in its own block; several meet in a new block with a phi of their values. The
// destination register takes the result.
LowJoin(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph): layout.CompileError!void {
    n := st.preds.Len()
    if n == 0 {
        fail LowBad()
    }
    var result := st.preds[0].value
    if n == 1 {
        b.SetBlock(st.preds[0].block)
    } else {
        join := try g.AddBlock()
        for p in st.preds.Items() {
            _ = try g.SetJump(p.block, join)
        }
        if st.dest != helios_ir.NoReg {
            result = try g.AddPhi(join, helios_ir.Rep.Tagged)
            for i, p in st.preds.Items() {
                try g.SetInput(result, i, p.value)
            }
        }
        b.SetBlock(join)
    }
    if st.dest != helios_ir.NoReg {
        try b.SetReg(int(st.dest), result)
    }
}
