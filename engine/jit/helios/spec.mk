// Why: Graph building needs one uniform decision point for every speculation: folding proven validity cells, honoring the deopt ledger, or emitting eager guards.
// What: SpecOutcome, SpecResult, Speculation, SpecGuard, Builder.SiteHolds, Builder.AddDep, and Builder.Speculate.
// How: Checks whether a validity cell holds (recording the dependency), falls back to generic lowering if the site/kind is already in the deopt ledger, or emits an eager Check/checked node with the bytecode's entry frame state.

import helios_ir
import layout

/// What `Builder.Speculate` did.
export enum SpecOutcome {
    /// A `Check` node guards the fact (`SpecResult.node`).
    Guarded
    /// A validity cell that holds proves the fact; it joined `deps` and no node was made.
    Assumed
    /// The ledger held (site, kind): the lowering takes the generic path, and no node was made.
    Generic
}

/// The result of `Builder.Speculate`.
export struct SpecResult {
    /// What was done.
    export outcome: SpecOutcome
    /// The `Check` node when `Guarded`, else `helios_ir.NoNode`.
    export node: helios_ir.NodeId
}

/// One speculation: the guard kind, the check op that tests it (`CheckTag`, `CheckShape`,
/// `Guard`...), its one or two operands and immediate, and the validity cell that proves it, if there is one.
export struct Speculation {
    /// The guard kind: the ledger bit position.
    export kind: helios_ir.CheckKind
    /// The check op.
    export op: helios_ir.Op
    /// The operands, the first `nins`.
    export ins: [2]helios_ir.NodeId
    /// The operand count, 1 or 2.
    export nins: u8
    /// The check's immediate.
    export imm: u64
    /// The validity cell that proves the fact, or one whose `cell` is `BuildNoCell`.
    export cell: Assumption
}

/// The speculation that `value` passes `op` (one operand) for guard kind `kind`, with no cell.
export SpecGuard(kind: helios_ir.CheckKind, op: helios_ir.Op, value: helios_ir.NodeId, imm: u64): Speculation {
    return Speculation(kind: kind, op: op, ins: [value, helios_ir.NoNode], nins: 1, imm: imm, cell: Assumption(cluster: false, cell: BuildNoCell))
}

// The representation an op-table result spec fixes, or none for one chosen per node (`Out`, `Any`).
BldFixedRep(spec: helios_ir.RepSpec): ?helios_ir.Rep {
    return match spec {
        .Tagged { some(helios_ir.Rep.Tagged) }
        .Int32 { some(helios_ir.Rep.Int32) }
        .Uint32 { some(helios_ir.Rep.Uint32) }
        .Float64 { some(helios_ir.Rep.Float64) }
        .Bit { some(helios_ir.Rep.Bit) }
        .Index32 { some(helios_ir.Rep.Index32) }
        .Word64 { some(helios_ir.Rep.Word64) }
        .Addr { some(helios_ir.Rep.Addr) }
        .Vec { some(helios_ir.Rep.Vec) }
        .None { some(helios_ir.Rep.None) }
        .Out | .Any { none }
    }
}

/// True when the ledger the prepass read holds `kind` at the current bytecode's site (J23).
export Builder.SiteHolds(&self, kind: helios_ir.CheckKind): bool {
    bits := BuildLedgerAt(self.cfg.Ledger(), self.frame.code, self.pc)
    return (bits & BuildLedgerBit(kind)) != 0
}

/// Adds `cell` to the build's `deps` unless it is there. O(deps).
export Builder.AddDep(mut self, cell: Assumption): layout.CompileError!void {
    for d in self.deps.Items() {
        if d.cluster == cell.cluster && d.cell == cell.cell {
            return
        }
    }
    self.deps.Push(cell) else { fail BldOom() }
}

/// Decides speculation `s` at the current bytecode: an assumption when its cell holds in `cells`, the
/// generic path when the ledger holds (site, kind) (J23), else a node of check op `s.op` in the current block with
/// the bytecode's eager frame state and the op table's result representation (`Int32` for a checked add, whose
/// value the lowering uses; `None` for a guard). Fails on an op that is not a non-terminator check.
export Builder.Speculate[V: ValidityCells](mut self, g: mut helios_ir.Graph, cells: &V, s: &Speculation): layout.CompileError!SpecResult {
    if s.cell.cell != BuildNoCell && cells.Holds(s.cell) {
        try self.AddDep(s.cell)
        return SpecResult(outcome: SpecOutcome.Assumed, node: helios_ir.NoNode)
    }
    if self.SiteHolds(s.kind) {
        return SpecResult(outcome: SpecOutcome.Generic, node: helios_ir.NoNode)
    }
    info := helios_ir.Info(s.op)
    if s.nins < 1 || s.nins > 2 || info.effect != helios_ir.Effect.Check || info.terminator {
        fail BldBad()
    }
    // A checked operation defines its value (`Int32AddChecked` an Int32, `NoOverflow`); a guard defines none.
    rep := BldFixedRep(info.out) else { fail BldBad() }
    fs := try self.EagerState(g)
    n := try g.AddImm(self.cur, s.op, rep, s.imm, s.ins[0..int(s.nins)])
    try g.SetCheckKind(n, s.kind)
    try g.SetFrameState(n, fs)
    return SpecResult(outcome: SpecOutcome.Guarded, node: n)
}
