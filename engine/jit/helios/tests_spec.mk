// Why: Speculative lowering must emit guarded checks with eager bytecode frame states before the op, fall back to generic paths when a ledger entry exists, and elide guards backed by held validity cells.
// What: `BldSpecHook`, `BldEmitAdd`, `BldBuildSpec`, and 3 `test` blocks covering guard placement, ledger fallback, and validity-cell dependency joining.
// How: Attaches a test `BuildLowering` hook that speculates `Int32` on `AddImm`, verifying check ordering, generic fallback when the site/kind is in the ledger, and single-entry `deps` registration.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// A test hook: before lowering an `AddImm` generically, it speculates that its operand is an int32 (`Int32`
// kind, `CheckTag`), proved by realm cell `cell` when that holds; twice, to show a cell joins `deps` once.
struct BldSpecHook {
    cell: u32
    outcome: SpecOutcome
}

impl BuildLowering for BldSpecHook {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        if ins.op == ops.Op.AddImm {
            v := try b.Reg(int(ins.operands[1].val))
            var s := SpecGuard(helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v, u64(u8(helios_ir.TagKind.Int32)))
            s.cell = Assumption(cluster: false, cell: self.cell)
            r := try b.Speculate(g, cells, &s)
            _ = try b.Speculate(g, cells, &s)
            self.outcome = r.outcome
        }
        return try BldLowerGeneric(b, g, ins)
    }
}

/// `AddImm r2, r1, 1; Return r2`, A = 1, one register (r2), the add's slot 0 at offset 0.
BldEmitAdd(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

// Builds `rec` with the speculating hook (cell `cell`) and cells that hold `held`, into `g`.
BldBuildSpec(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, cell: u32, held: u32, g: mut helios_ir.Graph): layout.CompileError!BuildPass[BldSpecHook, BldCells] from a, rec, profs {
    return try BldBuildBy(a, rec, profs, BldSpecHook(cell: cell, outcome: SpecOutcome.Generic), held, g, DefaultStepBudget)
}

test "L5-05 speculation: a guard is a Check with the bytecode's site and eager frame state, before the bytecode's call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitAdd(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildSpec(&arena, &rec, profs[..], BuildNoCell, BuildNoCell, mut g)
    Assert(p.lower.outcome == SpecOutcome.Guarded && p.Builder().Deps().Len() == 0)
    // Both speculations made a check, sharing the bytecode's one eager frame state.
    Assert(BldCount(&g, helios_ir.Op.CheckTag) == 2)
    chk := BldFirst(&g, helios_ir.Op.CheckTag)
    nd := g.NodeAt(chk)
    Assert(nd.effect == helios_ir.Effect.Check && nd.check == helios_ir.CheckKind.Int32)
    st := g.FrameStateAt(nd.frame_state)
    Assert(st.offset == 0 && st.pending == helios_ir.NoReg && st.code == 0)
    site := g.SiteOf(chk)
    Assert(site.code == 0 && site.offset == 0)
    Assert(g.Op(g.Input(chk, 0)) == helios_ir.Op.Param)
    // The check precedes the add's call in its block.
    add := BldCallOf(&g, ops.Op.AddImm)
    Assert(nd.block == g.NodeAt(add).block && chk < add)
}

test "L5-05 speculation: a (site, kind) the ledger holds is compiled with the generic path (J23)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitAdd(mut cb)
    rec := try cb.Build()
    var profs := try BldProfiles(&arena, 1, true)
    profs[0].ledger = BuildLedgerBit(helios_ir.CheckKind.Int32)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildSpec(&arena, &rec, profs[..], BuildNoCell, BuildNoCell, mut g)
    Assert(p.lower.outcome == SpecOutcome.Generic)
    Assert(BldCount(&g, helios_ir.Op.CheckTag) == 0 && BldCallOf(&g, ops.Op.AddImm) != helios_ir.NoNode)
    // The record holds what the build read.
    led := p.Builder().Ledger()
    Assert(led.Len() == 1 && led[0].offset == 0 && led[0].bits == BuildLedgerBit(helios_ir.CheckKind.Int32))
    Assert(BuildLedgerAt(led, 0, 0) == led[0].bits && BuildLedgerAt(led, 0, 5) == 0 && BuildLedgerAt(led, 1, 0) == 0)
}

test "L5-05 speculation: a held validity cell removes its guard and joins deps once (CT12.2)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitAdd(mut cb)
    rec := try cb.Build()
    // Even with the ledger holding the kind, a cell that holds is used.
    var profs := try BldProfiles(&arena, 1, true)
    profs[0].ledger = BuildLedgerBit(helios_ir.CheckKind.Int32)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildSpec(&arena, &rec, profs[..], 300, 300, mut g)
    Assert(p.lower.outcome == SpecOutcome.Assumed)
    Assert(BldCount(&g, helios_ir.Op.CheckTag) == 0)
    deps := p.Builder().Deps()
    Assert(deps.Len() == 1 && deps[0].cell == 300 && !deps[0].cluster)
    // A cell that does not hold leaves the guard.
    profs[0].ledger = 0
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try BldBuildSpec(&arena, &rec, profs[..], 300, 301, mut g2)
    Assert(p2.lower.outcome == SpecOutcome.Guarded && p2.Builder().Deps().Len() == 0)
    Assert(BldCount(&g2, helios_ir.Op.CheckTag) == 2)
}
