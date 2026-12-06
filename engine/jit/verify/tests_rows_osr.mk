// Why: OSR, default, and resume entry dependency checks must reject pre-test loads, calls, or missing tests.
//
// What: 3 unit tests exercising CheckEntryDep across OSR, default, and generator/async resume entries.
//
// How: builds each entry kind, checks clean graphs pass CheckEntryDep, and inserts OsrValue or CallRuntime
// nodes before or inside the dependency test block to verify CheckEntryDep detects them.

import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops

// The OSR graph of `rec` at offset `header` with `guards`, built with the stub lowering.
OsrBuildAt(a: &Arena, rec: &lumen.CodeRecord, profs: []helios.SiteProfile, header: u32, guards: []helios.OsrGuard, g: mut helios_ir.Graph): layout.CompileError!helios.OsrPass[helios.BuildGeneric, BldNoCells] from a, rec, profs {
    var p := try helios.OsrPass.New(a, g, helios.CompileInput(rec: rec, profiles: profs), helios.BuildGeneric(unused: 0), BldNoCells(unused: 0), header, guards)
    _ = try helios.RunStepped(mut p, g, helios.DefaultStepBudget)
    return p
}

// True when `f` is a finding at node `n`.
OsrFoundAt(f: ?EntryFinding, n: helios_ir.NodeId): bool {
    x := f else { return false }
    return x.node == n
}

test "L5-15 J44 row: an OSR entry passes J44 and the building rows; J26 holds native dead-cell clearing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    // An Int32 guard on the counter (r2) at the loop header (offset 3).
    guards: [1]helios.OsrGuard = [helios.OsrGuard(reg: 2, kind: helios_ir.CheckKind.Int32, op: helios_ir.Op.CheckTag, imm: u64(u8(helios_ir.TagKind.Int32)), site: 3, cell: helios.Assumption(cluster: false, cell: helios.BuildNoCell))]
    var g := helios_ir.Graph.New(&arena)
    p := try OsrBuildAt(&arena, &rec, profs[..], 3, guards[..], mut g)
    b := p.Builder()
    Assert(CheckEntryDep(&g).IsNone())
    var clear := g.First(p.EntryBlock())
    for clear != helios_ir.NoNode && g.Op(clear) != helios_ir.Op.StoreRaw {
        clear = g.Next(clear)
    }
    Assert(clear != helios_ir.NoNode)
    fp := g.Input(clear, 0)
    Assert(g.Op(fp) == helios_ir.Op.Param && g.NodeAt(fp).block == helios_ir.EntryBlock)
    // StoreRaw uses the Lumen frame address beyond validation. Keep the existing J26 verifier and native hold.
    Assert(SsaIs(try FirstFinding(&g, &arena), SsaRow.AddrSafepoint, clear))
    Assert(CheckCallEdges(&g).IsNone())
    Assert((try CheckBuildTerm(&g, b.HandlerBlocks(), &arena)).IsNone())
    Assert(CheckBuildLedger(&g, b.Ledger()).IsNone())
    Assert((try CheckBuildEager(&g, b.Marks(), &arena)).IsNone())
    // CT4.1's row: its only possible finding is an in-place state, which intentionally names no value.
    if fs := try CheckBuildFrameStates(&g, b, &arena) {
        Assert(helios.OsrIsInPlace(&g, g.NodeAt(fs.node).frame_state))
    }
    // Seed 1: a frame load inside the test, after the byte's load and before its branch.
    inside := try g.InsertBefore(g.Next(p.DepTest()), helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    Assert(OsrFoundAt(CheckEntryDep(&g), inside))
    // Seed 2: a frame load before the dependency test (found first: it comes first on the list).
    x := try g.InsertBefore(p.DepTest(), helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    Assert(OsrFoundAt(CheckEntryDep(&g), x))
}

test "L5-14 J44 row: the default entry with the test is clean; without it, with a call before it, or ending in no branch, it is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    // With the test after the `Param`s (the IR's prologue), INVALID ending in place at offset 0.
    var g := helios_ir.Graph.New(&arena)
    var b := helios.Builder.New(&arena, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildFrame.Outer())
    try b.EnterDefault(mut g)
    fs := try helios.OsrInPlaceState(mut g, 0, 0)
    dep := try helios.OsrBuildDepTest(mut g, helios_ir.EntryBlock, fs)
    _ = try helios.OsrExitInPlace(mut g, dep.invalid, 0, 0)
    b.SetBlock(dep.valid)
    var p := helios.BuildPass.New(&arena, b, helios.BuildGeneric(unused: 0), BldNoCells(unused: 0), 0)
    _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
    Assert(CheckEntryDep(&g).IsNone())
    Assert((try FirstFinding(&g, &arena)).IsNone())
    // An arbitrary branch after the load is no test.
    entry_term := g.Terminator(helios_ir.EntryBlock)
    cmp := g.Input(entry_term, 0)
    bit := try g.InsertBefore(entry_term, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, helios_ir.NoInputs)
    try g.SetImm(bit, 1)
    try g.SetInput(entry_term, 0, bit)
    Assert(OsrFoundAt(CheckEntryDep(&g), entry_term))
    try g.SetInput(entry_term, 0, cmp)
    // Test the pre-validation byte on the retry edge. Validation can have changed it.
    slow := g.Succs(helios_ir.EntryBlock)[1]
    again := g.Succs(slow)[0]
    check_result := g.Succs(again)[1]
    retry := g.Terminator(check_result)
    retry_cmp := g.Input(retry, 0)
    try g.SetInput(retry, 0, cmp)
    Assert(OsrFoundAt(CheckEntryDep(&g), retry))
    try g.SetInput(retry, 0, retry_cmp)
    Assert(CheckEntryDep(&g).IsNone())
    // Testing Sentinel again would route EXC to the TERM return. J44 checks TERM first on its own.
    sentinel := g.Succs(again)[0]
    tag := g.Input(g.Terminator(sentinel), 0)
    try g.SetImm(tag, u64(u8(helios_ir.TagKind.Sentinel)))
    Assert(OsrFoundAt(CheckEntryDep(&g), g.Terminator(sentinel)))
    try g.SetImm(tag, u64(u8(helios_ir.TagKind.Term)))
    // The INVALID edge cannot enter optimized code or loop into entry validation.
    rest := g.NodeAt(g.Terminator(dep.invalid)).frame_state
    j0 := try g.SetJump(dep.invalid, dep.valid)
    Assert(CheckEntryDep(&g).IsSome())
    j1 := try g.SetJump(dep.invalid, slow)
    Assert(j0 != j1 && CheckEntryDep(&g).IsSome())
    exit := try g.SetExit(dep.invalid, helios_ir.CheckKind.TierUp, rest)
    Assert(exit != helios_ir.NoNode && CheckEntryDep(&g).IsNone())
    // Seed 1: a call before the test.
    c := try g.InsertBefore(dep.load, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    Assert(OsrFoundAt(CheckEntryDep(&g), c))
    // Seed 3: an entry block whose test ends in no branch (its terminator replaced by a jump to VALID).
    var g3 := helios_ir.Graph.New(&arena)
    d3 := try helios.OsrBuildDepTest(mut g3, try g3.AddBlock(), helios_ir.NoFrameState)
    j := try g3.SetJump(helios_ir.EntryBlock, d3.valid)
    Assert(OsrFoundAt(CheckEntryDep(&g3), j))
    // Seed 2: the default entry as `EnterDefault` alone makes it: no test at all.
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g2)
    _ = p2
    Assert(OsrFoundAt(CheckEntryDep(&g2), helios_ir.NoNode))
}

test "L5-16 J44 row: a resume entry is clean and passes the SSA rows; a call inside or a load before its test is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // A generator, A = 1 (the generator object in r1), registers r2, r3:
    // `LdInt r2, 1; Yield r3, r2, 0; GenResumeMode r2, r3; Return r3`.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    cb.SetRegisters(2, 2)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(1)][..])
    y := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpIndex(0)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    live: [1]u16 = [0]
    _ = try cb.AddSuspend(y, live[..])
    rec := try cb.Build()
    var g := helios_ir.Graph.New(&arena)
    profs := try BldRan(&arena, 1)
    var p := try helios.SuspResumeBuild.New(&arena, mut g, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildGeneric(unused: 0), BldNoCells(unused: 0), 1)
    _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
    r := p.Entry()
    Assert(CheckEntryDep(&g).IsNone())
    Assert((try FirstFinding(&g, &arena)).IsNone())
    // Seed 1: a call inside the test, before its branch.
    inside := try g.InsertBefore(g.Next(r.dep_load), helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    Assert(OsrFoundAt(CheckEntryDep(&g), inside))
    // Seed 2: a frame load before the dependency test.
    x := try g.InsertBefore(r.dep_load, helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    Assert(OsrFoundAt(CheckEntryDep(&g), x))
}
