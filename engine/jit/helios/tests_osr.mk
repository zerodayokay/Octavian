// Why: On-stack replacement (OSR) entry graphs must load live header cells and registers in cell order, zero dead registers, validate code state, guard loop assumptions, and match normal execution.
// What: `OsrHeader`, `OsrNoGuards`, `OsrFp`, `OsrHook`, `OsrBuild`, `OsrBuildNormal`, `OsrModel`, `OsrModelValidation`, `OsrRun`, `OsrRefused`, and 5 `test` blocks.
// How: Builds OSR entry graphs at loop headers from synthetic bytecode, checks `VALID`/`INVALID`/`UNVALIDATED` transitions, guard ledgers, stepped parity, and clean refusals of invalid headers or dead guards.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.stack
import oct_heap.word
import oct_object.protector

// The loop header's offset in `BldEmitLoop`'s bytecode.
const OsrHeader: u32 = 3

// No guards.
const OsrNoGuards: []OsrGuard = []

// The frame address the tests hand an OSR entry.
const OsrFp: u64 = 0x10_0000

// A lowering that makes real nodes for `LdInt`, `Lt` and `AddImm`, so a run's values do not depend on calls a graph
// makes before the header (`BuildGeneric` makes each a call whose result is the model's, keyed by call order).
struct OsrHook {
    unused: u8
}

impl BuildLowering for OsrHook {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        blk := b.Block()
        match ins.op {
            ops.Op.LdInt {
                v := try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](ins.operands[1].val)), helios_ir.NoInputs)
                try b.SetReg(int(ins.operands[0].val), v)
                return helios_ir.NoNode
            }
            ops.Op.Lt {
                x := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [try b.Reg(int(ins.operands[1].val))][..])
                y := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [try b.Reg(int(ins.operands[2].val))][..])
                c := try g.Add(blk, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, y][..])
                try b.SetReg(int(ins.operands[0].val), try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [c][..]))
                return helios_ir.NoNode
            }
            ops.Op.AddImm {
                x := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [try b.Reg(int(ins.operands[1].val))][..])
                k := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](ins.operands[2].val)), helios_ir.NoInputs)
                s := try g.Add(blk, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, k][..])
                try b.SetReg(int(ins.operands[0].val), try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..]))
                return helios_ir.NoNode
            }
            _ {
                var stub := BuildGeneric(unused: 0)
                return try stub.Lower(b, g, cells, ins)
            }
        }
    }
}

// The OSR graph of `rec` at the header with `guards`, cell `held` holding, built in steps of `budget` into `g`.
OsrBuild(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, guards: []OsrGuard, held: u32, g: mut helios_ir.Graph, budget: int): layout.CompileError!OsrPass[OsrHook, BldCells] from a, rec, profs {
    var p := try OsrPass.New(a, g, CompileInput(rec: rec, profiles: profs), OsrHook(unused: 0), BldCells(held: held), OsrHeader, guards)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// The normal graph of `rec` (default entry, from offset 0) with the same lowering.
OsrBuildNormal(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, g: mut helios_ir.Graph): layout.CompileError!void {
    var b := Builder.New(a, CompileInput(rec: rec, profiles: profs), BuildFrame.Outer())
    try b.EnterDefault(g)
    dep := try OsrBuildDepTest(g, helios_ir.EntryBlock, helios_ir.NoFrameState)
    _ = try OsrExitInPlace(g, dep.invalid, 0, 0)
    b.SetBlock(dep.valid)
    var p := BuildPass.New(a, b, OsrHook(unused: 0), BldCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p, g, DefaultStepBudget)
}

// A model whose dependency byte is `dep` and whose Lumen frame holds the loop's state at the header: bound `n`,
// counter `i`, and `junk` in the dead registers r3 and r4.
OsrModel(a: &Arena, dep: u8, n: u64, i: u64, junk: u64): layout.CompileError!Model from a {
    var m := try Model.New(a, 7, 20000)
    f := helios_ir.LocSet.Frame()
    try m.Write(ModelClass.Global, OsrDepCell, 0, helios_ir.LocSet.Globals(), u64(dep))
    try m.Write(ModelClass.Frame, stack.CellArgc, 0, f, 1)
    try m.Write(ModelClass.Frame, stack.CellCallee, 0, f, HtObj(1))
    try m.Write(ModelClass.Frame, stack.CellNewTarget, 0, f, word.Undefined)
    try m.Write(ModelClass.Frame, stack.CellThis, 0, f, word.Undefined)
    try m.Write(ModelClass.Frame, stack.CellThis + 1, 0, f, n)
    try m.Write(ModelClass.Frame, stack.CellThis + 2, 0, f, i)
    try m.Write(ModelClass.Frame, stack.CellThis + 3, 0, f, junk)
    try m.Write(ModelClass.Frame, stack.CellThis + 4, 0, f, junk)
    try m.Write(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 3), 0, f, junk)
    try m.Write(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 4), 0, f, junk)
    return m
}

// The generic interpreter clobbers the byte on validation. Supply the shim's known result before the re-read.
OsrModelValidation(g: mut helios_ir.Graph, call: helios_ir.NodeId, state: u8): layout.CompileError!void {
    again := g.NodeAt(call).block
    if g.Succs(again).Len() != 2 {
        fail layout.CompileError.Internal()
    }
    reload := g.First(g.Succs(again)[1])
    if !OsrIsDepTest(&*g, reload) {
        fail layout.CompileError.Internal()
    }
    val := try g.InsertBefore(reload, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    try g.SetImm(val, u64(state))
    st := try g.InsertBefore(reload, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, [val][..])
    try g.SetImm(st, OsrDepCell)
    try g.SetLocs(st, helios_ir.LocSet.Globals())
}

// Runs OSR graph `g` over `m`.
OsrRun(a: &Arena, g: &helios_ir.Graph, m: mut Model): layout.CompileError!Outcome from a {
    inputs: [1]u64 = [OsrFp]
    return try Run(a, g, inputs[..], m)
}

// The immediates of block `b`'s nodes of op `op`, in list order, into `out`.
OsrImmsOf(g: &helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op, out: mut List[u64]): layout.CompileError!void {
    out.Clear()
    var n := g.First(b)
    for n != helios_ir.NoNode {
        if g.Op(n) == op {
            out.Push(g.NodeAt(n).imm) else { fail layout.CompileError.Internal() }
        }
        n = g.Next(n)
    }
}

// The position of the first node of op `op` in block `b`'s list, or -1.
OsrPosOf(g: &helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op): int {
    var k := 0
    var n := g.First(b)
    for n != helios_ir.NoNode {
        if g.Op(n) == op {
            return k
        }
        k += 1
        n = g.Next(n)
    }
    return -1
}

// An Int32 tag guard on register `reg` for the `Lt` site (offset 3), proved by realm cell `cell` when it holds.
OsrInt32Guard(reg: u32, cell: u32): OsrGuard {
    return OsrGuard(reg: reg, kind: helios_ir.CheckKind.Int32, op: helios_ir.Op.CheckTag, imm: u64(u8(helios_ir.TagKind.Int32)), site: OsrHeader, cell: Assumption(cluster: false, cell: cell))
}

test "L5-15 OSR entry: the header cells and every live register loaded in cell order, dead ones cleared, the jump to L" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var g := helios_ir.Graph.New(&arena)
    p := try OsrBuild(&arena, &rec, profs[..], OsrNoGuards, BuildNoCell, mut g, DefaultStepBudget)
    e := p.EntryBlock()
    var imms := List[u64].New(&arena)
    // argc, callee, new_target, this, r1, r2: r3 and r4 are dead at L and not loaded.
    try OsrImmsOf(&g, e, helios_ir.Op.OsrValue, mut imms)
    Assert(imms.Len() == 6)
    want: [6]u64 = [stack.CellArgc, stack.CellCallee, stack.CellNewTarget, stack.CellThis, stack.CellThis + 1, stack.CellThis + 2]
    for k in 0..6 {
        Assert(imms[k] == want[k])
    }
    // Cells 10 and 11 (r3, r4) get `undefined`, after the loads, from the frame's address.
    try OsrImmsOf(&g, e, helios_ir.Op.StoreRaw, mut imms)
    Assert(imms.Len() == 2 && imms[0] == 8 * (stack.CellThis + 3) && imms[1] == 8 * (stack.CellThis + 4))
    Assert(OsrPosOf(&g, e, helios_ir.Op.StoreRaw) > OsrPosOf(&g, e, helios_ir.Op.OsrValue))
    // The entry ends in the jump to the loop header, whose phis take the loaded values.
    t := g.Terminator(e)
    Assert(g.Op(t) == helios_ir.Op.Jump)
    h := g.Succs(e)[0]
    Assert(g.FirstPhi(h) != helios_ir.NoNode)
    // Only the header and what it reaches were built: no `LdInt` constant 0 (the block before L).
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.ConstTagged {
            Assert(g.NodeAt(n).imm != word.BoxInt32(0))
        }
    }
    // The graph is SSA, and the dependency test is the entry block's first memory access.
    Assert(OsrIsDepTest(&g, p.DepTest()) && g.NodeAt(p.DepTest()).block == helios_ir.EntryBlock)
}

test "L5-15 OSR entry: INVALID takes an all-Keep exit at L; VALID runs; UNVALIDATED validates first" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var g := helios_ir.Graph.New(&arena)
    p := try OsrBuild(&arena, &rec, profs[..], OsrNoGuards, BuildNoCell, mut g, DefaultStepBudget)
    x := p.InvalidExit()
    Assert(g.Op(x) == helios_ir.Op.Exit && OsrIsInPlace(&g, g.NodeAt(x).frame_state))
    Assert(g.FrameStateAt(g.NodeAt(x).frame_state).offset == OsrHeader)
    // INVALID: the exit, at L, keeping every cell (no value named), before any load.
    var mi := try OsrModel(&arena, protector.DepInvalid, HtW(5), HtW(2), HtObj(9))
    oi := try OsrRun(&arena, &g, mut mi)
    Assert(oi.kind == OutcomeKind.Exited && oi.node == x && oi.frames.Len() == 1 && oi.frames[0].offset == OsrHeader)
    for v in oi.frames[0].values {
        Assert(v == word.OptimizedOut)
    }
    // ... with no validation on the way (the slow path tests UNVALIDATED, not INVALID).
    Assert(mi.calls == 0)
    Assert(mi.Read(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 3), 0, helios_ir.LocSet.Empty()) == HtObj(9))
    // VALID: the loop runs on from i = 2 to the bound.
    var mv := try OsrModel(&arena, protector.DepValid, HtW(5), HtW(2), HtObj(9))
    ov := try OsrRun(&arena, &g, mut mv)
    Assert(ov.kind == OutcomeKind.Returned && ov.value == HtW(5))
    // The dead registers' cells hold `undefined`, seen on a run that leaves at once (no back-edge poll, a
    // call that may write the frame, after the stores).
    var mc := try OsrModel(&arena, protector.DepValid, HtW(2), HtW(2), HtObj(9))
    oc := try OsrRun(&arena, &g, mut mc)
    Assert(oc.kind == OutcomeKind.Returned && oc.value == HtW(2))
    Assert(mc.Read(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 3), 0, helios_ir.LocSet.Empty()) == word.Undefined)
    Assert(mc.Read(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 4), 0, helios_ir.LocSet.Empty()) == word.Undefined)
    // UNVALIDATED: the validation call (a safepoint with the in-place state) runs before the byte is read again.
    c := BldFirst(&g, helios_ir.Op.CallRuntime)
    Assert(c != helios_ir.NoNode && g.NodeAt(c).imm == OsrRtValidate && OsrIsInPlace(&g, g.NodeAt(c).frame_state))
    Assert(g.IsSafepoint(c))
    // ... and its repeated test goes to the entry's code on VALID, to the in-place exit otherwise.
    result := g.Succs(g.NodeAt(c).block)[1]
    Assert(g.Succs(result).Len() == 2 && g.Succs(result)[0] == p.EntryBlock() && g.Succs(result)[1] == g.NodeAt(x).block)
    // Drive the validation result in the model. With no loop iterations, validation is the only call.
    try OsrModelValidation(mut g, c, protector.DepValid)
    var mu := try OsrModel(&arena, protector.DepUnvalidated, HtW(2), HtW(2), HtObj(9))
    ou := try OsrRun(&arena, &g, mut mu)
    Assert(mu.calls == 1 && ou.kind == OutcomeKind.Returned && ou.value == HtW(2))
    // A sentinel takes precedence even if the normal completion would set VALID.
    for which in [helios_ir.SentinelTerm, helios_ir.SentinelExc] {
        var ms := try OsrModel(&arena, protector.DepUnvalidated, HtW(2), HtW(2), HtObj(9))
        try ms.ForceCall(1, if which == helios_ir.SentinelTerm { word.Term } else { word.Exc })
        os := try OsrRun(&arena, &g, mut ms)
        Assert(ms.calls == 1 && os.kind == OutcomeKind.Sentinel && os.value == which)
        Assert(ms.Read(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 3), 0, helios_ir.LocSet.Empty()) == HtObj(9))
    }
}

test "L5-15 OSR entry: guards at L exit with L's state; a ledger-held kind and a held cell are not guarded" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    guards: [1]OsrGuard = [OsrInt32Guard(2, 300)]
    var g := helios_ir.Graph.New(&arena)
    p := try OsrBuild(&arena, &rec, profs[..], guards[..], BuildNoCell, mut g, DefaultStepBudget)
    e := p.EntryBlock()
    chk := BldFirst(&g, helios_ir.Op.CheckTag)
    Assert(chk != helios_ir.NoNode && g.NodeAt(chk).block == e)
    // Between the loads and the clearing stores.
    Assert(OsrPosOf(&g, e, helios_ir.Op.CheckTag) > OsrPosOf(&g, e, helios_ir.Op.OsrValue))
    Assert(OsrPosOf(&g, e, helios_ir.Op.CheckTag) < OsrPosOf(&g, e, helios_ir.Op.StoreRaw))
    // Its state is L's: every live register and header cell named, the dead ones not.
    fs := g.NodeAt(chk).frame_state
    st := g.FrameStateAt(fs)
    Assert(st.offset == OsrHeader && st.pending == helios_ir.NoReg)
    for k in 0..helios_ir.FsRegs {
        Assert(g.FrameStateValue(fs, k) != helios_ir.NoNode)
    }
    Assert(g.FrameStateValue(fs, BuildFsSlot(1)) != helios_ir.NoNode && g.FrameStateValue(fs, BuildFsSlot(2)) == g.Input(chk, 0))
    Assert(g.FrameStateValue(fs, BuildFsSlot(3)) == helios_ir.NoNode && g.FrameStateValue(fs, BuildFsSlot(4)) == helios_ir.NoNode)
    // A counter that is no int32 exits there, with the frame's values.
    var m := try OsrModel(&arena, protector.DepValid, HtW(5), word.Undefined, HtObj(9))
    o := try OsrRun(&arena, &g, mut m)
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Int32 && o.frames[0].offset == OsrHeader)
    Assert(o.frames[0].values[BuildFsSlot(1)] == HtW(5) && o.frames[0].values[BuildFsSlot(2)] == word.Undefined)
    Assert(o.frames[0].values[helios_ir.FsCallee] == HtObj(1))
    Assert(m.Read(ModelClass.Raw, OsrFp + 8 * (stack.CellThis + 3), 0, helios_ir.LocSet.Empty()) == HtObj(9))
    // The ledger held Int32 at the site: no guard emitted.
    var held := try BldProfiles(&arena, 3, true)
    held[0].ledger = BuildLedgerBit(helios_ir.CheckKind.Int32)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try OsrBuild(&arena, &rec, held[..], guards[..], BuildNoCell, mut g2, DefaultStepBudget)
    Assert(BldCount(&g2, helios_ir.Op.CheckTag) == 0)
    // A held cell proves it: no guard, the cell recorded in `deps`.
    var g3 := helios_ir.Graph.New(&arena)
    p3 := try OsrBuild(&arena, &rec, profs[..], guards[..], 300, mut g3, DefaultStepBudget)
    Assert(BldCount(&g3, helios_ir.Op.CheckTag) == 0 && p3.Builder().Deps().Len() == 1 && p3.Builder().Deps()[0].cell == 300)
}

test "L5-15 OSR graph runs to the normal graph's Outcome from a model frame (17 6.4's int32 boundaries)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var normal := helios_ir.Graph.New(&arena)
    try OsrBuildNormal(&arena, &rec, profs[..], mut normal)
    var g := helios_ir.Graph.New(&arena)
    _ = try OsrBuild(&arena, &rec, profs[..], OsrNoGuards, BuildNoCell, mut g, DefaultStepBudget)
    // The bound: 0, 1, small counts, -1, -2^31, 2^31 - 1 (both run out of fuel), and a non-number.
    bounds: [8]u64 = [HtW(0), HtW(1), HtW(2), HtW(7), HtW(-1), HtW(-2147483648), HtW(2147483647), word.Undefined]
    for n in bounds {
        var mn := try OsrModel(&arena, protector.DepValid, n, HtW(0), HtObj(9))
        ins := HtInputs(n, word.Undefined)
        on := try Run(&arena, &normal, ins[..], mut mn)
        // OSR at the first arrival at L (i = 0), with junk in the dead registers.
        var mo := try OsrModel(&arena, protector.DepValid, n, HtW(0), HtObj(9))
        oo := try OsrRun(&arena, &g, mut mo)
        Assert(on.kind != OutcomeKind.Malformed && on.Same(&oo))
    }
    // OSR mid-loop (i = 3 of a bound of 7) ends as the normal run does.
    var mn := try OsrModel(&arena, protector.DepValid, HtW(7), HtW(0), HtObj(9))
    ins := HtInputs(HtW(7), word.Undefined)
    on := try Run(&arena, &normal, ins[..], mut mn)
    var mo := try OsrModel(&arena, protector.DepValid, HtW(7), HtW(3), HtObj(9))
    oo := try OsrRun(&arena, &g, mut mo)
    Assert(on.kind == OutcomeKind.Returned && on.Same(&oo))
}

test "L5-15 OSR build: stepped with budget 1 equals unstepped (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    guards: [1]OsrGuard = [OsrInt32Guard(2, BuildNoCell)]
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try OsrBuild(&arena, &rec, profs[..], guards[..], BuildNoCell, mut g1, 1)
    _ = try OsrBuild(&arena, &rec, profs[..], guards[..], BuildNoCell, mut g2, DefaultStepBudget)
    t1 := try PrintGraph(&arena, &g1)
    t2 := try PrintGraph(&arena, &g2)
    Assert(t1 == t2)
    // A guard on a register dead at L, and an offset that is no loop header, fail cleanly without panicking.
    bad: [1]OsrGuard = [OsrInt32Guard(3, BuildNoCell)]
    var g3 := helios_ir.Graph.New(&arena)
    Assert(OsrRefused(&arena, &rec, profs[..], bad[..], OsrHeader, mut g3))
    var g4 := helios_ir.Graph.New(&arena)
    Assert(OsrRefused(&arena, &rec, profs[..], OsrNoGuards, 0, mut g4))
    // A guard op that is no check of one tagged value: a call, a two-operand check, a value-producing check, a check
    // of an unboxed operand.
    not_checks: [4]helios_ir.Op = [helios_ir.Op.CallRuntime, helios_ir.Op.CheckBounds, helios_ir.Op.Int32NegChecked, helios_ir.Op.CheckShape]
    for op in not_checks {
        var one: [1]OsrGuard = [OsrInt32Guard(2, BuildNoCell)]
        one[0].op = op
        var gx := helios_ir.Graph.New(&arena)
        Assert(OsrRefused(&arena, &rec, profs[..], one[..], OsrHeader, mut gx))
    }
}

// True when the OSR build at `header` with `guards` fails.
OsrRefused(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, guards: []OsrGuard, header: u32, g: mut helios_ir.Graph): bool {
    var p := OsrPass.New(a, g, CompileInput(rec: rec, profiles: profs), OsrHook(unused: 0), BldCells(held: BuildNoCell), header, guards) else { return true }
    _ = RunStepped(mut p, g, DefaultStepBudget) else { return true }
    return false
}
