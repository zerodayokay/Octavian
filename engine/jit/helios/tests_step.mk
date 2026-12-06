// Why: Stepped dead-node elimination must match unbounded execution, collect dead cycles (such as unused loop phis), and clean up pure nodes queued by `ReplaceUses`.
// What: `HtDceGraph`, `HtBuildDce`, `HtBuildDeadCycle`, and 3 `test` blocks covering budget-1 stepping, dead loop cycles, and `ReplaceUses` cleanup.
// How: Builds small graphs with dead arithmetic chains, dead loop-phi cycles, and `ReplaceUses`-orphaned pure nodes, comparing `DeadNodeStep` with budget 1 against a single unbounded run.

import helios_ir
import layout

// The nodes of the test graph the assertions name.
struct HtDceGraph {
    live: helios_ir.NodeId
    dead_chain_end: helios_ir.NodeId
    dead_chain_start: helios_ir.NodeId
    kept_by_state: helios_ir.NodeId
    dead_phi: helios_ir.NodeId
    store: helios_ir.NodeId
}

// b0: params, a live sum, a dead chain of three pure nodes, a value only a guard's frame state names, a store that
// stays (it has an effect), and a branch to the loop b1, whose dead phi has no use; b1 returns.
HtBuildDce(g: mut helios_ir.Graph): layout.CompileError!HtDceGraph {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    live := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, x][..])
    d1 := try g.Add(b0, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [x, live][..])
    d2 := try g.Add(b0, helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, [d1][..])
    d3 := try g.Add(b0, helios_ir.Op.Int32Not, helios_ir.Rep.Int32, [d2][..])
    kept := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [live][..])
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, kept][..])
    c := try g.Add(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetFrameState(guard, fs)
    obj := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
    store := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 8, [obj, p][..])
    _ = try g.SetJump(b0, b1)
    phi := try g.AddPhi(b1, helios_ir.Rep.Int32)
    try g.SetInput(phi, 0, d3)
    r := try g.Add(b1, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [live][..])
    _ = try g.SetReturn(b1, r)
    return HtDceGraph(live: live, dead_chain_end: d3, dead_chain_start: d1, kept_by_state: kept, dead_phi: phi, store: store)
}

test "L5-03 stepped dead-node removal: budget 1 gives the unstepped result" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var stepped := helios_ir.Graph.New(&arena)
    var whole := helios_ir.Graph.New(&arena)
    ns := try HtBuildDce(mut stepped)
    _ = try HtBuildDce(mut whole)
    var p1 := try DeadNodes.New(&arena, &stepped)
    steps1 := try RunStepped(mut p1, mut stepped, 1)
    var p2 := try DeadNodes.New(&arena, &whole)
    steps2 := try RunStepped(mut p2, mut whole, 1 << 30)
    // One node per step takes many steps; one unbounded step takes one.
    Assert(steps1 > 20 && steps2 == 1)
    Assert(stepped.NodeCount() == whole.NodeCount())
    for i in 0..stepped.NodeCount() {
        n := Trunc[u32](i)
        Assert(stepped.IsDead(n) == whole.IsDead(n))
    }
    // What went and what stayed.
    Assert(stepped.IsDead(ns.dead_phi) && stepped.IsDead(ns.dead_chain_end) && stepped.IsDead(ns.dead_chain_start))
    Assert(!stepped.IsDead(ns.live) && !stepped.IsDead(ns.kept_by_state) && !stepped.IsDead(ns.store))
    // A second run removes nothing more.
    var p3 := try DeadNodes.New(&arena, &stepped)
    _ = try RunStepped(mut p3, mut stepped, 3)
    for i in 0..stepped.NodeCount() {
        n := Trunc[u32](i)
        Assert(stepped.IsDead(n) == whole.IsDead(n))
    }
}

// b0 jumps to the loop b1, whose phi and its increment use only each other (a dead induction cycle); b1 leaves to b2,
// which returns the parameter.
HtBuildDeadCycle(g: mut helios_ir.Graph): layout.CompileError![2]helios_ir.NodeId {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    zero := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    one := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)
    c := try g.Add(b1, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p][..])
    _ = try g.SetBranch(b1, c, b1, b2)
    phi := try g.AddPhi(b1, helios_ir.Rep.Int32)
    inc := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi, one][..])
    try g.SetInput(phi, 0, zero)
    try g.SetInput(phi, 1, inc)
    _ = try g.SetReturn(b2, p)
    return [phi, inc]
}

test "L5-03 dead-node removal removes a dead cycle (a loop phi and its increment), stepped or not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for budget in [1, 1 << 30] {
        var g := helios_ir.Graph.New(&arena)
        cyc := try HtBuildDeadCycle(mut g)
        var pass := try DeadNodes.New(&arena, &g)
        _ = try RunStepped(mut pass, mut g, budget)
        Assert(g.IsDead(cyc[0]) && g.IsDead(cyc[1]))
        // The parameter and the branch's test stay: the terminators use them.
        Assert(!g.IsDead(g.Input(g.Terminator(2), 0)) && !g.IsDead(g.Input(g.Terminator(1), 0)))
    }
}

test "L5-03 dead-node removal removes a pure node ReplaceUses left on its list" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    old := try g.Add(b, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, x][..])
    new := try g.Add(b, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, [x, x][..])
    r := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [old][..])
    _ = try g.SetReturn(b, r)
    try g.ReplaceUses(old, new)
    var pass := try DeadNodes.New(&arena, &g)
    _ = try RunStepped(mut pass, mut g, 2)
    Assert(g.IsDead(old) && !g.IsDead(new) && !g.IsDead(x) && g.Input(r, 0) == new)
}
