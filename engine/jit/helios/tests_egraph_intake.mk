// Why: E-graph intake must convert skeleton values and Refine nodes into distinct leaves, value-number detached pure cones, handle forward-id operands, and match stepped runs.
// What: Four unit tests (EgTestIr, EgTestBuildIr, EgTestRewriteAll) covering intake, leaf preservation, budget=1 equivalence, and Refine separation.
// How: Builds IR graphs with detached pure cones, out-of-order operand ids, phis, and Refine nodes, and compares unstepped vs budget=1 e-graph state.

import helios_ir
import layout

// The IR nodes of the intake graph the assertions name.
struct EgTestIr {
    x: helios_ir.NodeId
    add0: helios_ir.NodeId
    mul1: helios_ir.NodeId
    subxx: helios_ir.NodeId
    negneg: helios_ir.NodeId
    dup1: helios_ir.NodeId
    dup2: helios_ir.NodeId
    late_user: helios_ir.NodeId
    late: helios_ir.NodeId
    phi: helios_ir.NodeId
    neg_phi: helios_ir.NodeId
    load: helios_ir.NodeId
    via_load: helios_ir.NodeId
}

// b0: x = UnboxInt32(arg0) and pure nodes detached from the skeleton (O2's form): x + 0, x * 1, x - x,
// -(-x), two identical x + 1, a node whose operand is replaced by a later node, and a load's value + 1; b0 jumps to
// b1, whose phi takes -(x); -(phi) must not fold through the phi. b1 returns.
EgTestBuildIr(g: mut helios_ir.Graph): layout.CompileError!EgTestIr {
    nb := helios_ir.NoBlock
    ri := helios_ir.Rep.Int32
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, ri, [p][..])
    zero := try g.AddImm(nb, helios_ir.Op.ConstInt32, ri, 0, helios_ir.NoInputs)
    one := try g.AddImm(nb, helios_ir.Op.ConstInt32, ri, 1, helios_ir.NoInputs)
    add0 := try g.Add(nb, helios_ir.Op.Int32Add, ri, [x, zero][..])
    mul1 := try g.Add(nb, helios_ir.Op.Int32Mul, ri, [one, x][..])
    subxx := try g.Add(nb, helios_ir.Op.Int32Sub, ri, [x, x][..])
    neg := try g.Add(nb, helios_ir.Op.Int32Neg, ri, [x][..])
    negneg := try g.Add(nb, helios_ir.Op.Int32Neg, ri, [neg][..])
    dup1 := try g.Add(nb, helios_ir.Op.Int32Add, ri, [x, one][..])
    dup2 := try g.Add(nb, helios_ir.Op.Int32Add, ri, [one, x][..])
    two := try g.AddImm(nb, helios_ir.Op.ConstInt32, ri, 2, helios_ir.NoInputs)
    late_user := try g.Add(nb, helios_ir.Op.Int32Sub, ri, [x, two][..])
    late := try g.Add(nb, helios_ir.Op.Int32Mul, ri, [x, x][..])
    // late_user's operand 1 is now late, made after it.
    try g.ReplaceUses(two, late)
    obj := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
    load := try g.AddImm(b0, helios_ir.Op.LoadField, ri, 8, [obj][..])
    via_load := try g.Add(nb, helios_ir.Op.Int32Add, ri, [load, one][..])
    _ = try g.SetJump(b0, b1)
    phi := try g.AddPhi(b1, ri)
    try g.SetInput(phi, 0, neg)
    neg_phi := try g.Add(nb, helios_ir.Op.Int32Neg, ri, [phi][..])
    r := try g.Add(b1, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [neg_phi][..])
    _ = try g.SetReturn(b1, r)
    return EgTestIr(
        x: x,
        add0: add0,
        mul1: mul1,
        subxx: subxx,
        negneg: negneg,
        dup1: dup1,
        dup2: dup2,
        late_user: late_user,
        late: late,
        phi: phi,
        neg_phi: neg_phi,
        load: load,
        via_load: via_load,
    )
}

test "L7-03 e-graph intake: rules, value numbering, leaves, a late operand, a phi never rewritten" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ir := try EgTestBuildIr(mut g)
    var eg := try Egraph.New(&arena, &g, EgTestMatch)
    _ = try RunStepped(mut eg, mut g, 1 << 30)
    x := eg.ClassOf(ir.x)
    Assert(eg.Same(eg.ClassOf(ir.add0), x) && eg.Same(eg.ClassOf(ir.mul1), x) && eg.Same(eg.ClassOf(ir.negneg), x))
    zero := eg.ClassOf(ir.subxx)
    Assert(eg.IsUnion(zero))
    // Value numbering across the IR: x + 1 and 1 + x are one node.
    Assert(eg.ClassOf(ir.dup1) == eg.ClassOf(ir.dup2))
    // The late operand entered before its user, and the user's operand is it.
    lu := eg.ClassOf(ir.late_user)
    Assert(lu != EgraphNone && eg.Arg(lu, 1) == eg.ClassOf(ir.late) && eg.ClassOf(ir.late) < lu)
    // The load and the phi are leaves, named by their IR ids.
    ld := eg.ClassOf(ir.load)
    ph := eg.ClassOf(ir.phi)
    Assert(eg.IsLeaf(ld) && eg.Imm(ld) == u64(ir.load) && eg.IsLeaf(ph) && eg.Imm(ph) == u64(ir.phi))
    // -(phi) where the phi's input is -(x): no rule matches through the phi, and the phi's class is the leaf alone.
    np := eg.ClassOf(ir.neg_phi)
    Assert(eg.IsNode(np) && !eg.Same(np, x) && eg.Result(ph) == ph && eg.FirstNode(ph) == EgraphNone)
    // Every operand id is lower than its user's: the graph is acyclic and ids are topological.
    for i in 0..eg.Count() {
        n := Trunc[u32](i)
        for k in 0..3 {
            a := eg.Arg(n, k)
            Assert(a == EgraphNone || a < n)
        }
    }
}

// Rewrites every int32 node it is given to a fresh constant (unsound by design; a right side keeps the node's
// representation, as `Rewrite` requires), and fails the intake (so the test) if it is ever given anything but a
// pure e-node.
EgTestRewriteAll(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if !eg.IsNode(n) {
        fail layout.CompileError.Verify()
    }
    if eg.Rep(n) != helios_ir.Rep.Int32 || eg.Op(n) == helios_ir.Op.ConstInt32 {
        return
    }
    c := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0xC0DE_0000 + u64(n), EgraphNoArgs)
    _ = try eg.Rewrite(n, c)
}

test "L7-03 e-graph intake: the driver never hands the matcher a leaf, so a phi is never rewritten" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ir := try EgTestBuildIr(mut g)
    var eg := try Egraph.New(&arena, &g, EgTestRewriteAll)
    _ = try RunStepped(mut eg, mut g, 1 << 30)
    var leaves := 0
    for i in 0..eg.Count() {
        n := Trunc[u32](i)
        if eg.IsLeaf(n) {
            // Alone in its class: no rewrite reached it.
            Assert(eg.Result(n) == n && eg.FirstNode(n) == EgraphNone && eg.Find(n) == n)
            leaves += 1
        } else if eg.IsNode(n) && eg.Rep(n) == helios_ir.Rep.Int32 && eg.Op(n) != helios_ir.Op.ConstInt32 {
            Assert(eg.IsUnion(eg.Result(n)))
        }
    }
    // The skeleton values pure nodes use are leaves: the phi and the load among them.
    Assert(leaves >= 2 && eg.IsLeaf(eg.ClassOf(ir.phi)) && eg.IsLeaf(eg.ClassOf(ir.load)))
}

test "L7-03 e-graph intake: stepped with budget 1 equals unstepped (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try EgTestBuildIr(mut g1)
    _ = try EgTestBuildIr(mut g2)
    var e1 := try Egraph.New(&arena, &g1, EgTestMatch)
    var e2 := try Egraph.New(&arena, &g2, EgTestMatch)
    steps1 := try RunStepped(mut e1, mut g1, 1)
    steps2 := try RunStepped(mut e2, mut g2, 1 << 30)
    Assert(steps1 > g1.NodeCount() && steps2 == 1)
    Assert(e1.Count() == e2.Count())
    for i in 0..e1.Count() {
        n := Trunc[u32](i)
        Assert(e1.nodes[i].op == e2.nodes[i].op && e1.nodes[i].kind == e2.nodes[i].kind && e1.Imm(n) == e2.Imm(n))
        Assert(e1.Arg(n, 0) == e2.Arg(n, 0) && e1.Arg(n, 1) == e2.Arg(n, 1) && e1.Arg(n, 2) == e2.Arg(n, 2))
        Assert(e1.Result(n) == e2.Result(n) && e1.Find(n) == e2.Find(n))
    }
    for i in 0..g1.NodeCount() {
        Assert(e1.ClassOf(Trunc[u32](i)) == e2.ClassOf(Trunc[u32](i)))
    }
}

test "L7-03 e-graph intake: a Refine is a leaf, so one fact on two paths is two values, never one node" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ri := helios_ir.Rep.Int32
    // Both paths under the true edge of x < 10 refine x by the same fact.
    b0 := try g.AddBlock()
    fork := try g.AddBlock()
    cold := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, ri, [p][..])
    ten := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, ri, 10, helios_ir.NoInputs)
    one := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, ri, 1, helios_ir.NoInputs)
    lt := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, ten][..])
    _ = try g.SetBranch(b0, lt, fork, cold)
    _ = try g.SetReturn(cold, p)
    lt_one := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, one][..])
    _ = try g.SetBranch(fork, lt_one, b1, b2)
    var refs: [2]helios_ir.NodeId = [helios_ir.NoNode; 2]
    var adds: [2]helios_ir.NodeId = [helios_ir.NoNode; 2]
    for i, b in [b1, b2] {
        refs[i] = try g.AddImm(b, helios_ir.Op.Refine, ri, u64(u8(helios_ir.CmpCode.Lt)), [x, ten][..])
        adds[i] = try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, ri, [refs[i], one][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [adds[i]][..]))
    }
    var split := SkelSplit.New(&g)
    _ = try RunStepped(mut split, mut g, 1 << 30)
    Assert(g.First(b1) == refs[0] && g.First(b2) == refs[1])
    var eg := try Egraph.New(&arena, &g, EgTestNoRules)
    _ = try RunStepped(mut eg, mut g, 1 << 30)
    r0 := eg.ClassOf(refs[0])
    r1 := eg.ClassOf(refs[1])
    Assert(eg.IsLeaf(r0) && eg.IsLeaf(r1) && r0 != r1 && eg.Imm(r0) == u64(refs[0]))
    // Their users stay apart too: value numbering never merges what the two edges know.
    Assert(eg.ClassOf(adds[0]) != eg.ClassOf(adds[1]))
    _ = try EgTestExtract(&arena, &eg, mut g)
    Assert(g.First(b1) == refs[0] && g.First(b2) == refs[1])
    Assert(try LoopTestSsa(&g, &arena))
    for arg in [i32(0), 2, 9, 10] {
        o := try EgTestRun(&arena, &g, arg, 0)
        want := if arg < 10 { arg + 1 } else { arg }
        Assert(o.kind == OutcomeKind.Returned && o.value == HtW(want))
    }
}
