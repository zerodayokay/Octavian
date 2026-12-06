// Why: Loop shaping, loop cloning (peeling and versioning), and skeleton splitting must preserve runtime execution outcomes across boundary inputs.
// What: `LoopOutcomeArgs`, `LoopSameOutcomes`, `LoopRunOn`, and 3 `test` blocks comparing pre- and post-pass interpreter outcomes.
// How: Executes graphs before and after `LoopShape`, `CloneLoop`, and `SkelSplit` across int32 boundary trip counts (`0`, `1`, `-1`, `-2^31`, `2^31 - 1`) and non-numbers, verifying identical outcomes and heap states.

import helios_ir
import layout
import oct_heap.word

// The boundary inputs of argument 0.
LoopOutcomeArgs(): [9]u64 {
    return [HtW(0), HtW(1), HtW(2), HtW(7), HtW(8), HtW(-1), HtW(-2147483648), HtW(2147483647), word.Undefined]
}

// True when `g1` and `g2` run to the same outcome and model state on every boundary input (argument 1 is 5).
LoopSameOutcomes(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph): layout.CompileError!bool {
    for x in LoopOutcomeArgs() {
        inputs := HtInputs(x, HtW(5))
        var m1 := try Model.New(a, 7, 20000)
        var m2 := try Model.New(a, 7, 20000)
        o1 := try Run(a, g1, inputs[..], mut m1)
        o2 := try Run(a, g2, inputs[..], mut m2)
        if o1.kind == OutcomeKind.Malformed || o1.kind == OutcomeKind.Unsupported || !o1.Same(&o2) || !m1.SameState(&m2) {
            return false
        }
    }
    return true
}

// The outcome of running `g` with argument 0 `x` and argument 1 five.
LoopRunOn(a: &Arena, g: &helios_ir.Graph, x: u64): layout.CompileError!Outcome from a {
    inputs := HtInputs(x, HtW(5))
    var m := try Model.New(a, 7, 20000)
    return try Run(a, g, inputs[..], mut m)
}

test "L7-02 loop shaping keeps the Outcome: the nest with a multi-level exit, the merged preheader" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var before := helios_ir.Graph.New(&arena)
    var after := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut before)
    _ = try LoopBuildNest(mut after)
    try LoopTestShape(mut after, &arena)
    Assert(try LoopSameOutcomes(&arena, &before, &after))
    // The runs are real: n = 2 leaves by the outer loop's exit, n = 8 by the early exit at j == 7, with other values.
    two := try LoopRunOn(&arena, &after, HtW(2))
    eight := try LoopRunOn(&arena, &after, HtW(8))
    Assert(two.kind == OutcomeKind.Returned && eight.kind == OutcomeKind.Returned && !two.Same(&eight))
    var p1 := helios_ir.Graph.New(&arena)
    var p2 := helios_ir.Graph.New(&arena)
    _ = try LoopBuildPeel(mut p1)
    _ = try LoopBuildPeel(mut p2)
    try LoopTestShape(mut p2, &arena)
    Assert(try LoopSameOutcomes(&arena, &p1, &p2))
    Assert((try LoopRunOn(&arena, &p2, HtW(3))).value == HtW(3))
    Assert((try LoopRunOn(&arena, &p2, HtW(2147483647))).kind == OutcomeKind.OutOfFuel)
}

test "L7-02 CloneLoop keeps the Outcome: a peeled iteration, and a versioned nest down either copy" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Peeling.
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    _ = try LoopBuildPeel(mut orig)
    ps := try LoopBuildPeel(mut g)
    try LoopTestShape(mut g, &arena)
    tree := try LoopTestTree(&g, &arena)
    pre := tree.LoopAt(0).preheader
    entry := g.Input(ps.i, LoopTestSlot(&g, ps.header, pre))
    clone := try CloneLoop(mut g, &tree, 0, ps.header, &arena)
    _ = try g.SetJump(pre, clone.Header())
    try g.SetInput(clone.Node(ps.i), LoopTestSlot(&g, clone.Header(), pre), entry)
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    // Versioning the nest: the preheader branches on a constant to the original (1) or the copy (0).
    var nest := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut nest)
    for bit in 0..2 {
        var v := helios_ir.Graph.New(&arena)
        ns := try LoopBuildNest(mut v)
        try LoopTestShape(mut v, &arena)
        vt := try LoopTestTree(&v, &arena)
        vpre := vt.LoopAt(0).preheader
        header := vt.LoopAt(0).header
        ventry := v.Input(ns.i, LoopTestSlot(&v, header, vpre))
        copy := try CloneLoop(mut v, &vt, 0, helios_ir.NoBlock, &arena)
        c := try v.AddImm(vpre, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, u64(Trunc[u32](bit)), helios_ir.NoInputs)
        _ = try v.SetBranch(vpre, c, header, copy.Header())
        try v.SetInput(ns.i, LoopTestSlot(&v, header, vpre), ventry)
        try v.SetInput(copy.Node(ns.i), LoopTestSlot(&v, copy.Header(), vpre), ventry)
        Assert(try LoopSameOutcomes(&arena, &nest, &v))
    }
}

test "L7-02 skeleton split keeps the Outcome on passing and failing checks" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var before := helios_ir.Graph.New(&arena)
    var after := helios_ir.Graph.New(&arena)
    _ = try SkelBuild(mut before)
    _ = try SkelBuild(mut after)
    var pass := SkelSplit.New(&after)
    _ = try RunStepped(mut pass, mut after, 1)
    Assert(try LoopSameOutcomes(&arena, &before, &after))
    // The guards fire as the checks did: a non-int exits at the tag check, 2^31 - 1 + 5 at the overflow check.
    Assert((try LoopRunOn(&arena, &after, word.Undefined)).check == helios_ir.CheckKind.Int32)
    Assert((try LoopRunOn(&arena, &after, HtW(2147483647))).check == helios_ir.CheckKind.NoOverflow)
    Assert((try LoopRunOn(&arena, &after, HtW(1))).check == helios_ir.CheckKind.Bounds)
}
