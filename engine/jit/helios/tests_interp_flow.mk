// Why: The IR interpreter must handle loop phis, duplicate switch targets, detached pure nodes, rematerialization recipes, fuel limits, and malformed graphs cleanly.
// What: `HtSumLoop`, `HtRematExit`, and 6 `test` blocks covering placed/detached loop phis, duplicate switch edges, `ReturnSentinel`/`Exit`, `RematObject` exits, malformed/vector errors, and `Model` equality.
// How: Runs small control-flow graphs through the IR interpreter and checks edge-indexed phi evaluation, re-evaluation of detached pure nodes per visit, and deterministic error reporting.

import helios_ir
import layout
import oct_heap.word

// The sum 0 + 1 + ... + (n - 1) by a loop: b0 -> b1 (header: i, s) -> b2 (body) -> b1, b1 -> b3 returns s. The
// body's i + 1 is detached when `detach` holds, so the interpreter evaluates it in each visit of b2.
HtSumLoop(g: mut helios_ir.Graph, detach: bool): layout.CompileError!void {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try HtArg(g, b0, 0)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    zero := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    one := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)
    i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    s := try g.AddPhi(b1, helios_ir.Rep.Int32)
    c := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b1, c, b2, b3)
    s2 := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, i][..])
    i2 := try g.Add(if detach { helios_ir.NoBlock } else { b2 }, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, one][..])
    _ = try g.SetJump(b2, b1)
    try g.SetInputs(i, [zero, i2][..])
    try g.SetInputs(s, [zero, s2][..])
    r := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..])
    _ = try g.SetReturn(b3, r)
}

test "L7-31 interpreter: a loop's phis take their operand for the edge entered, placed and detached alike" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var placed := helios_ir.Graph.New(&arena)
    try HtSumLoop(mut placed, false)
    var floating := helios_ir.Graph.New(&arena)
    try HtSumLoop(mut floating, true)
    for n in [0, 1, 10, 100] {
        want := HtW(Trunc[i32](n * (n - 1) / 2))
        a := try HtRunOn(&arena, &placed, [HtW(Trunc[i32](n)), HtW(0)][..])
        b := try HtRunOn(&arena, &floating, [HtW(Trunc[i32](n)), HtW(0)][..])
        Assert(a.kind == OutcomeKind.Returned && a.value == want && a.Same(&b))
    }
    // A loop that never ends runs out of fuel.
    var m := try Model.New(&arena, 7, 50)
    ins := HtInputs(HtW(1000000), HtW(0))
    o := try Run(&arena, &placed, ins[..], mut m)
    Assert(o.kind == OutcomeKind.OutOfFuel)
}

test "L7-31 interpreter: a switch that names one block twice enters it by the right edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    p := try HtArg(mut g, b0, 0)
    k := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    _ = try g.SetSwitch(b0, k, [u32(10), 20][..], [b1, b1][..], b1)
    phi := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    try g.SetInputs(phi, [try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, HtW(1), helios_ir.NoInputs), try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, HtW(2), helios_ir.NoInputs), try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, HtW(3), helios_ir.NoInputs)][..])
    _ = try g.SetReturn(b1, phi)
    Assert((try HtRunOn(&arena, &g, [HtW(10), HtW(0)][..])).value == HtW(1))
    Assert((try HtRunOn(&arena, &g, [HtW(20), HtW(0)][..])).value == HtW(2))
    Assert((try HtRunOn(&arena, &g, [HtW(-1), HtW(0)][..])).value == HtW(3))
}

test "L7-31 interpreter: ReturnSentinel and Exit end the run with their immediate, kind and frame state" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    p := try HtArg(mut g, b0, 0)
    c := try g.Add(b0, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    _ = try g.SetReturnSentinel(b1, helios_ir.SentinelTerm)
    _ = try g.SetExit(b2, helios_ir.CheckKind.Unreached, try HtState(mut g, 9, p))
    s := try HtRunOn(&arena, &g, [word.True, HtW(0)][..])
    Assert(s.kind == OutcomeKind.Sentinel && s.value == helios_ir.SentinelTerm)
    e := try HtRunOn(&arena, &g, [word.False, HtW(0)][..])
    Assert(e.kind == OutcomeKind.Exited && e.check == helios_ir.CheckKind.Unreached)
    Assert(e.frames.Len() == 1 && e.frames[0].offset == 9 && e.frames[0].values[4] == word.False)
}

// A guard that always fails, whose frame state names a rematerialized object of shape 3 with fields p0 and `field`.
HtRematExit(g: mut helios_ir.Graph, field: u64): layout.CompileError!void {
    b := try g.AddBlock()
    p := try HtArg(g, b, 0)
    f := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, field, helios_ir.NoInputs)
    obj := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 3, [p, f][..])
    args := try g.Add(helios_ir.NoBlock, helios_ir.Op.RematArguments, helios_ir.Rep.Tagged, [p][..])
    fs := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, obj, args][..])
    no := try g.AddImm(b, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 0, helios_ir.NoInputs)
    guard := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [no][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Hoist)
    try g.SetFrameState(guard, fs)
    _ = try g.SetReturn(b, p)
}

test "L7-31 interpreter: an exit names a rematerialized object by its shape and fields" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := helios_ir.Graph.New(&arena)
    try HtRematExit(mut g1, HtW(4))
    var g2 := helios_ir.Graph.New(&arena)
    try HtRematExit(mut g2, HtW(4))
    var g3 := helios_ir.Graph.New(&arena)
    try HtRematExit(mut g3, HtW(5))
    o1 := try HtRunOn(&arena, &g1, [HtW(1), HtW(0)][..])
    o2 := try HtRunOn(&arena, &g2, [HtW(1), HtW(0)][..])
    o3 := try HtRunOn(&arena, &g3, [HtW(1), HtW(0)][..])
    Assert(o1.kind == OutcomeKind.Exited && o1.check == helios_ir.CheckKind.Hoist)
    Assert(o1.Same(&o2) && !o1.Same(&o3))
}

test "L7-31 interpreter: a malformed graph or a vector op ends the run with Malformed or Unsupported, never a panic" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // No blocks; a block with no terminator.
    var empty := helios_ir.Graph.New(&arena)
    Assert((try HtRunOn(&arena, &empty, [HtW(0), HtW(0)][..])).kind == OutcomeKind.Malformed)
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    p := try HtArg(mut g, b, 0)
    m1 := try HtRunOn(&arena, &g, [HtW(0), HtW(0)][..])
    Assert(m1.kind == OutcomeKind.Malformed && m1.why.StartsWith(InterpSentinel))
    // A use of a node that has not run (it comes later in the block).
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    y := try g.Add(b, helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, [x][..])
    try g.SetInput(x, 0, y)
    _ = try g.SetReturn(b, p)
    Assert((try HtRunOn(&arena, &g, [HtW(0), HtW(0)][..])).kind == OutcomeKind.Malformed)
    // An unset operand, and a removed one.
    try g.SetInput(x, 0, helios_ir.NoNode)
    Assert((try HtRunOn(&arena, &g, [HtW(0), HtW(0)][..])).kind == OutcomeKind.Malformed)
    try g.SetInput(x, 0, p)
    try g.Remove(p)
    Assert((try HtRunOn(&arena, &g, [HtW(0), HtW(0)][..])).kind == OutcomeKind.Malformed)
    // A vector op.
    var v := helios_ir.Graph.New(&arena)
    vb := try v.AddBlock()
    vp := try HtArg(mut v, vb, 0)
    _ = try v.AddImm(vb, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vp][..])
    _ = try v.SetReturn(vb, vp)
    u := try HtRunOn(&arena, &v, [HtW(0), HtW(0)][..])
    Assert(u.kind == OutcomeKind.Unsupported)
}

test "L7-31 interpreter: two models agree on their state when the runs wrote the same values" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var m1 := try Model.New(&arena, 7, 10)
    var m2 := try Model.New(&arena, 7, 10)
    try m1.Write(ModelClass.Field, 1, 8, helios_ir.LocSet.Empty(), 5)
    try m2.Write(ModelClass.Field, 1, 8, helios_ir.LocSet.Empty(), 5)
    Assert(m1.SameState(&m2))
    try m2.Write(ModelClass.Field, 1, 16, helios_ir.LocSet.Empty(), 6)
    Assert(!m1.SameState(&m2))
}
