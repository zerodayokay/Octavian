// Why: E-graph intake must handle deeply nested chains iteratively, honor step budgets, reject non-pure effect payloads, and fail closed on rewrite/node limits.
// What: Five unit tests (EgTestDeepLen, EgTestChain, EgTestPayload, EgTestRefuses, EgTestFloodXor, EgTestRandomIr) for intake resilience.
// How: Constructs a 100,000-deep operand chain, inspects budget=1 steps, feeds invalid pure nodes with frame states/effects/flags, and drives unbounded rewrite rules to limit exhaustion.

import helios_ir
import layout

// The chain's length: deep enough that entering it by native recursion would overflow a task's stack.
const EgTestDeepLen: int = 100000

// The nodes of the chain graph the assertions name.
struct EgTestChain {
    x: helios_ir.NodeId
    first: helios_ir.NodeId
    links: int
}

// b0: x = UnboxInt32(arg0), returning BoxInt32(u_0); floating u_0 .. u_{n-1} with u_i = op(u_{i+1}) and u_{n-1} =
// op(x), for a unary int32 `op`, where each u_i's operand was a placeholder made before it and forwarded
// (`ReplaceUses`) to u_{i+1}, made after it.
EgTestBuildChain(g: mut helios_ir.Graph, op: helios_ir.Op, n: int): layout.CompileError!EgTestChain {
    ri := helios_ir.Rep.Int32
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, ri, [p][..])
    holes := Trunc[u32](g.NodeCount())
    for _ in 0..(n - 1) {
        _ = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, ri, 0, helios_ir.NoInputs)
    }
    first := Trunc[u32](g.NodeCount())
    for i in 0..(n - 1) {
        _ = try g.Add(helios_ir.NoBlock, op, ri, [holes + Trunc[u32](i)][..])
    }
    _ = try g.Add(helios_ir.NoBlock, op, ri, [x][..])
    for i in 0..(n - 1) {
        try g.ReplaceUses(holes + Trunc[u32](i), first + Trunc[u32](i + 1))
    }
    r := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [first][..])
    _ = try g.SetReturn(b0, r)
    return EgTestChain(x: x, first: first, links: n)
}

test "L7-03 e-graph intake: a 100,000-deep chain of late operands enters through the explicit stack (CT1.8)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // `Int32Not`: no test rule fires on it, so every link stays its own node and the test can check each one (a
    // double-negation chain folds into a handful of ids by value numbering, which hides the links).
    ch := try EgTestBuildChain(mut g, helios_ir.Op.Int32Not, EgTestDeepLen)
    var eg := try Egraph.New(&arena, &g, EgTestMatch)
    _ = try RunStepped(mut eg, mut g, DefaultStepBudget)
    // Every link entered after its operand: u_i's operand is u_{i+1}'s id, and the last link's is x's.
    for i in 0..(ch.links - 1) {
        u := eg.ClassOf(ch.first + Trunc[u32](i))
        Assert(eg.IsNode(u) && eg.Arg(u, 0) == eg.ClassOf(ch.first + Trunc[u32](i + 1)))
    }
    Assert(eg.Arg(eg.ClassOf(ch.first + Trunc[u32](ch.links - 1)), 0) == eg.ClassOf(ch.x))
    for i in 0..eg.Count() {
        n := Trunc[u32](i)
        for k in 0..3 {
            Assert(eg.Arg(n, k) == EgraphNone || eg.Arg(n, k) < n)
        }
    }
    Assert(eg.stack.Len() == 0 && eg.depth == 0)
}

test "L7-03 e-graph intake: a step of budget 1 pushes at most one operand (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ch := try EgTestBuildChain(mut g, helios_ir.Op.Int32Neg, 50)
    var eg := try Egraph.New(&arena, &g, EgTestMatch)
    var steps := 0
    for {
        before := eg.stack.Len()
        steps += 1
        r := try eg.Step(mut g, 1)
        Assert(eg.stack.Len() <= before + 1)
        if r == StepResult.Done {
            break
        }
    }
    // One unit per node walked past, per operand pushed and per node entered: at least the 49 pushes and 50 entries.
    Assert(steps >= g.NodeCount() + 2 * (ch.links - 1) && eg.ClassOf(ch.first) != EgraphNone)
}

// The kinds of effect payload `EgTestRefuses` gives the pure node.
enum EgTestPayload {
    FrameState
    Effect
    Flags
}

// True when intake refuses a graph whose pure node `x + x` carries `payload`, with the verifier's kind.
EgTestRefuses(a: &Arena, payload: EgTestPayload): layout.CompileError!bool {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    s := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, x][..])
    r := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..])
    _ = try g.SetReturn(b0, r)
    match payload {
        .FrameState {
            // What `SetOp` leaves on a checked add whose check was removed, if its pass forgets the state.
            fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
            try g.SetFrameState(s, fs)
        }
        .Effect {
            try g.SetEffect(s, helios_ir.Effect.Read)
        }
        .Flags {
            try g.SetFlags(s, 1)
        }
    }
    var eg := try Egraph.New(a, &g, EgTestMatch)
    _ = RunStepped(mut eg, mut g, DefaultStepBudget) else e {
        return e.kind == layout.CompileErrorKind.Verify && eg.ClassOf(s) == EgraphNone
    }
    return false
}

test "L7-03 e-graph intake: a pure-op node with a frame state, an effect or flags never enters (J30)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(try EgTestRefuses(&arena, EgTestPayload.FrameState))
    Assert(try EgTestRefuses(&arena, EgTestPayload.Effect))
    Assert(try EgTestRefuses(&arena, EgTestPayload.Flags))
}

// Rewrites `Int32Xor` to `(n ^ k) ^ k` for fresh constants `k`, eight times, each right side matched again: sound,
// and bounded only by the per-compile limit.
EgTestFloodXor(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Xor {
        return
    }
    ri := helios_ir.Rep.Int32
    for _ in 0..EgraphMaxRewrites {
        k := try eg.Make(helios_ir.Op.ConstInt32, ri, u64(Cast[u32](eg.Count())), EgraphNoArgs)
        inner := try eg.Make(helios_ir.Op.Int32Xor, ri, 0, [n, k][..])
        outer := try eg.Make(helios_ir.Op.Int32Xor, ri, 0, [inner, k][..])
        if !try eg.Rewrite(n, outer) {
            return
        }
    }
}

test "L7-03 e-graph intake: a limit failure leaves an e-graph that refuses every later step" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    r := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [x][..])
    _ = try g.SetReturn(b0, r)
    // The last pure node in id order: once its matcher fails, entering it again would be a hash-cons hit, so a later
    // step would finish over the partial e-graph if nothing refused it.
    _ = try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, [x, x][..])
    var eg := try Egraph.New(&arena, &g, EgTestFloodXor)
    _ = RunStepped(mut eg, mut g, DefaultStepBudget) else {
        Assert(eg.Count() == eg.Limit())
        _ = eg.Step(mut g, DefaultStepBudget) else { return }
        Assert(false)
        return
    }
    Assert(false)
}

// A random int32 graph: four unboxed params in b0, `n` detached ops over earlier int32 values, b0 returning the last.
EgTestRandomIr(a: &Arena, g: mut helios_ir.Graph, rng: mut EgTestRng, n: int): layout.CompileError!void {
    ri := helios_ir.Rep.Int32
    b0 := try g.AddBlock()
    var vals := List[helios_ir.NodeId].New(a)
    for i in 0..4 {
        p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + u64(Cast[u32](i)), helios_ir.NoInputs)
        vals.Push(try g.Add(b0, helios_ir.Op.UnboxInt32, ri, [p][..])) else { fail EgLimit() }
    }
    for _ in 0..n {
        op := EgTestOps[rng.Below(EgTestOps.Len())]
        x := vals[rng.Below(vals.Len())]
        y := vals[rng.Below(vals.Len())]
        v := if helios_ir.Info(op).fixed == 1 {
            try g.Add(helios_ir.NoBlock, op, ri, [x][..])
        } else {
            try g.Add(helios_ir.NoBlock, op, ri, [x, y][..])
        }
        vals.Push(v) else { fail EgLimit() }
    }
    r := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [vals[vals.Len() - 1]][..])
    _ = try g.SetReturn(b0, r)
}

test "L7-03 e-graph intake: random graphs under rules that grow without bound fail closed at the limit" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var rng := EgTestRng(s: 0xD1B5_4A32_D192_ED03)
    budgets: [3]int = [1, 7, DefaultStepBudget]
    for round in 0..9 {
        var g := helios_ir.Graph.New(&arena)
        try EgTestRandomIr(&arena, mut g, mut rng, 20 + 10 * round)
        var eg := try Egraph.New(&arena, &g, EgTestGrowUnbounded)
        _ = RunStepped(mut eg, mut g, budgets[round % 3]) else e {
            Assert(e.kind == layout.CompileErrorKind.Limit && eg.Count() == eg.Limit())
            _ = eg.Step(mut g, 1) else { continue }
            Assert(false)
            continue
        }
        Assert(false)
    }
}
