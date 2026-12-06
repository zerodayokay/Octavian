// Why: E-graph intake, rewriting, and extraction back into IR must preserve exact interpreter behavior across integer boundary inputs.
// What: One end-to-end outcome test (EgTestLoop, EgTestRunWords, EgTestRun, EgTestExtract) over a parsed IR loop.
// How: Runs an IR graph through intake, the four test rules, and a minimal-node extractor, then compares IR interpreter outcomes against the original graph on boundary Int32 inputs.

import helios_ir
import layout
import oct_heap.word

// acc = 0; for (i = 0; i < 3; i++) acc += 1 * (x + 0) - -(-y); return acc + (y - y). The pure nodes are detached
// (O2's form); a duplicate zero; both loop phis are leaves.
const EgTestLoop: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxInt32:I32 v0
      v3 = UnboxInt32:I32 v1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v8, v12
      v5 = Phi:I32 v19, v13
      v6 = Int32Lt:B v4, v20
      Branch v6 -> b2, b3
    b2 <- b1:
      Jump -> b1
    b3 <- b1:
      v7 = BoxInt32:T v18
      Return v7
    floating:
      v8 = ConstInt32:I32
      v9 = ConstInt32:I32 #0x1
      v10 = Int32Add:I32 v2, v8
      v11 = Int32Mul:I32 v9, v10
      v12 = Int32Add:I32 v4, v9
      v13 = Int32Add:I32 v5, v14
      v14 = Int32Sub:I32 v11, v15
      v15 = Int32Neg:I32 v16
      v16 = Int32Neg:I32 v3
      v17 = Int32Sub:I32 v3, v3
      v18 = Int32Add:I32 v5, v17
      v19 = ConstInt32:I32
      v20 = ConstInt32:I32 #0x3
    """

// Runs `g` on argument words `x` and `y` with a fresh model.
EgTestRunWords(a: &Arena, g: &helios_ir.Graph, x: u64, y: u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    ins: [6]u64 = [word.Undefined, word.Undefined, 2, word.Undefined, x, y]
    return try Run(a, g, ins[..], mut m)
}

// Runs `g` on int32 arguments `x` and `y` with a fresh model.
EgTestRun(a: &Arena, g: &helios_ir.Graph, x: i32, y: i32): layout.CompileError!Outcome from a {
    return try EgTestRunWords(a, g, word.BoxInt32(x), word.BoxInt32(y))
}

// The tests' extraction: per id, in id order, the id of its cheapest e-node or leaf (a node costs one plus its
// operands' costs, a leaf nothing, a union its cheaper half, ties to the lower id), then each chosen node built as a
// detached IR node, and every detached pure IR node forwarded to its class's build. Returns how many pure IR nodes
// now forward to something else.
EgTestExtract(a: &Arena, eg: &Egraph, g: mut helios_ir.Graph): layout.CompileError!int {
    n := eg.Count()
    var cost := a.Slice[int](n) else { fail EgLimit() }
    var built := a.Slice[helios_ir.NodeId](n) else { fail EgLimit() }
    for i in 0..n {
        id := Trunc[u32](i)
        if eg.IsLeaf(id) {
            built[i] = Trunc[u32](eg.Imm(id))
            continue
        }
        if eg.IsUnion(id) {
            l := int(eg.Arg(id, 0))
            r := int(eg.Arg(id, 1))
            pick := if cost[r] < cost[l] || (cost[r] == cost[l] && r < l) { r } else { l }
            cost[i] = cost[pick]
            built[i] = built[pick]
            continue
        }
        var ins: [3]helios_ir.NodeId = [helios_ir.NoNode; 3]
        var k := 0
        var c := 1
        for j in 0..3 {
            x := eg.Arg(id, j)
            if x != EgraphNone {
                ins[j] = built[int(x)]
                c += cost[int(x)]
                k = j + 1
            }
        }
        cost[i] = c
        built[i] = try g.AddImm(helios_ir.NoBlock, eg.Op(id), eg.Rep(id), eg.Imm(id), ins[0..k])
    }
    var moved := 0
    for i in 0..eg.classes.Len() {
        v := Trunc[u32](i)
        c := eg.ClassOf(v)
        if c == EgraphNone || eg.IsLeaf(c) || !g.IsFloating(v) || !helios_ir.IsLiveNode(&*g, v) {
            continue
        }
        try g.ReplaceUses(v, built[int(c)])
        moved += 1
    }
    return moved
}

test "L7-03 e-graph: intake, the test rules and a trivial extraction keep the interpreter's Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    orig := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var g := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var eg := try Egraph.New(&arena, &g, EgTestMatch)
    _ = try RunStepped(mut eg, mut g, 1 << 30)
    // The text's names are not ids: find v2, v4, v5, v8, v11, v18 and v19 by their places.
    ux := g.Next(g.Next(g.First(0)))
    phi_i := g.FirstPhi(1)
    phi_acc := g.Next(phi_i)
    v18 := g.Input(g.Input(g.Terminator(3), 0), 0)
    v11 := g.Input(g.Input(g.Input(phi_acc, 1), 1), 0)
    // The rules fired: acc + (y - y) is acc, 1 * (x + 0) is x, and the two zeros are one node.
    Assert(eg.Same(eg.ClassOf(v18), eg.ClassOf(phi_acc)) && eg.Same(eg.ClassOf(v11), eg.ClassOf(ux)))
    Assert(eg.ClassOf(g.Input(phi_i, 0)) == eg.ClassOf(g.Input(phi_acc, 0)))
    Assert(eg.IsLeaf(eg.ClassOf(phi_i)) && eg.IsLeaf(eg.ClassOf(phi_acc)))
    moved := try EgTestExtract(&arena, &eg, mut g)
    Assert(moved == 13)
    // The extraction chose the cheaper forms: what v18 stood for is now the phi itself.
    Assert(g.Resolve(v18) == phi_acc)
    bounds: [5]i32 = [0, -1, 1, 0x7FFF_FFFF, -0x7FFF_FFFF - 1]
    for x in bounds {
        for y in bounds {
            before := try EgTestRun(&arena, &orig, x, y)
            after := try EgTestRun(&arena, &g, x, y)
            Assert(before.kind == OutcomeKind.Returned && before.Same(&after))
        }
    }
}
