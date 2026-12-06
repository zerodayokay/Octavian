// Why: Int32 rewrite rules in the e-graph must never fire on Float64 or Word64 nodes, where -0, NaN, and infinity break integer identities.
// What: Two unit tests (EgTestFloatShapes, EgTestWordShapes, EgTestWrongFloat) verifying Float64/Word64 preservation and wrong-rule detection.
// How: Runs Float64 and Word64 expressions through intake, the integer test rules, and extraction, verifying interpreter equivalence on float boundary values while confirming an unsound float rule fails.

import helios_ir
import layout
import oct_heap.word

// Float64 shapes: each result is a value of the exit's frame state, so every one is compared bit for bit.
const EgTestFloatShapes: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxFloat64:F64 v0
      Exit !Unreached @fs0
    floating:
      v2 = ConstFloat64:F64
      v3 = ConstFloat64:F64 #0x3FF0000000000000
      v4 = Float64Add:F64 v1, v2
      v5 = Float64Mul:F64 v3, v1
      v6 = Float64Sub:F64 v1, v1
      v7 = Float64Neg:F64 v1
      v8 = Float64Neg:F64 v7
    fs0 = 0 4 - - [v0, v0, v0, v0, v4, v5, v6, v8]
    """

// Word64 shapes over a widened int32 (Word64 has no negation op).
const EgTestWordShapes: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      Exit !Unreached @fs0
    floating:
      v2 = Int32ToWord64:W v1
      v3 = ConstWord64:W
      v4 = ConstWord64:W #0x1
      v5 = Word64Add:W v2, v3
      v6 = Word64Mul:W v4, v2
      v7 = Word64Sub:W v2, v2
    fs0 = 0 4 - - [v0, v0, v0, v0, v5, v6, v7]
    """

// The doubles at the edges: +0, -0, a NaN, the infinities, +-1, the largest double and the least subnormal. One NaN
// only: a payload can differ between two correct graphs (operand order of a commutative op), and V1 boxes every NaN
// to one word anyway.
const EgTestFloatEdges: [9]u64 = [
    0,
    0x8000_0000_0000_0000,
    0x7FF8_0000_0000_0000,
    0x7FF0_0000_0000_0000,
    0xFFF0_0000_0000_0000,
    0x3FF0_0000_0000_0000,
    0xBFF0_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF,
    1,
]

// Boundary Int32 values.
const EgTestInt32Edges: [5]i32 = [0, -1, 1, 0x7FFF_FFFF, -0x7FFF_FFFF - 1]

// Wrong on purpose: (Float64Add x (ConstFloat64 +0)) -> x and (Float64Sub x x) -> (ConstFloat64 +0), the two
// unsound float rules the proof self-test must refuse.
EgTestWrongFloat(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    match eg.Op(n) {
        .Float64Add {
            x := EgTestOtherThanConst(&*eg, n, helios_ir.Op.ConstFloat64, 0)
            if x != EgraphNone {
                _ = try eg.Rewrite(n, x)
            }
        }
        .Float64Sub {
            if eg.Same(eg.Arg(n, 0), eg.Arg(n, 1)) {
                zero := try eg.Make(helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0, EgraphNoArgs)
                _ = try eg.Rewrite(n, zero)
            }
        }
        _ {}
    }
}

// The four test rules and the wrong float ones.
EgTestRulesAndWrongFloat(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try EgTestMatch(eg, n)
    try EgTestWrongFloat(eg, n)
}

// `text` taken through intake under `matcher` and the tests' extraction.
EgTestRewritten(a: &Arena, text: str, matcher: EgraphMatcher): layout.CompileError!helios_ir.Graph from a {
    var g := ParseGraph(a, text) else { fail layout.CompileError.Verify() }
    var eg := try Egraph.New(a, &g, matcher)
    _ = try RunStepped(mut eg, mut g, DefaultStepBudget)
    _ = try EgTestExtract(a, &eg, mut g)
    return g
}

// Which argument words of `args` give `text` and its rewrite under `matcher` different Outcomes: bit i is argument i.
// Every original run must exit (the shapes end in `Exit`).
EgTestDiffering(a: &Arena, text: str, matcher: EgraphMatcher, args: []u64): layout.CompileError!u32 {
    orig := ParseGraph(a, text) else { fail layout.CompileError.Verify() }
    after := try EgTestRewritten(a, text, matcher)
    var differ: u32 = 0
    for i, w in args {
        o := try EgTestRunWords(a, &orig, w, word.Undefined)
        r := try EgTestRunWords(a, &after, w, word.Undefined)
        if o.kind != OutcomeKind.Exited {
            fail layout.CompileError.Verify()
        }
        if !o.Same(&r) {
            differ |= 1 << Trunc[u32](i)
        }
    }
    return differ
}

test "L7-03 e-graph: the test rules keep the Outcome of their Float64 and Word64 shapes on boundary inputs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var floats: [9]u64 = [0; 9]
    for i, b in EgTestFloatEdges {
        floats[i] = word.Box(f64.FromBits(b))
    }
    Assert(try EgTestDiffering(&arena, EgTestFloatShapes, EgTestMatch, floats[..]) == 0)
    var ints: [5]u64 = [0; 5]
    for i, x in EgTestInt32Edges {
        ints[i] = word.BoxInt32(x)
    }
    Assert(try EgTestDiffering(&arena, EgTestWordShapes, EgTestMatch, ints[..]) == 0)
}

test "L7-03 e-graph: a wrong float rule changes the Outcome at -0 and NaN, so the Outcome tests can see one" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var floats: [9]u64 = [0; 9]
    for i, b in EgTestFloatEdges {
        floats[i] = word.Box(f64.FromBits(b))
    }
    differ := try EgTestDiffering(&arena, EgTestFloatShapes, EgTestRulesAndWrongFloat, floats[..])
    // -0 (x + 0 is +0), the NaN and both infinities (x - x is NaN) differ; +0, +-1 and the finite edges agree.
    Assert(differ == 0b0001_1110)
}
