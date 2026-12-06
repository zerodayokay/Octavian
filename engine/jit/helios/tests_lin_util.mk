// Why: Linear and skeleton optimization tests need shared helpers to run passes stepped vs unstepped and validate IR interpreter equivalence on boundary values.
// What: `LinTPass`, `LinTCell`, `LinTNoCells`, `LinTRun`, `LinTParse`, `LinTApply`, `LinTBoundary`, `LinTModel`, `LinTSameFor`, `LinTSameOn`, `LinTCheck`, `LinTSameBuilt`, `LinTCount`, and `LinTFirst`.
// How: Wraps text-IR parsing, budget-1 vs unbounded stepping comparisons, and boundary-value interpreter checks against seeded `Model` heaps.

import helios_ir
import layout
import oct_heap.word

// A pass of the family.
enum LinTPass {
    Fold
    Branch
    Copy
    ElimBlock
    ElimExtended
}

// Runs pass `p` over `g` in steps of `budget`; returns what it changed.
LinTRun(a: &Arena, g: mut helios_ir.Graph, p: LinTPass, budget: int): layout.CompileError!int {
    return match p {
        .Fold {
            var s := try LinConstFold.New(a, &*g)
            _ = try RunStepped(mut s, g, budget)
            s.changed
        }
        .Branch {
            var s := LinBranchFold.New(a, &*g)
            _ = try RunStepped(mut s, g, budget)
            s.changed
        }
        .Copy {
            var s := try LinCopyProp.New(a, &*g)
            _ = try RunStepped(mut s, g, budget)
            s.changed
        }
        .ElimBlock {
            var s := try LinRedundancy.New(a, &*g, LinScope.Block)
            _ = try RunStepped(mut s, g, budget)
            s.removed
        }
        .ElimExtended {
            var s := try LinRedundancy.New(a, &*g, LinScope.Extended)
            _ = try RunStepped(mut s, g, budget)
            s.removed
        }
    }
}

// The graph of `text`, which must parse.
LinTParse(a: &Arena, text: str): helios_ir.Graph from a {
    return ParseGraph(a, text) else e {
        line: u32 = match e {
            TextError(line) { line }
            _ { 0 }
        }
        // INVARIANT LIN-TEST: a test helper's assertion; reached only from test blocks.
        Panic(a.Fmt("a test graph does not parse at line {line}", (line)) else { "a test graph does not parse" })
    }
}

// The graph of `text` after `passes`, run in steps of one unit; the same passes in one unbounded step each give the
// same printed graph (a pass's result does not depend on its step budget).
LinTApply(a: &Arena, text: str, passes: []LinTPass): layout.CompileError!helios_ir.Graph from a {
    var stepped := LinTParse(a, text)
    var whole := LinTParse(a, text)
    for p in passes {
        _ = try LinTRun(a, mut stepped, p, 1)
        _ = try LinTRun(a, mut whole, p, 1 << 30)
    }
    s := try PrintGraph(a, &stepped)
    w := try PrintGraph(a, &whole)
    // INVARIANT LIN-TEST: a test helper's assertion; reached only from test blocks.
    Assert(s == w)
    return stepped
}

// A model cell both runs preset: (class, a, b) holds `value`.
struct LinTCell {
    class: ModelClass
    a: u64
    b: u64
    value: u64
}

// No preset cells.
const LinTNoCells: []LinTCell = []

// Numeric boundary values as value words: int32 0, 1, -1, the int32 limits; -0, NaN, the infinities, 2^31,
// 2^32 - 1, 2^53 as doubles; and an object.
LinTBoundary(): [13]u64 {
    return [
        word.BoxInt32(0), word.BoxInt32(1), word.BoxInt32(-1), word.BoxInt32(2147483647), word.BoxInt32(-2147483648),
        word.Box(-0.0), word.CanonicalNaN, word.Box(1.0 / 0.0), word.Box(-1.0 / 0.0), word.Box(2147483648.0),
        word.Box(4294967295.0), word.Box(9007199254740992.0), HtObj(9),
    ]
}

// A model of seed 7 with `cells` preset.
LinTModel(a: &Arena, cells: []LinTCell): layout.CompileError!Model from a {
    var m := try Model.New(a, 7, 10000)
    for c in cells {
        try m.Write(c.class, c.a, c.b, helios_ir.LocSet.Empty(), c.value)
    }
    return m
}

// The Outcome of `g` on arguments `x` and `y` over a model with `cells` preset.
LinTRunWith(a: &Arena, g: &helios_ir.Graph, x: u64, y: u64, cells: []LinTCell): layout.CompileError!Outcome from a {
    var m := try LinTModel(a, cells)
    ins := HtInputs(x, y)
    return try Run(a, g, ins[..], mut m)
}

// True when `before` and `after` end alike, with alike heaps, on every pair of `vals` as the two arguments.
LinTSameFor(a: &Arena, before: &helios_ir.Graph, after: &helios_ir.Graph, vals: []u64, cells: []LinTCell): layout.CompileError!bool {
    for x in vals {
        for y in vals {
            ins := HtInputs(x, y)
            var m1 := try LinTModel(a, cells)
            var m2 := try LinTModel(a, cells)
            o1 := try Run(a, before, ins[..], mut m1)
            o2 := try Run(a, after, ins[..], mut m2)
            if !o1.Same(&o2) || !m1.SameState(&m2) {
                return false
            }
        }
    }
    return true
}

// `LinTSameFor` on the standard numeric boundary values.
LinTSameOn(a: &Arena, before: &helios_ir.Graph, after: &helios_ir.Graph, cells: []LinTCell): layout.CompileError!bool {
    vals := LinTBoundary()
    return try LinTSameFor(a, before, after, vals[..], cells)
}

// Applies `passes` to `text` and checks the result runs like the original; returns the result.
LinTCheck(a: &Arena, text: str, passes: []LinTPass, cells: []LinTCell): layout.CompileError!helios_ir.Graph from a {
    before := LinTParse(a, text)
    after := try LinTApply(a, text, passes)
    // INVARIANT LIN-TEST: a test helper's assertion; reached only from test blocks.
    Assert(try LinTSameOn(a, &before, &after, cells))
    return after
}

// True when `stepped` and `whole`, one built graph after the same passes in steps of one unit and in one unbounded
// step, print alike, and run like `before` on every pair of `vals`. For graphs a test builds with the
// builder, whose node order the text form would not keep (the parser makes phis last).
LinTSameBuilt(a: &Arena, before: &helios_ir.Graph, stepped: &helios_ir.Graph, whole: &helios_ir.Graph, vals: []u64): layout.CompileError!bool {
    s := try PrintGraph(a, stepped)
    w := try PrintGraph(a, whole)
    if s != w {
        return false
    }
    return try LinTSameFor(a, before, stepped, vals, LinTNoCells)
}

// The number of live nodes of op `op` in `g` (terminators included).
LinTCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var k := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !g.IsDead(n) && g.Op(n) == op && g.NodeAt(n).forward == helios_ir.NoNode {
            k += 1
        }
    }
    return k
}

// The first live node of op `op` in `g`, or `NoNode`.
LinTFirst(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !g.IsDead(n) && g.Op(n) == op && g.NodeAt(n).forward == helios_ir.NoNode {
            return n
        }
    }
    return helios_ir.NoNode
}
