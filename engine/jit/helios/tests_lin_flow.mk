// Why: Constant folding, branch folding, and copy propagation must simplify constant arithmetic, jumps, switches, trivial phis, and copies while preserving checked exits and reference constants.
// What: `LinTFoldGraph`, `LinTCheckedOps`, `LinTCheckedGraph`, `LinTLoopCopyGraph`, `LinTBranchGraph`, `LinTCopyGraph`, and 11 `test` blocks covering folding, failing checks, `const_refs`, copy chains, branch folding, and the combined O1 pass order.
// How: Parses text-IR fixtures, runs passes stepped vs unstepped via `LinTCheck`, and asserts expected node removals and interpreter outcome parity.

import helios_ir
import layout
import oct_heap.word

// Constants fold through a wrapping add, a checked multiply whose check holds, a NaN made by 0/0 and negated, a
// guard on a folded predicate, a box and a select; the folded NaN is stored, so the heaps compare it too.
const LinTFoldGraph: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x7fffffff
      v3 = ConstInt32:I32 #0x1
      v4 = Int32Add:I32 v2, v3
      v5 = Int32MulChecked:I32 v3, v4 !NoOverflow @fs0
      v6 = Int32Add:I32 v5, v1
      v7 = ConstFloat64:F64
      v8 = Float64Div:F64 v7, v7
      v9 = Float64Neg:F64 v8
      v10 = Float64IsNaN:B v9
      v11 = Guard:- v10 !Hoist @fs0
      v12 = BoxFloat64:T v9
      v13 = ConstBit:B #0x1
      v14 = Select:T v13, v12, v0
      v15 = UnboxIndex:X v0
      v16 = StoreField:- v15, v14 #0x10 {0x1}
      v17 = BoxInt32:T v6
      Return v17
    fs0 = 0 4 - - [v0, v0, v0, v0, v0]
    """

test "L5-10 constant folding: folded values, J6's canonical NaN, the guard gone, the same outcomes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // The NaN of 0/0, and its negation, fold to canonical FFF8_0000_0000_0000 (two unboxed constants and the boxed one).
    folded := try LinTCheck(a, LinTFoldGraph, [LinTPass.Fold][..], LinTNoCells)
    ftext := try PrintGraph(a, &folded)
    var nans := 0
    for i in 0..folded.NodeCount() {
        n := Trunc[u32](i)
        if !folded.IsDead(n) && folded.Op(n) == helios_ir.Op.ConstFloat64 && folded.NodeAt(n).imm != 0 {
            Assert(folded.NodeAt(n).imm == word.CanonicalNaN)
            nans += 1
        }
    }
    Assert(nans == 2 && ftext.Has("ConstTagged:T #0xfff8000000000000"))
    g := try LinTCheck(a, LinTFoldGraph, [LinTPass.Fold, LinTPass.Copy][..], LinTNoCells)
    text := try PrintGraph(a, &g)
    // 2^31 - 1 + 1 wraps to -2^31, and 1 * -2^31 fits, so the checked multiply is a constant with no exit.
    Assert(LinTCount(&g, helios_ir.Op.Int32MulChecked) == 0 && text.Has("ConstInt32:I32 #0x80000000"))
    // After dead-code removal only the stored, boxed NaN is left.
    Assert(!text.Has("ConstFloat64") && text.Has("ConstTagged:T #0xfff8000000000000"))
    // The guard on a folded 1 is gone; the select forwarded; the add of a parameter stays.
    Assert(LinTCount(&g, helios_ir.Op.Guard) == 0 && LinTCount(&g, helios_ir.Op.Select) == 0)
    Assert(LinTCount(&g, helios_ir.Op.Int32Add) == 1 && LinTCount(&g, helios_ir.Op.Float64Div) == 0)
}

test "L5-10 constant folding: a checked op whose check fails stays and exits" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x7fffffff
          v2 = ConstInt32:I32 #0x1
          v3 = Int32AddChecked:I32 v1, v2 !NoOverflow @fs0
          v4 = BoxInt32:T v3
          v5 = ConstInt32:I32 #0x5
          v6 = ConstInt32:I32 #0x5
          v7 = CheckBounds:- v5, v6 !Bounds @fs0
          Return v4
        fs0 = 0 4 - - [v0, v0, v0, v0, v0]
        """
    g := try LinTCheck(a, src, [LinTPass.Fold][..], LinTNoCells)
    // The overflowing add and the failing bounds check (5 < 5 is false) are kept: every run exits at the add.
    Assert(LinTCount(&g, helios_ir.Op.Int32AddChecked) == 1 && LinTCount(&g, helios_ir.Op.CheckBounds) == 1)
    o := try HtRunOn(a, &g, [HtW(1), HtW(2)][..])
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.NoOverflow)
}

test "L5-10 constant folding: a guard on 1 and an unsigned-passing bounds check go; a negative index and a guard on 0 stay" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Each check exits through its own frame state, so an exit wrongly removed changes the Outcome.
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = ConstInt32:I32 #0x4
          v3 = ConstInt32:I32 #0xffffffff
          v4 = ConstUint32:U32 #0x5
          v5 = ConstBit:B #0x1
          v6 = ConstBit:B
          v7 = CheckBounds:- v2, v4 !Bounds @fs0
          v8 = Guard:- v5 !Hoist @fs1
          v9 = TagTest:B v1 #0x0
          Branch v9 -> b1, b2
        b1 <- b0:
          v10 = CheckBounds:- v3, v4 !Bounds @fs2
          Return v0
        b2 <- b0:
          v11 = Guard:- v6 !Hoist @fs3
          Return v1
        fs0 = 0 4 - - [v0, v0, v0, v0, v1]
        fs1 = 0 5 - - [v0, v0, v0, v0, v1]
        fs2 = 0 6 - - [v0, v0, v0, v0, v1]
        fs3 = 0 7 - - [v0, v0, v0, v0, v1]
        """
    g := try LinTCheck(a, src, [LinTPass.Fold][..], LinTNoCells)
    // 4 < 5 and the guard on 1 go; -1 is 0xFFFF_FFFF unsigned, not below 5, and a guard on 0 always exits.
    Assert(LinTCount(&g, helios_ir.Op.CheckBounds) == 1 && LinTCount(&g, helios_ir.Op.Guard) == 1)
    o1 := try HtRunOn(a, &g, [HtW(1), HtW(2)][..])
    Assert(o1.kind == OutcomeKind.Exited && o1.check == helios_ir.CheckKind.Bounds)
    o2 := try HtRunOn(a, &g, [HtW(1), word.Undefined][..])
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.Hoist)
}

// The overflow-checked int32 ops (`NoOverflow`).
const LinTCheckedOps: [6]helios_ir.Op = [
    helios_ir.Op.Int32AddChecked, helios_ir.Op.Int32SubChecked, helios_ir.Op.Int32MulChecked,
    helios_ir.Op.Int32NegChecked, helios_ir.Op.Int32DivChecked, helios_ir.Op.Int32ModChecked,
]

// A graph that returns checked op `op` of the int32 constants `x` and `y` (`x` alone for a negation), boxed.
LinTCheckedGraph(a: &Arena, op: helios_ir.Op, x: u32, y: u32): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try HtArg(mut g, b, 0)
    fs := try HtState(mut g, 7, p0)
    cx := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(x), helios_ir.NoInputs)
    cy := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(y), helios_ir.NoInputs)
    pair := [cx, cy]
    ins := if op == helios_ir.Op.Int32NegChecked { pair[0..1] } else { pair[..] }
    n := try g.Add(b, op, helios_ir.Rep.Int32, ins)
    try g.SetCheckKind(n, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(n, fs)
    boxed := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [n][..])
    _ = try g.SetReturn(b, boxed)
    return g
}

test "L5-10 constant folding: a checked op loses its exit exactly when its check holds, on 17 6.4's boundaries" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // The int32 limits, 0, 1, -1, -2, 2^16 (whose square overflows), and 2 and 7 (an inexact quotient).
    vals: [9]u32 = [0, 1, 2, 7, 0xFFFF_FFFF, 0xFFFF_FFFE, 0x7FFF_FFFF, 0x8000_0000, 0x0001_0000]
    for op in LinTCheckedOps {
        for x in vals {
            for y in vals {
                before := try LinTCheckedGraph(a, op, x, y)
                var stepped := try LinTCheckedGraph(a, op, x, y)
                var whole := try LinTCheckedGraph(a, op, x, y)
                _ = try LinTRun(a, mut stepped, LinTPass.Fold, 1)
                _ = try LinTRun(a, mut whole, LinTPass.Fold, 1 << 30)
                Assert(try LinTSameBuilt(a, &before, &stepped, &whole, [HtW(0)][..]))
                // The op is gone exactly when the original returns, that is, when its check holds.
                o := try HtRunOn(a, &before, [HtW(0), HtW(0)][..])
                Assert((LinTCount(&stepped, op) == 0) == (o.kind == OutcomeKind.Returned))
            }
        }
    }
}

test "L5-10 constant folding: a reference constant is never folded into a raw word (J5's const_refs)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstIndex32:X #0x9
          v2 = Index32ToWord64:W v1
          v3 = UnboxIndex:X v0
          v4 = StoreField:- v3, v2 #0x10 {0x1}
          Return v0
        """
    g := try LinTCheck(a, src, [LinTPass.Fold, LinTPass.Copy][..], LinTNoCells)
    // The cage index stays a `ConstIndex32`, which the lowering lists in `const_refs`; no `ConstWord64` holds it.
    Assert(LinTCount(&g, helios_ir.Op.Index32ToWord64) == 1 && LinTCount(&g, helios_ir.Op.ConstIndex32) == 1)
    Assert(LinTCount(&g, helios_ir.Op.ConstWord64) == 0)
}

test "L5-10 constant folding: a select on a constant goes at once, and a second run changes nothing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = ConstBit:B
          v3 = Select:T v2, v0, v1
          Return v3
        """
    var g := try LinTCheck(a, src, [LinTPass.Fold][..], LinTNoCells)
    // A 0 picks the second operand; the select is removed, not left forwarded for dead-node removal.
    sel := Trunc[u32](3)
    Assert(g.Op(sel) == helios_ir.Op.Select && g.IsDead(sel))
    Assert(g.Op(g.Input(g.Terminator(0), 0)) == helios_ir.Op.Param && g.NodeAt(g.Input(g.Terminator(0), 0)).imm == 5)
    var again := try LinConstFold.New(a, &g)
    _ = try RunStepped(mut again, mut g, 1)
    Assert(again.changed == 0)
}

// A loop whose header phi takes its entry value and, on the back-edge, a copy of that value made in the body: built
// with the builder, so the phi's id is below the copy's, as graph building makes them (the text form makes phis last).
LinTLoopCopyGraph(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p0 := try HtArg(mut g, b0, 0)
    _ = try g.SetJump(b0, b1)
    phi := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    undef := try g.AddImm(b1, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Undefined)), [phi][..])
    _ = try g.SetBranch(b1, undef, b2, b3)
    cp := try g.Add(b2, helios_ir.Op.Copy, helios_ir.Rep.Tagged, [p0][..])
    _ = try g.SetJump(b2, b1)
    try g.SetInput(phi, 0, p0)
    try g.SetInput(phi, 1, cp)
    _ = try g.SetReturn(b3, phi)
    return g
}

test "L5-10 copy propagation: a phi seen before the copy it names forwards once the copy does" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := try LinTLoopCopyGraph(a)
    var stepped := try LinTLoopCopyGraph(a)
    var whole := try LinTLoopCopyGraph(a)
    _ = try LinTRun(a, mut stepped, LinTPass.Copy, 1)
    _ = try LinTRun(a, mut whole, LinTPass.Copy, 1 << 30)
    vals := LinTBoundary()
    Assert(try LinTSameBuilt(a, &before, &stepped, &whole, vals[..]))
    // The phi is Phi(p0, Copy(p0)): trivial once the copy forwards, though the forward walk met the phi first.
    Assert(LinTCount(&stepped, helios_ir.Op.Phi) == 0 && LinTCount(&stepped, helios_ir.Op.Copy) == 0)
}

// A branch on a folded compare, a switch on a constant key, and an arm that becomes unreachable with a loop of its
// own; the merge's phis lose the dead edges and become trivial.
const LinTBranchGraph: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x3
      v2 = ConstInt32:I32 #0x5
      v3 = Int32Lt:B v1, v2
      Branch v3 -> b1, b2
    b1 <- b0:
      v4 = BoxInt32:T v1
      v5 = ConstInt32:I32 #0x6
      Switch v5 -> b3, b4, b4 [5, 6]
    b2 <- b0, b2:
      v6 = BoxInt32:T v2
      v7 = TagTest:B v0 #0x0
      Branch v7 -> b2, b5
    b3 <- b1:
      Jump -> b5
    b4 <- b1, b1:
      Jump -> b5
    b5 <- b2, b3, b4:
      v8 = Phi:T v6, v0, v4
      Return v8
    """

test "L5-10 branch folding: constant branches and switches jump, dead blocks go, trivial phis forward" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g := try LinTCheck(a, LinTBranchGraph, [LinTPass.Fold, LinTPass.Branch, LinTPass.Copy][..], LinTNoCells)
    Assert(LinTCount(&g, helios_ir.Op.Branch) == 0 && LinTCount(&g, helios_ir.Op.Switch) == 0)
    // b2 (and its self-loop) and b3 are unreachable and removed; the phi of b5 has one operand left and forwards.
    var dead := 0
    for b in 0..g.BlockCount() {
        if g.BlockAt(Trunc[u32](b)).dead {
            dead += 1
        }
    }
    Assert(dead == 2 && LinTCount(&g, helios_ir.Op.Phi) == 0)
    // 3 < 5 takes b1, key 6 takes b4: the function returns 3.
    o := try HtRunOn(a, &g, [HtW(9), HtW(0)][..])
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(3))
}

test "L5-10 branch folding: both edges to one block keep the taken edge's phi operand" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = ConstBit:B
          Branch v2 -> b1, b1
        b1 <- b0, b0:
          v3 = Phi:T v0, v1
          Return v3
        """
    g := try LinTCheck(a, src, [LinTPass.Branch][..], LinTNoCells)
    // A 0 takes successor 1, whose operand is the second parameter.
    Assert(g.Preds(1).Len() == 1)
    o := try HtRunOn(a, &g, [HtW(1), HtW(2)][..])
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(2))
}

// Copies, and a loop header's phi that is trivial (its back-edge operand is itself), whose phi user in the exit
// becomes trivial once it forwards.
const LinTCopyGraph: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Copy:T v0
      v2 = Copy:T v1
      Jump -> b1
    b1 <- b0, b2:
      v3 = Phi:T v2, v3
      v4 = TagTest:B v0 #0x7
      Branch v4 -> b2, b3
    b2 <- b1:
      Jump -> b1
    b3 <- b1:
      v5 = Phi:T v3
      v6 = UnboxIndex:X v0
      v7 = StoreField:- v6, v5 #0x8 {0x2}
      Return v5
    """

test "L5-10 copy propagation: copies and trivial phis forward, and dead nodes go" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := try LinTCheck(a, LinTCopyGraph, [LinTPass.Copy][..], LinTNoCells)
    Assert(LinTCount(&g, helios_ir.Op.Copy) == 0 && LinTCount(&g, helios_ir.Op.Phi) == 0)
    // The store and the return now name the parameter.
    st := LinTFirst(&g, helios_ir.Op.StoreField)
    Assert(g.Op(g.Input(st, 1)) == helios_ir.Op.Param)
    // A second run changes nothing.
    var again := try LinCopyProp.New(a, &g)
    _ = try RunStepped(mut again, mut g, 7)
    Assert(again.changed == 0)
}

test "L5-10 the O1 family in order: fold, branch, copy, eliminate, on one graph" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    all := [LinTPass.Fold, LinTPass.Branch, LinTPass.Copy, LinTPass.ElimBlock, LinTPass.Fold, LinTPass.Copy]
    g := try LinTCheck(a, LinTBranchGraph, all[..], LinTNoCells)
    Assert(LinTCount(&g, helios_ir.Op.Branch) == 0)
    o := try HtRunOn(a, &g, [word.Undefined, HtW(0)][..])
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(3))
}
