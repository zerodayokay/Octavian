// Why: Partial escape analysis must merge virtual states cleanly at phis and loop headers, materialize once per escaping predecessor or loop preheader, enforce loop-iteration caps, and match when stepped.
// What: Flow fixture constants (`PeaTPhiEscape`, `PeaTMergeVirtual`, `PeaTMergeEscape`, `PeaTLoopVirtual`, `PeaTLoopEscape`, `PeaTAfterMerge`) and 8 `test` blocks.
// How: Verifies field-phi insertion, single-materialization on escaping merge paths, loop preheader hoisting, cap fallback, budget-1 stepping, and post-merge escapes.

import helios_ir

// A phi of a virtual object and an argument: the object escapes on its edge, materialized at the end of b1.
const PeaTPhiEscape: str = """
    b0:
      v0 = Param:T #0x4
      Branch v1 -> b1, b2
    b1 <- b0:
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v4 = Phi:T v5, v0
      Return v4
    floating:
      v1 = TagTest:B v0
      v5 = BoxIndex:T v2 #0x6
    """

test "L7-07 escape analysis: a phi with a non-virtual value materializes the object on its edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTPhiEscape)
    g2 := try PeaTPass(a, PeaTPhiEscape, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1 && PeaTCount(&g2, helios_ir.Op.StoreField) == 1)
    // The materialization is in b1, before its jump.
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            Assert(g2.NodeAt(n).block == 1)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A merge where the object is virtual in both predecessors with one shape: one phi for the field stored
// differently, none for the field stored once, and nothing allocated.
const PeaTMergeVirtual: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v0 #0x18 %0x2 {0x1}
      Branch v5 -> b1, b2
    b1 <- b0:
      v6 = StoreField:- v2, v1 #0x10 {0x1}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v7 = LoadField:T v2 #0x10 {0x1}
      v8 = LoadField:T v2 #0x18 {0x1}
      Branch v9 -> b4, b5
    b4 <- b3:
      Return v7
    b5 <- b3:
      Return v8
    floating:
      v5 = TagTest:B v0
      v9 = TagTest:B v1
    """

test "L7-07 escape analysis: at a merge, an object virtual on every edge with one shape gets one phi per differing field" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTMergeVirtual)
    g2 := try PeaTPass(a, PeaTMergeVirtual, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.Phi) == 1)
    phi := g2.FirstPhi(3)
    Assert(g2.Op(g2.Input(phi, 0)) == helios_ir.Op.Param && g2.NodeAt(g2.Input(phi, 0)).imm == 5)
    Assert(g2.NodeAt(g2.Input(phi, 1)).imm == 4)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A merge where the object escapes in one predecessor: it is materialized in the other too (at its end), and the
// merge's uses read a phi of the two materializations: one materialization on each path.
const PeaTMergeEscape: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      Branch v3 -> b1, b2
    b1 <- b0:
      v4 = CallRuntime:T v5 #0x3 %0x1 {0x2}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      Return v5
    floating:
      v3 = TagTest:B v0
      v5 = BoxIndex:T v1 #0x6
    """

test "L7-07 escape analysis: an object escaped in one predecessor is materialized in the others, once per path" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTMergeEscape)
    var g2 := try PeaTParse(a, PeaTMergeEscape)
    fake := PeaTFake(unused: 0)
    pass := try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 2)
    var blocks: u64 = 0
    virt := pass.Virtuals()
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            blocks |= u64(1) << g2.NodeAt(n).block
            Assert(virt[i] == 0)
        }
    }
    Assert(blocks == 6)
    // b3 returns the phi of the two materializations, boxed.
    phi := g2.FirstPhi(3)
    Assert(phi != helios_ir.NoNode && g2.RepOf(phi) == helios_ir.Rep.Index32)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A loop that updates a field of an object made before it: the object stays virtual through the loop (the header
// gets a phi for the field), and nothing is allocated.
const PeaTLoopVirtual: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v1 #0x10 %0x2 {0x1}
      v4 = UnboxInt32:I32 v0
      Jump -> b1
    b1 <- b0, b2:
      v5 = LoadField:I32 v2 #0x10 {0x1}
      v6 = Int32Lt:B v5, v4
      Branch v6 -> b2, b3
    b2 <- b1:
      v7 = ConstInt32:I32 #0x1
      v8 = Int32Add:I32 v5, v7
      v9 = StoreField:- v2, v8 #0x10 {0x1}
      Jump -> b1
    b3 <- b1:
      v10 = BoxInt32:T v5
      Return v10
    """

test "L7-07 escape analysis: an object updated in a loop stays virtual; the header's state settles with a field phi" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTLoopVirtual)
    g2 := try PeaTPass(a, PeaTLoopVirtual, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0 && PeaTCount(&g2, helios_ir.Op.Phi) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A loop whose body lets the object escape: it is materialized once, in the preheader, not in the body.
const PeaTLoopEscape: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = ConstInt32:I32 #0x3
      Jump -> b1
    b1 <- b0, b2:
      v5 = Phi:I32 v1, v8
      v6 = Int32Lt:B v5, v4
      Branch v6 -> b2, b3
    b2 <- b1:
      v7 = ConstInt32:I32 #0x1
      v8 = Int32Add:I32 v5, v7
      v9 = CallRuntime:T v10 #0x3 %0x1 {0x2}
      Jump -> b1
    b3 <- b1:
      v11 = LoadField:T v2 #0x10 {0x1}
      Return v11
    floating:
      v10 = BoxIndex:T v2 #0x6
    """

test "L7-07 escape analysis: an object that escapes in a loop body is materialized once, in the preheader" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTLoopEscape)
    g2 := try PeaTPass(a, PeaTLoopEscape, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            Assert(g2.NodeAt(n).block == 0)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

test "L7-07 escape analysis: past the loop cap every header is forced, so a loop's virtual objects are materialized in the preheader" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTLoopVirtual)
    // With the default cap the object stays virtual (the test above); a cap of one round forces the header.
    var g2 := try PeaTParse(a, PeaTLoopVirtual)
    fake := PeaTFake(unused: 0)
    var pass := try PeaStart(a, &g2, &fake)
    pass.loop_rounds = 1
    _ = try RunStepped(mut pass, mut g2, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            Assert(g2.NodeAt(n).block == 0)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

test "L7-07 escape analysis: stepped with budget 1 gives the unstepped result" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for text in [PeaTMergeEscape, PeaTLoopEscape, PeaTLoopVirtual, PeaTMergeVirtual] {
        one := try PeaTPass(a, text, 1)
        whole := try PeaTPass(a, text, 1 << 30)
        Assert(try PrintGraph(a, &one) == try PrintGraph(a, &whole))
    }
}

// After a merge that leaves the object virtual with a field that differs (a phi), the object escapes: returned, or
// named by an exit's frame state (the recipe's operand is the phi), or, after a loop that updates the field, returned
// after the loop. The dry rounds see the slot as a merge marker; the apply round as the phi.
const PeaTAfterMerge: [3]str = [
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = StoreField:- v2, v1 #0x10 {0x1}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      Return v6
    floating:
      v4 = TagTest:B v0
      v6 = BoxIndex:T v2 #0x6
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = StoreField:- v2, v1 #0x10 {0x1}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v7 = TagTest:B v1
      v8 = Guard:- v7 !Int32 @fs0
      v9 = LoadField:T v2 #0x10 {0x1}
      Return v9
    floating:
      v4 = TagTest:B v0
      v6 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v6]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v1 #0x10 %0x2 {0x1}
      v4 = UnboxInt32:I32 v0
      Jump -> b1
    b1 <- b0, b2:
      v5 = LoadField:I32 v2 #0x10 {0x1}
      v6 = Int32Lt:B v5, v4
      Branch v6 -> b2, b3
    b2 <- b1:
      v7 = ConstInt32:I32 #0x1
      v8 = Int32Add:I32 v5, v7
      v9 = StoreField:- v2, v8 #0x10 {0x1}
      Jump -> b1
    b3 <- b1:
      Return v10
    floating:
      v10 = BoxIndex:T v2 #0x6
    """,
]

test "L7-07 escape analysis: an object left virtual by a merge or a loop with a field phi escapes after it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for i, text in PeaTAfterMerge {
        g1 := try PeaTParse(a, text)
        g2 := try PeaTPass(a, text, 1000)
        // One materialization (after the merge or the loop) or none (a recipe), and one phi for the field.
        Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == (if i == 1 { 0 } else { 1 }))
        Assert(PeaTCount(&g2, helios_ir.Op.RematObject) == (if i == 1 { 1 } else { 0 }))
        Assert(try PeaTAgree(a, &g1, &g2))
        one := try PeaTPass(a, text, 1)
        Assert(try PrintGraph(a, &one) == try PrintGraph(a, &g2))
    }
}
