// Why: escape analysis and its verifier rows must stay sound on complex CFGs, calls, and representation merges.
//
// What: 12 regression tests covering materializations before StoreInit, mixed-rep loads/merges, unreachable
// phi predecessors, recipe DAG walks, element-store object tracing, and nested-loop escapes.
//
// How: parses IR edge cases, runs escape analysis and PeaVerify/VerifySsa, and seeds DAG/element violations.

import helios
import helios_ir
import layout

// A non-collecting call takes `w` (virtual) between `v`'s allocation (no candidate: shape 200) and `v`'s
// initializing store; the materialization of `w` before the call is an allocation, a safepoint.
const PeaVInitAcross: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v3 = AllocObject:X #0xc8
      v4 = CallRuntime:T v5 #0x3 %0x0 {0x2}
      v6 = StoreField:- v3, v0 #0x10 %0x2 {0x1}
      Return v7
    floating:
      v5 = BoxIndex:T v1 #0x6
      v7 = BoxIndex:T v3 #0x6
    """

// A load of another representation than the stored value; a merge of values of two representations in one
// slot.
const PeaVReps: [2]str = [
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x7
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v1 #0x10 %0x2 {0x1}
      v4 = LoadField:T v2 #0x10 {0x1}
      Return v4
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x7
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = StoreField:- v2, v1 #0x10 {0x1}
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v6 = LoadField:T v2 #0x10 {0x1}
      Return v6
    floating:
      v4 = TagTest:B v0
    """,
]

// R15: a phi whose operand on an edge from an unreachable block names a candidate's alias.
const PeaVUnreachable: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      Jump -> b2
    b1:
      Jump -> b2
    b2 <- b0, b1:
      v3 = Phi:T v0, v4
      Return v3
    floating:
      v4 = BoxIndex:T v1 #0x6
    """

// True when the graph `text` passes the rows, escape analysis's output passes them and J33's, and dead-store removal
// after it keeps them.
PeaVClean(a: &Arena, text: str): layout.CompileError!bool {
    var g := helios.ParseGraph(a, text) else { fail layout.CompileError.Internal() }
    return try PeaVCleanGraph(a, mut g)
}

// `PeaVClean` of a graph built by hand.
PeaVCleanGraph(a: &Arena, g: mut helios_ir.Graph): layout.CompileError!bool {
    fake := PeaVFake(unused: 0)
    if (try FirstFinding(&*g, a)).IsSome() || PeaCheckInitStores(&*g, 40).IsSome() {
        return false
    }
    pass := try helios.PeaRun(a, g, &fake, 1000)
    births := try pass.Births(a)
    if (try FirstFinding(&*g, a)).IsSome() || (try PeaCheckVirtual(&*g, pass.Virtuals(), births, a)).IsSome() || PeaCheckInitStores(&*g, 40).IsSome() {
        return false
    }
    try helios.DseRun(a, g, 1000)
    return (try FirstFinding(&*g, a)).IsNone() && PeaCheckInitStores(&*g, 40).IsNone()
}

test "L7-08 verify: a materialization between an allocation and its initializing store keeps BR4's row" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(try PeaVClean(&arena, PeaVInitAcross))
}

test "L7-07 verify: loads and merges of values of other representations keep the SSA rows" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for text in PeaVReps {
        Assert(try PeaVClean(&arena, text))
    }
}

// R15 at a loop header whose predecessors are, in phi order, the back edge, an unreachable block and the forward
// edge: the back edge's operand (the object, which escapes there) is rewritten only when the latch is walked, so the
// unreachable edge must take the forward edge's.
PeaVHeaderUnreachable(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    v := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [v, p][..])
    try g.SetFlags(st, helios_ir.StoreInit)
    try g.SetLocs(st, helios_ir.LocSet(bits: 1))
    vbox := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [v][..])
    // The edges in this order make b1's predecessors b2 (back), b3 (unreachable), b0 (forward).
    _ = try g.SetJump(b2, b1)
    _ = try g.SetJump(b3, b1)
    _ = try g.SetJump(b0, b1)
    ph := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    try g.SetInput(ph, 0, vbox)
    try g.SetInput(ph, 1, vbox)
    try g.SetInput(ph, 2, p)
    c := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [ph][..])
    _ = try g.SetBranch(b1, c, b2, b4)
    _ = try g.SetReturn(b4, ph)
    return g
}

test "L7-07 verify: a phi operand on an edge from an unreachable block keeps the SSA rows" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    Assert(try PeaVClean(a, PeaVUnreachable))
    var g := try PeaVHeaderUnreachable(a)
    Assert(try PeaVCleanGraph(a, mut g))
}

test "L7-08 verify: J33 finds a recipe after materialization behind a recipe DAG" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    m := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    bad := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [p][..])
    // A chain of diamonds, 16 deep: walked once per path it is 2^16 visits; once per node, 17.
    var r := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [p, p][..])
    for _ in 0..16 {
        r = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [r, r][..])
    }
    // The walk takes the last operand first, so the chain is explored before `bad`.
    top := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [bad, r][..])
    fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, top][..])
    c := try g.Add(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetFrameState(guard, fs)
    _ = try g.SetReturn(b0, p)
    born := [helios_ir.EntryBlock]
    f := try PeaCheckVirtual(&g, try PeaVMap(a, &g, [m, bad][..]), born[..], a) else { Panic("J33 missed a recipe behind a DAG") }
    Assert(f.row == PeaRow.AfterMaterialized && f.node == guard && f.virt == 0)
}

test "L7-08 verify: BR4's row takes an element store's object only through the elements-store field" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for off in [u64(40), u64(16)] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        k := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        arr := try g.AddImm(b0, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, 2, [k][..])
        e := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Index32, off, [arr][..])
        z := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        st := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, 2, [e, z, p][..])
        try g.SetFlags(st, helios_ir.StoreInit)
        _ = try g.SetReturn(b0, p)
        found := PeaCheckInitStores(&g, 40)
        // Field 16 of the fresh array is some other elements store: an initializing store into it is the finding.
        Assert(found.IsSome() == (off == 16))
    }
}

// Control flow that stresses the dry rounds: an object updated in a self-loop nested in a loop; one that escapes on
// some iterations of a loop (materialized in the preheader); objects made in a loop body and kept in a field of an
// object made before the loop (materialized at the end of each iteration, read after the loop). Each returns a
// number, so the runs compare by `Outcome.Same`.
const PeaVLoops: [3]str = [
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x1
      v3 = ConstInt32:I32 #0x6
      v4 = AllocObject:X #0x66
      v5 = StoreField:- v4, v1 #0x10 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b3:
      v6 = LoadField:I32 v4 #0x10 {0x1}
      v7 = Int32Lt:B v6, v3
      Branch v7 -> b2, b4
    b2 <- b1, b2:
      v8 = LoadField:I32 v4 #0x10 {0x1}
      v9 = Int32Add:I32 v8, v2
      v10 = StoreField:- v4, v9 #0x10 {0x1}
      v11 = Int32And:I32 v9, v2
      v12 = Int32Lt:B v11, v2
      Branch v12 -> b3, b2
    b3 <- b2:
      Jump -> b1
    b4 <- b1:
      v13 = LoadField:I32 v4 #0x10 {0x1}
      v14 = BoxInt32:T v13
      Return v14
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x1
      v3 = ConstInt32:I32 #0x4
      v4 = AllocObject:X #0x66
      v5 = StoreField:- v4, v1 #0x10 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b5:
      v6 = LoadField:I32 v4 #0x10 {0x1}
      v7 = Int32Lt:B v6, v3
      Branch v7 -> b2, b6
    b2 <- b1:
      v8 = Int32Add:I32 v6, v2
      v9 = StoreField:- v4, v8 #0x10 {0x1}
      v10 = Int32And:I32 v8, v2
      v11 = Int32Lt:B v10, v2
      Branch v11 -> b3, b4
    b3 <- b2:
      v12 = CallRuntime:T v13 #0x3 %0x1 {0x2}
      Jump -> b5
    b4 <- b2:
      Jump -> b5
    b5 <- b3, b4:
      Jump -> b1
    b6 <- b1:
      v14 = LoadField:I32 v4 #0x10 {0x1}
      v15 = BoxInt32:T v14
      Return v15
    floating:
      v13 = BoxIndex:T v4 #0x6
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x1
      v3 = ConstInt32:I32 #0x3
      v4 = AllocObject:X #0x66
      v5 = StoreField:- v4, v0 #0x10 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v6 = Phi:I32 v1, v9
      v7 = Int32Lt:B v6, v3
      Branch v7 -> b2, b3
    b2 <- b1:
      v8 = AllocObject:X #0x66
      v9 = Int32Add:I32 v6, v2
      v10 = BoxInt32:T v9
      v11 = StoreField:- v8, v10 #0x10 %0x2 {0x1}
      v12 = StoreField:- v4, v13 #0x10 {0x1}
      Jump -> b1
    b3 <- b1:
      v14 = LoadField:T v4 #0x10 {0x1}
      v15 = UnboxIndex:X v14
      v16 = LoadField:T v15 #0x10 {0x1}
      Return v16
    floating:
      v13 = BoxIndex:T v8 #0x6
    """,
]

test "L7-07 verify: nested loops, escapes on some iterations and objects kept across iterations keep the rows and the results" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    wants := [u64(6), 4, 3]
    // S1 keeps its object virtual; S2 materializes it once, in the preheader; S3 keeps the holder virtual and
    // materializes each iteration's object at the end of the body.
    allocs := [0, 1, 1]
    for i, text in PeaVLoops {
        Assert(try PeaVClean(a, text))
        g1 := helios.ParseGraph(a, text) else { Panic("a test graph does not parse") }
        var g2 := helios.ParseGraph(a, text) else { Panic("a test graph does not parse") }
        _ = try helios.PeaRun(a, mut g2, &fake, 1)
        Assert(PeaVCount(&g2, helios_ir.Op.AllocObject) == allocs[i])
        ins := [u64(0), 0, 2, 0, 0x0001_0000_0000_0007]
        var m1 := try helios.Model.New(a, 7, 10000)
        var m2 := try helios.Model.New(a, 7, 10000)
        o1 := try helios.Run(a, &g1, ins[..], mut m1)
        o2 := try helios.Run(a, &g2, ins[..], mut m2)
        Assert(o1.kind == helios.OutcomeKind.Returned && o1.Same(&o2) && (o1.value & 0xFFFF_FFFF) == wants[i])
    }
}
// The number of live nodes of op `op` in `g`.
PeaVCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, x) && g.Op(x) == op {
            n += 1
        }
    }
    return n
}

test "L3 HI2 escape analysis: an elements reload goes on the throwing call's normal phi edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = TagTest:B v0 #0x0
          Branch v1 -> b1, b6
        b1 <- b0:
          v2 = ConstInt32:I32 #0x3
          v3 = AllocArray:X v2
          v4 = LoadField:X v3 #0x28 {0x2}
          v5 = BoxIndex:T v3 #0x6
          v6 = CallRuntime:T v5 #0x3 %0x1 {0x0}
          v7 = CallRuntime:T v0 #0x5 %0x2 {0x0} @fs0
          Branch v8 -> b2, b5
        b2 <- b1:
          Branch v9 -> b3, b4
        b3 <- b2:
          ReturnSentinel #0x1
        b4 <- b2:
          ReturnSentinel #0x0
        b5 <- b1, b6:
          v11 = Phi:X v4, v10
          v12 = BoxIndex:T v11 #0x6
          Return v12
        b6 <- b0:
          v10 = UnboxIndex:X v0
          Jump -> b5
        floating:
          v8 = TagTest:B v7 #0xc
          v9 = TagTest:B v7 #0xd
        fs0 = 0 2 - 1 [v0, v0, v0, v0, -]
        """
    var g := helios.ParseGraph(a, src) else { Panic("call edge graph does not parse") }
    Assert((try FirstFinding(&g, a)).IsNone())
    _ = try helios.PeaRun(a, mut g, &fake, 1000)
    Assert((try FirstFinding(&g, a)).IsNone())
    split := g.Succs(1)[1]
    Assert(split != 5 && g.Succs(split)[0] == 5 && g.Succs(1)[0] == 2)
    load := g.First(split)
    Assert(g.Op(load) == helios_ir.Op.LoadField && g.NodeAt(load).imm == 40)
    phi := g.FirstPhi(5)
    Assert(g.Preds(5)[0] == split && g.Input(phi, 0) == load)

    // The same normal edge must refuse a reload if an intervening call could replace the backing store.
    var dirty := helios.ParseGraph(a, src) else { Panic("call edge graph does not parse") }
    try dirty.SetLocs(BldFirstOp(&dirty, helios_ir.Op.CallRuntime), helios_ir.LocSet.Unknown())
    var refused := false
    _ = helios.PeaRun(a, mut dirty, &fake, 1000) else e {
        Assert(e.kind == layout.CompileErrorKind.Unsupported)
        refused = true
    }
    Assert(refused)

    // A pinned, effect-free Refine may use a virtual object here, but inserting its allocation would break
    // either the call-to-sentinel or sentinel-to-TERM window.
    for b in [u32(1), u32(2)] {
        var local := helios.ParseGraph(a, src) else { Panic("call edge graph does not parse") }
        entry := local.Terminator(0)
        len := try local.InsertBefore(entry, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
        arr := try local.InsertBefore(entry, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, [len][..])
        p := BldFirstOp(&local, helios_ir.Op.Param)
        at := local.Terminator(b)
        _ = try local.InsertBefore(at, helios_ir.Op.Refine, helios_ir.Rep.Index32, [arr, p][..])
        Assert((try FirstFinding(&local, a)).IsNone())
        _ = helios.PeaRun(a, mut local, &fake, 1000) else e {
            Assert(e.kind == layout.CompileErrorKind.Unsupported)
            continue
        }
        Assert(false)
    }

    // A reload for a phi on the sentinel leg would precede the TERM test, even after splitting the edge.
    var blocked := helios.ParseGraph(a, src) else { Panic("call edge graph does not parse") }
    saved := blocked.Input(blocked.FirstPhi(5), 0)
    sentinel_phi := try blocked.AddPhi(2, helios_ir.Rep.Index32)
    try blocked.SetInput(sentinel_phi, 0, saved)
    _ = try blocked.InsertBefore(blocked.Terminator(4), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, [sentinel_phi][..])
    Assert((try FirstFinding(&blocked, a)).IsNone())
    _ = helios.PeaRun(a, mut blocked, &fake, 1000) else e {
        Assert(e.kind == layout.CompileErrorKind.Unsupported)
        return
    }
    Assert(false)
}

test "L3 HI2 Refine: a used narrowing stays on its edge and does not block forwarding" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    yes := try g.AddBlock()
    no := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    lim := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 9, helios_ir.NoInputs)
    c := try g.Add(b, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, lim][..])
    _ = try g.SetBranch(b, c, yes, no)
    obj := try g.AddImm(yes, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 200, helios_ir.NoInputs)
    st := try g.AddImm(yes, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, p][..])
    locs := helios_ir.LocSet.Field(0, 16)
    try g.SetLocs(st, locs)
    r := try g.AddImm(yes, helios_ir.Op.Refine, helios_ir.Rep.Int32, u64(u16(helios_ir.Op.Int32Lt)), [x, lim][..])
    copy := try g.Add(yes, helios_ir.Op.Copy, helios_ir.Rep.Int32, [r][..])
    val := try g.AddImm(yes, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
    try g.SetLocs(val, locs)
    _ = try g.AddImm(yes, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, val][..])
    boxed := try g.Add(yes, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [copy][..])
    _ = try g.SetReturn(yes, boxed)
    _ = try g.SetReturn(no, p)
    Assert((try FirstFinding(&g, a)).IsNone())

    var fold := try helios.LinConstFold.New(a, &g)
    _ = try helios.RunStepped(mut fold, mut g, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && g.Op(r) == helios_ir.Op.Refine)
    var branch := helios.LinBranchFold.New(a, &g)
    _ = try helios.RunStepped(mut branch, mut g, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && g.Op(r) == helios_ir.Op.Refine)
    var cp := try helios.LinCopyProp.New(a, &g)
    _ = try helios.RunStepped(mut cp, mut g, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && g.Input(boxed, 0) == r)
    for reach in [helios.LinScope.Block, helios.LinScope.Extended] {
        var elim := try helios.LinRedundancy.New(a, &g, reach)
        _ = try helios.RunStepped(mut elim, mut g, 1)
        Assert((try FirstFinding(&g, a)).IsNone() && g.NodeAt(r).block == yes)
    }
    Assert(g.IsDead(val))
    _ = try helios.PeaRun(a, mut g, &fake, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && g.Op(r) == helios_ir.Op.Refine)
    try helios.DseRun(a, mut g, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && g.Input(boxed, 0) == r && g.NodeAt(r).block == yes)
    Assert(g.IsDead(st))
}

test "L3 HI2 Poll: unknown kills forwarding, empty still kills header values and never exports Addr" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for precise in [0, 1, 2] {
        var g := helios_ir.Graph.New(a)
        b := try g.AddBlock()
        p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        obj := try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
        fs := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
        offsets: [4]u32 = [16, 0, 24, 8]
        reps := [helios_ir.Rep.Tagged, helios_ir.Rep.Word64, helios_ir.Rep.Addr, helios_ir.Rep.Index32]
        for i in 0..offsets.Len() {
            n := try g.AddImm(b, helios_ir.Op.LoadField, reps[i], u64(offsets[i]), [obj][..])
            try g.SetLocs(n, helios_ir.LocSet.Field(0, offsets[i]))
        }
        poll := if precise == 2 { try g.Add(b, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, [p][..]) } else { try g.Add(b, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs) }
        try g.SetFrameState(poll, fs)
        try g.SetFlags(poll, helios_ir.CallMayCollect)
        if precise != 0 {
            try g.SetLocs(poll, helios_ir.LocSet.Empty())
        }
        first := g.NodeCount()
        for i in 0..offsets.Len() {
            n := try g.AddImm(b, helios_ir.Op.LoadField, reps[i], u64(offsets[i]), [obj][..])
            try g.SetLocs(n, helios_ir.LocSet.Field(0, offsets[i]))
        }
        _ = try g.Add(b, helios_ir.Op.LoadRaw, helios_ir.Rep.Tagged, [Trunc[u32](first + 2)][..])
        _ = try g.SetReturn(b, Trunc[u32](first))
        Assert(g.IsSafepoint(poll) && (try FirstFinding(&g, a)).IsNone())
        var elim := try helios.LinRedundancy.New(a, &g, helios.LinScope.Extended)
        _ = try helios.RunStepped(mut elim, mut g, 1)
        Assert((try FirstFinding(&g, a)).IsNone())
        Assert(g.IsDead(Trunc[u32](first)) == (precise != 0))
        for i in 1..offsets.Len() {
            Assert(!g.IsDead(Trunc[u32](first + i)))
        }
    }
}

test "L3 HI2 Poll: BR4 and dead-store removal honor both poll location sets" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for mode in [0, 1, 2] {
        var g := helios_ir.Graph.New(a)
        b := try g.AddBlock()
        p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        obj := try g.AddImm(b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 200, helios_ir.NoInputs)
        st := try g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, p][..])
        try g.SetFlags(st, helios_ir.StoreInit)
        poll := try g.Add(b, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
        fs := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
        try g.SetFrameState(poll, fs)
        if mode != 0 {
            try g.SetLocs(poll, helios_ir.LocSet.Empty())
        }
        if mode == 2 {
            // Removing CallMayCollect must not grant a barrier exception while the Poll remains.
            try g.SetFlags(poll, 0)
        }
        after := try g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, p][..])
        _ = try g.SetReturn(b, p)
        try g.SetFlags(after, helios_ir.StoreInit)
        bad := PeaCheckInitStores(&g, 40) else { Panic("BR4 accepted an init store after poll") }
        Assert(bad.node == after)
        try g.SetFlags(after, helios_ir.StoreBarrier)
        try helios.DseRun(a, mut g, 1)
        Assert((try FirstFinding(&g, a)).IsNone() && PeaCheckInitStores(&g, 40).IsNone())
        Assert(!g.IsDead(st) && g.NodeAt(after).flags == helios_ir.StoreBarrier)
    }
}

test "L3 HI2 dead stores: a narrowed alias cannot inherit the BR4 initialization exception" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    obj := try g.AddImm(b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 200, helios_ir.NoInputs)
    init := try g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, p][..])
    try g.SetFlags(init, helios_ir.StoreInit)
    narrowed := try g.Add(b, helios_ir.Op.Refine, helios_ir.Rep.Index32, [obj, p][..])
    st := try g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [narrowed, p][..])
    try g.SetFlags(st, helios_ir.StoreBarrier)
    _ = try g.SetReturn(b, p)
    Assert((try FirstFinding(&g, a)).IsNone() && PeaCheckInitStores(&g, 40).IsNone())
    try helios.DseRun(a, mut g, 1)
    Assert((try FirstFinding(&g, a)).IsNone() && PeaCheckInitStores(&g, 40).IsNone())
    Assert(!g.IsDead(init) && g.NodeAt(st).flags == helios_ir.StoreBarrier)
}

test "L3 HI2 escape analysis: double elements retain their store conversion before a load" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    val := try g.Add(b, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [p][..])
    len := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    i := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    arr := try g.Add(b, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, [len][..])
    elems := try g.AddImm(b, helios_ir.Op.LoadField, helios_ir.Rep.Index32, 40, [arr][..])
    st := try g.Add(b, helios_ir.Op.StoreElement, helios_ir.Rep.None, [elems, i, val][..])
    read := try g.Add(b, helios_ir.Op.LoadElement, helios_ir.Rep.Float64, [elems, i][..])
    box := try g.Add(b, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [read][..])
    _ = try g.SetReturn(b, box)
    Assert((try FirstFinding(&g, a)).IsNone())
    _ = try helios.PeaRun(a, mut g, &fake, 1)
    Assert((try FirstFinding(&g, a)).IsNone())
    Assert(!g.IsDead(st) && !g.IsDead(read) && g.Input(box, 0) == read)
}
