// Why: escape-analysis verifier rows must accept PeaPass output and flag double materialization or unsafe StoreInit.
//
// What: 6 unit tests covering PeaVerify, PeaCheckVirtual, PeaCheckInitStores, and CheckPeaEager.
//
// How: runs escape analysis on clean graphs and seeds duplicate allocations, post-materialization exit recipes,
// multiple recipes for one virtual, safepoints before StoreInit, and non-exempt pre-guard writes.

import helios
import helios_ir
import layout

// The fake object layout of these tests (as helios' tests have): shape 102 has one field at 16; arrays keep their
// length at 48 and elements store at 40.
struct PeaVFake {
    unused: u8
}

impl helios.PeaLayout for PeaVFake {
    FieldCount(&self, s: u64): ?int {
        return if s == 102 { some(1) } else { none }
    }
    FieldOffset(&self, s: u64, i: int): u64 {
        return 16
    }
    FieldLocs(&self, s: u64, i: int): helios_ir.LocSet {
        return helios_ir.LocSet(bits: 1)
    }
    Transition(&self, from: u64, to: u64): bool {
        return false
    }
    ShapeOffset(&self): u64 {
        return 0
    }
    LengthOffset(&self): u64 {
        return 48
    }
    ElementsOffset(&self): u64 {
        return 40
    }
    ElementsLocs(&self): helios_ir.LocSet {
        return helios_ir.LocSet(bits: 2)
    }
}

// What escape analysis leaves for each shape of its output: an object escaping in one branch (materialized in both),
// one made in a loop body that escapes there (a new object each iteration), one only an exit names, one a merge
// leaves virtual with a field phi then returns, one an exit names after such a merge, one a loop updates then
// returns, an array materialized on one path, a cycle an exit names, an arguments object, folded identity compares,
// and an object passed to a call that may throw, whose lazy state leaves register 1 empty (CT4.7).
const PeaVGraphs: [11]str = [
    """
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
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x3
      Jump -> b1
    b1 <- b0, b2:
      v3 = Phi:I32 v1, v6
      v4 = Int32Lt:B v3, v2
      Branch v4 -> b2, b3
    b2 <- b1:
      v5 = ConstInt32:I32 #0x1
      v6 = Int32Add:I32 v3, v5
      v7 = AllocObject:X #0x66
      v8 = StoreField:- v7, v0 #0x10 %0x2 {0x1}
      v9 = CallRuntime:T v10 #0x3 %0x1 {0x2}
      Jump -> b1
    b3 <- b1:
      Return v0
    floating:
      v10 = BoxIndex:T v7 #0x6
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v3 = TagTest:B v0
      v4 = Guard:- v3 !Int32 @fs0
      v5 = CallRuntime:T v6 #0x3 %0x1 {0x2}
      Return v0
    floating:
      v6 = BoxIndex:T v1 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v6]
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
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = ConstInt32:I32 #0x3
      v3 = AllocArray:X v2
      v4 = LoadField:X v3 #0x28 {0x2}
      v5 = ConstInt32:I32 #0x0
      v7 = StoreElement:- v4, v5, v0 %0x2 {0x100000000}
      Branch v10 -> b1, b2
    b1 <- b0:
      Return v0
    b2 <- b0:
      Return v11
    floating:
      v10 = TagTest:B v0
      v11 = BoxIndex:T v3 #0x6
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v1, v6 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v5 #0x10 %0x2 {0x1}
      v7 = TagTest:B v0
      v8 = Guard:- v7 !Int32 @fs0
      Return v0
    floating:
      v5 = BoxIndex:T v1 #0x6
      v6 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v5]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocArguments:X v0, v1
      v3 = TagTest:B v1
      v4 = Guard:- v3 !Int32 @fs0
      Return v0
    floating:
      v5 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v5]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = AllocObject:X #0x66
      Branch v7 -> b1, b3
    b1 <- b0:
      Branch v8 -> b3, b2
    b2 <- b1:
      Return v0
    b3 <- b0, b1:
      Return v6
    floating:
      v5 = BoxIndex:T v1 #0x6
      v6 = BoxIndex:T v2 #0x6
      v7 = TaggedEq:B v5, v0
      v8 = TaggedEq:B v5, v6
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v3 = CallRuntime:T v4 #0x5 %0x2 {0x2} @fs0
      Branch v5 -> b1, b4
    b1 <- b0:
      Branch v6 -> b2, b3
    b2 <- b1:
      ReturnSentinel #0x1
    b3 <- b1:
      ReturnSentinel #0x0
    b4 <- b0:
      Return v0
    floating:
      v4 = BoxIndex:T v1 #0x6
      v5 = TagTest:B v3 #0xc
      v6 = TagTest:B v3 #0xd
    fs0 = 0 2 - 1 [v0, v0, v0, v0, -]
    """,
]

test "L7-07 verify: what escape analysis leaves passes J33's and BR4's rows and the SSA rows" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    for text in PeaVGraphs {
        var g := helios.ParseGraph(a, text) else { Panic("a test graph does not parse") }
        pass := try helios.PeaRun(a, mut g, &fake, 1000)
        births := try pass.Births(a)
        Assert((try FirstFinding(&g, a)).IsNone())
        Assert((try PeaCheckVirtual(&g, pass.Virtuals(), births, a)).IsNone())
        Assert(PeaCheckInitStores(&g, 40).IsNone())
        try PeaVerify(&g, pass.Virtuals(), births, 40, a)
        // Dead-store removal after it keeps the SSA rows and BR4's.
        try helios.DseRun(a, mut g, 1000)
        Assert((try FirstFinding(&g, a)).IsNone() && PeaCheckInitStores(&g, 40).IsNone())
    }
}

// b0 allocates `first`, jumps to b1, which allocates `second` and returns; or, with `loop`, b1 is a loop whose body
// b2 allocates `second` and b3 returns. Both allocations stand for virtual object 0, born in b0.
struct PeaVTwice {
    g: helios_ir.Graph
    first: helios_ir.NodeId
    second: helios_ir.NodeId
    body: helios_ir.BlockId
}

PeaVBuildTwice(a: &Arena, loop: bool): layout.CompileError!PeaVTwice from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    first := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)
    var body := b1
    var second := helios_ir.NoNode
    if loop {
        b2 := try g.AddBlock()
        b3 := try g.AddBlock()
        c := try g.Add(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
        _ = try g.SetBranch(b1, c, b2, b3)
        second = try g.AddImm(b2, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
        _ = try g.SetJump(b2, b1)
        _ = try g.SetReturn(b3, p)
        body = b2
    } else {
        second = try g.AddImm(b1, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
        _ = try g.SetReturn(b1, p)
    }
    return PeaVTwice(g: g, first: first, second: second, body: body)
}

// The map naming `nodes` as materializations of object 0.
PeaVMap(a: &Arena, g: &helios_ir.Graph, nodes: []helios_ir.NodeId): layout.CompileError![]u32 from a {
    var virt := a.Slice[u32](g.NodeCount()) else { fail layout.CompileError.Internal() }
    virt.Fill(0xFFFF_FFFF)
    for n in nodes {
        virt[int(n)] = 0
    }
    return virt[..]
}

test "L7-07 verify: J33 finds an object materialized twice on a path, in straight code and around a loop" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    born0 := [helios_ir.EntryBlock]
    for loop in [false, true] {
        t := try PeaVBuildTwice(a, loop)
        virt := try PeaVMap(a, &t.g, [t.first, t.second][..])
        f := try PeaCheckVirtual(&t.g, virt, born0[..], a) else { Panic("J33 missed a second materialization") }
        Assert(f.row == PeaRow.Once && f.node == t.second && f.virt == 0)
        // Each alone is no finding.
        Assert((try PeaCheckVirtual(&t.g, try PeaVMap(a, &t.g, [t.first][..]), born0[..], a)).IsNone())
        Assert((try PeaCheckVirtual(&t.g, try PeaVMap(a, &t.g, [t.second][..]), born0[..], a)).IsNone() != loop)
    }
    // An object born in the loop body is a new object each iteration: materializing it there each time is right.
    t := try PeaVBuildTwice(a, true)
    born2 := [t.body]
    Assert((try PeaCheckVirtual(&t.g, try PeaVMap(a, &t.g, [t.second][..]), born2[..], a)).IsNone())
    var failed := false
    PeaVerify(&t.g, try PeaVMap(a, &t.g, [t.first, t.second][..]), born0[..], 40, a) else { failed = true }
    Assert(failed)
}

test "L7-08 verify: J33 finds a recipe of an object a path already materialized" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    m := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    r := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [p][..])
    fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, r][..])
    c := try g.Add(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetFrameState(guard, fs)
    _ = try g.SetReturn(b0, p)
    born := [helios_ir.EntryBlock]
    // The recipe after the materialization is the finding; the recipe alone (no materialization) is not.
    f := try PeaCheckVirtual(&g, try PeaVMap(a, &g, [m, r][..]), born[..], a) else { Panic("J33 missed a recipe after materialization") }
    Assert(f.row == PeaRow.AfterMaterialized && f.node == guard && f.block == b0)
    Assert((try PeaCheckVirtual(&g, try PeaVMap(a, &g, [r][..]), born[..], a)).IsNone())
}

test "L7-08 verify: BR4's row finds an initializing store a safepoint separates from its allocation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for with_call in [false, true] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        m := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
        if with_call {
            call := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 3, [p][..])
            try g.SetFlags(call, helios_ir.CallMayCollect)
        }
        st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [m, p][..])
        try g.SetFlags(st, helios_ir.StoreInit)
        _ = try g.SetReturn(b0, p)
        found := PeaCheckInitStores(&g, 40)
        Assert(found.IsSome() == with_call)
        if f := found {
            Assert(f.row == PeaRow.InitStore && f.node == st)
        }
    }
}

test "L3 HI2 J24: only the marked materialization and its own stores are exempt before an eager check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaVFake(unused: 0)
    // A cycle has no recipe: the pass emits both allocations, the initialization and its barriered cycle link.
    var g := helios.ParseGraph(a, PeaVGraphs[7]) else { Panic("cycle graph does not parse") }
    pass := try helios.PeaRun(a, mut g, &fake, 1000)
    proof := pass.Materializations()
    marks := [helios.BuildMark(code: 0, pc: 2, first_node: 1, first_block: 0)]
    Assert((try FirstFinding(&g, a)).IsNone())
    Assert((try CheckBuildEager(&g, marks[..], a)).IsSome())
    Assert((try CheckPeaEager(&g, marks[..], proof, 40, a)).IsNone())
    guard := BldFirstOp(&g, helios_ir.Op.Guard)
    store := BldFirstOp(&g, helios_ir.Op.StoreField)
    m := g.Input(store, 0)
    var other := g.Next(m)
    if g.Op(other) != helios_ir.Op.AllocObject {
        // The other object may be allocated before this store's owner, not after it.
        other = g.Prev(m)
    }
    Assert(g.Op(other) == helios_ir.Op.AllocObject && m != other && proof[int(store)] == m)
    try g.SetInput(store, 0, other)
    Assert((try CheckPeaEager(&g, marks[..], proof, 40, a)).IsSome())
    try g.SetInput(store, 0, m)

    // Id order is unchanged by moving a node: a store before its owner is not an initializer.
    after := g.Next(store)
    try g.Unlink(store)
    try g.PlaceBefore(store, m)
    Assert(BldIs(try CheckPeaEager(&g, marks[..], proof, 40, a), BuildRow.Eager))
    try g.Unlink(store)
    try g.PlaceBefore(store, after)
    Assert((try CheckPeaEager(&g, marks[..], proof, 40, a)).IsNone())

    // A proof naming a node outside the graph is not an exemption.
    var forged := a.Slice[helios_ir.NodeId](proof.Len()) else { Panic("proof scratch") }
    forged.CopyFrom(proof)
    forged[int(store)] = Trunc[u32](g.NodeCount())
    Assert(BldIs(try CheckPeaEager(&g, marks[..], forged[..], 40, a), BuildRow.Eager))

    p := g.Input(g.Terminator(0), 0)
    for op in [helios_ir.Op.StoreGlobal, helios_ir.Op.CallRuntime, helios_ir.Op.AllocObject] {
        args := [p]
        n := try g.InsertBefore(guard, op, if op == helios_ir.Op.AllocObject { helios_ir.Rep.Index32 } else if op == helios_ir.Op.CallRuntime { helios_ir.Rep.Tagged } else { helios_ir.Rep.None }, if op == helios_ir.Op.AllocObject { helios_ir.NoInputs } else { args[..] })
        Assert((try CheckPeaEager(&g, marks[..], proof, 40, a)).IsSome())
        try g.Remove(n)
    }
}

test "L3 HI2 J33: one exit chain cannot name two distinct recipes for one virtual identity" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    r := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [p][..])
    rival := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 102, [p][..])
    outer := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, r][..])
    c := try g.Add(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
    guard := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    _ = try g.SetReturn(b, p)
    born := [b]
    virt := try PeaVMap(a, &g, [r, rival][..])
    shared := try g.InternFrameState(1, 2, outer, helios_ir.NoReg, [p, p, p, p, r][..])
    try g.SetFrameState(guard, shared)
    Assert((try PeaCheckVirtual(&g, virt, born[..], a)).IsNone())
    duplicate := try g.InternFrameState(1, 2, outer, helios_ir.NoReg, [p, p, p, p, rival][..])
    try g.SetFrameState(guard, duplicate)
    f := try PeaCheckVirtual(&g, virt, born[..], a) else { Panic("duplicate recipes were accepted") }
    Assert(f.row == PeaRow.DuplicateRecipe && f.node == guard)
    invalid := [helios_ir.NoBlock]
    var refused := false
    _ = PeaCheckVirtual(&g, virt, invalid[..], a) else e {
        Assert(e.kind == layout.CompileErrorKind.Verify)
        refused = true
    }
    Assert(refused)
}
