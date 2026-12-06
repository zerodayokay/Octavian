// Why: Partial escape analysis and dead-store elimination must handle cyclic recipes, raw int32 fields in exits, shared frame states, shape checks, `Select` identity compares, and large-CFG state caps.
// What: Edge fixture constants/builders (`PeaTDseRecipe`, `PeaTArgsCycle`, `PeaTRawField`, `PeaTSharedState`, `PeaTShapeChecks`, `PeaTIdentityHard`, `PeaTManyBlocks`) and 9 `test` blocks.
// How: Targets corner cases (stores visible only to exit recipes, lower-index `arguments` cycles, non-value exit fields, shared frame states, allocation/transition shape checks, and 4,200-block exit-state caps) against the PEA harness.

import helios_ir
import layout

// `obj` (shape 200, non-candidate) is referenced only by `holder` (virtual), which the guard's frame state names:
// the guard's recipe of `holder` references `obj`, so the store of argument 0 into it before the guard is seen by
// the exit, though argument 1's store overwrites it after.
const PeaTDseRecipe: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0xc8
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = AllocObject:X #0x66
      v5 = StoreField:- v4, v6 #0x10 %0x2 {0x1}
      v7 = TagTest:B v1
      v8 = Guard:- v7 !Int32 @fs0
      v9 = StoreField:- v2, v1 #0x10 {0x1}
      Return v0
    floating:
      v6 = BoxIndex:T v2 #0x6
      v10 = BoxIndex:T v4 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v10]
    """

test "L7-07 dead-store removal: a store into an object an exit's recipe references stays" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := try PeaTPass(a, PeaTDseRecipe, 1000)
    Assert(PeaTCount(&g, helios_ir.Op.RematObject) == 1 && PeaTCount(&g, helios_ir.Op.StoreField) == 2)
    try DseRun(a, mut g, 1000)
    // Both stores into `obj` stay: the guard's exit rebuilds `holder`, whose field is `obj` with argument 0 in it.
    Assert(PeaTCount(&g, helios_ir.Op.StoreField) == 2)
}

// `args` (an `arguments` object of `obj`) has the lower node id, and `obj`'s field holds `args`: a cycle that
// escapes by the return. The graph is built by hand so the node ids differ from the order of the block.
PeaTArgsCycle(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    args := try g.Add(helios_ir.NoBlock, helios_ir.Op.AllocArguments, helios_ir.Rep.Index32, [p][..])
    obj := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    obj_box := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])
    try g.SetInput(args, 0, obj_box)
    try g.Place(args, b0)
    args_box := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [args][..])
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, args_box][..])
    try g.SetFlags(st, helios_ir.StoreInit)
    try g.SetLocs(st, PeaTField)
    _ = try g.SetReturn(b0, args_box)
    return g
}

test "L7-07 escape analysis: a cycle through an arguments object of a lower index is materialized" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTArgsCycle(a)
    var g2 := try PeaTArgsCycle(a)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocArguments) == 1 && PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// The exit names an object whose field holds a raw `Int32`, which a recipe would box: cannot
// recipe form, so the object is materialized before the guard.
const PeaTRawField: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x7
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v1 #0x10 %0x2 {0x1}
      v4 = TagTest:B v0
      v5 = Guard:- v4 !Int32 @fs0
      Return v0
    floating:
      v6 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v6]
    """

test "L7-08 escape analysis: an exit naming an object with a field that is no value word materializes it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTRawField)
    g2 := try PeaTPass(a, PeaTRawField, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.RematObject) == 0 && PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Two guards of one bytecode share a frame state that names a virtual object.
const PeaTSharedState: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v1 #0x10 %0x2 {0x1}
      v4 = TagTest:B v0
      v5 = Guard:- v4 !Int32 @fs0
      v6 = TagTest:B v1
      v7 = Guard:- v6 !Int32 @fs0
      Return v0
    floating:
      v8 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v8]
    """

test "L7-08 escape analysis: guards that shared a frame state keep sharing one, with one recipe" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTSharedState)
    g2 := try PeaTPass(a, PeaTSharedState, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.RematObject) == 1)
    var fs := helios_ir.NoFrameState
    var guards := 0
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.Guard {
            guards += 1
            Assert(fs == helios_ir.NoFrameState || g2.NodeAt(n).frame_state == fs)
            fs = g2.NodeAt(n).frame_state
        }
    }
    Assert(guards == 2)
    Assert(try PeaTAgree(a, &g1, &g2))
}

test "L7-07 escape analysis: a graph with no loop takes one round, and one with no candidate allocates nothing node-sized" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaTFake(unused: 0)
    for text in [PeaTNoEscape, PeaTLoopVirtual] {
        var g := try PeaTParse(a, text)
        var pass := try PeaStart(a, &g, &fake)
        _ = try RunStepped(mut pass, mut g, 1000)
        // No dry round ends in a graph with no loop: the apply round alone decides.
        Assert((pass.round == 0) == (text == PeaTNoEscape))
    }
    // Shape 200 is not modelled: no candidate, so no node-sized array.
    g := try PeaTParse(a, PeaTDse)
    pass := try PeaStart(a, &g, &fake)
    Assert(pass.nv == 0 && pass.cand.Len() == 0 && pass.alias.Len() == 0 && pass.seen.Len() == 0)
}

// Shape checks removed by PEA: after a transition to shape 101 (the shape word is written, so the
// interpreter's check reads it), a check that accepts 101 cannot fail and goes; one that accepts only 100, the shape
// the object no longer has, must stay and exit, so the object is materialized in shape 101 before it.
const PeaTShapeChecks: [2]str = [
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v0 #0x18 %0x2 {0x1}
      v5 = ConstInt32:I32 #0x65
      v6 = StoreField:- v2, v5 {0x1}
      v7 = StoreField:- v2, v1 #0x20 {0x1}
      v8 = CheckShape:- v2 [0x65, 0x66] !Shape @fs0
      v9 = LoadField:T v2 #0x20 {0x1}
      Return v9
    fs0 = 0 2 - - [v0, v0, v0, v0, -]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v0 #0x18 %0x2 {0x1}
      v5 = ConstInt32:I32 #0x65
      v6 = StoreField:- v2, v5 {0x1}
      v7 = StoreField:- v2, v1 #0x20 {0x1}
      v8 = CheckShape:- v2 [0x64] !Shape @fs0
      v9 = LoadField:T v2 #0x20 {0x1}
      Return v9
    fs0 = 0 2 - - [v0, v0, v0, v0, -]
    """,
]

test "L7-07 escape analysis: a shape check of a virtual object goes only when its shape passes it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for i, text in PeaTShapeChecks {
        g1 := try PeaTParse(a, text)
        g2 := try PeaTPass(a, text, 1000)
        passes := i == 0
        Assert(PeaTCount(&g2, helios_ir.Op.CheckShape) == (if passes { 0 } else { 1 }))
        Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == (if passes { 0 } else { 1 }))
        for k in 0..g2.NodeCount() {
            n := Trunc[u32](k)
            if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
                Assert(g2.NodeAt(n).imm == 101)
            }
        }
        // The check that stays exits in both runs (the graph in reads the shape word it wrote); a removed one would
        // return instead.
        Assert(try PeaTAgree(a, &g1, &g2))
    }
}

// Identity compares that must not fold to 0: a load that gives the object back from another virtual object's field
// folds to 1; a `Select` that may give the object makes it escape, and the compare stays.
const PeaTIdentityHard: [2]str = [
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v4 #0x10 %0x2 {0x1}
      v5 = LoadField:T v2 #0x10 {0x1}
      Branch v6 -> b1, b2
    b1 <- b0:
      Return v0
    b2 <- b0:
      v7 = ConstTagged:T #0x1
      Return v7
    floating:
      v4 = BoxIndex:T v1 #0x6
      v6 = TaggedEq:B v5, v4
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      Branch v6 -> b1, b2
    b1 <- b0:
      Return v0
    b2 <- b0:
      v7 = ConstTagged:T #0x1
      Return v7
    floating:
      v3 = TagTest:B v0
      v4 = BoxIndex:T v1 #0x6
      v5 = Select:T v3, v4, v0
      v6 = TaggedEq:B v5, v4
    """,
]

test "L7-07 escape analysis: identity compares through a field load fold to 1, and through a Select do not fold" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for i, text in PeaTIdentityHard {
        g1 := try PeaTParse(a, text)
        g2 := try PeaTPass(a, text, 1000)
        if i == 0 {
            Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.TaggedEq) == 0)
            t := g2.Terminator(0)
            c := g2.Input(t, 0)
            Assert(g2.Op(c) == helios_ir.Op.ConstBit && g2.NodeAt(c).imm == 1)
        } else {
            Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
        }
        Assert(try PeaTAgree(a, &g1, &g2))
    }
}
// 64 arrays of 16 elements (64 x 16 slots) in a function of 4,200 blocks: naive exit states would take 4.6M
// words, past `PeaMaxStateWords`, so the last candidates are dropped until they fit.
PeaTManyBlocks(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    var b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    len := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 16, helios_ir.NoInputs)
    for _ in 0..PeaMaxVirtual {
        _ = try g.AddImm(b, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, 2, [len][..])
    }
    for _ in 0..4200 {
        next := try g.AddBlock()
        _ = try g.SetJump(b, next)
        b = next
    }
    _ = try g.SetReturn(b, p)
    return g
}

test "L7-07 escape analysis: the exit states of a function of many blocks stay under their cap" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g := try PeaTManyBlocks(a)
    fake := PeaTFake(unused: 0)
    pass := try PeaStart(a, &g, &fake)
    Assert(pass.nv > 0 && pass.nv < PeaMaxVirtual && pass.nb * (pass.ns + pass.nv) <= PeaMaxStateWords)
}

test "L3 HI2 shape checks: an allocation's own shape gives the same checked outcome without a shape store" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    fake := PeaTFake(unused: 0)
    for shape in [u32(101), 102] {
        src := """
            b0:
              v0 = Param:T #0x4
              v1 = AllocObject:X #0x66
              v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
              v3 = CheckShape:- v1 [0x66] !Shape @fs0
              v4 = LoadField:T v1 #0x10 {0x1}
              Return v4
            fs0 = 0 2 - - [v0, v0, v0, v0]
            """
        var before := try PeaTParse(a, src)
        var after := try PeaTParse(a, src)
        for i in 0..before.NodeCount() {
            n := Trunc[u32](i)
            if before.Op(n) == helios_ir.Op.CheckShape {
                try before.SetImm(n, try before.AddExtra([shape][..]))
                try after.SetImm(n, try after.AddExtra([shape][..]))
            }
        }
        _ = try PeaRun(a, mut after, &fake, 1000)
        passes := shape == 102
        r := try PeaTRun(a, &before, PeaTW(1), PeaTW(2))
        Assert(r.o.kind == (if passes { OutcomeKind.Returned } else { OutcomeKind.Exited }))
        Assert(PeaTCount(&after, helios_ir.Op.CheckShape) == (if passes { 0 } else { 1 }))
        Assert(try PeaTAgree(a, &before, &after))
    }
}
