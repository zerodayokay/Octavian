// Why: Loop-invariant code motion (`Hoist`) must hoist invariant loads and their dependent guards to the preheader while respecting aliasing writes, branches, safepoints, and shared typed-array atomics/calls/polls.
// What: `LoptFieldText`, `LoptTypedText`, `LoptGuardText`, `LoptBranchText`, helpers (`LoptRunLicm`, `LoptBlockOf`, `LoptGuardGraph`, `LoptPosition`), and 14 `test` blocks.
// How: Exercises `Hoist` across field, element, typed-array, global, and intrinsic loads, verifying hoisting conditions, branch/safepoint/atomic barriers, budget-1 stepping, and interpreter parity.

import helios_ir
import layout
import oct_heap.word

// `for (i = 0; i < n; i++) { BODY; s += o.f }` with o argument 0 (its object guard and unbox detached), n argument 1;
// the loop's poll carries the header's frame state.
const LoptFieldText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      v31 = Guard:- v32 !Object @fs0
      v11 = LoadField:T v1 #0x18 {0x1}
      v21 = UnboxInt32:I32 v11
      v22 = Int32Add:I32 v20, v21
      BODY
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    floating:
      v32 = TagTest:B v0 #0x6
      v1 = UnboxIndex:X v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v7, v20]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7, v20]
    """

// `for (i = 0; i < n; i++) { BODY; s += ta[0] }` over typed-array data at a constant offset (kind 12's class).
const LoptTypedText: str = """
    b0:
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v40 = ConstWord64:W #0x1000
      v41 = ConstWord64:W
      v42 = ConstWord64:W #0x7
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      BODY
      v11 = LoadTypedArray:W v40, v41 #0xc {0x100000000000}
      v21 = Word64ToInt32:I32 v11
      v22 = Int32Add:I32 v20, v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    fs0 = 0 4 - - [v2, v2, v2, v2, v7, v20]
    """

// Runs load motion over `g` with `budget`.
LoptRunLicm(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!LoptLicm from a {
    var p := try LoptLicm.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// The block of the first live node of `g` whose op is `op`.
LoptBlockOf(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.BlockId {
    return g.NodeAt(RngFind(g, op, 0)).block
}

test "L7-11 load motion: an invariant field load moves to the preheader, its object guard with it under Hoist" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    text := try LoptFieldText.Replace(a, "BODY", "v50 = ConstInt32:I32")
    before := RngParse(a, text)
    var g := RngParse(a, text)
    p := try LoptRunLicm(a, mut g, DefaultStepBudget)
    Assert(p.Moved() == 1 && p.Hoisted() == 1 && (try LoopTestSsa(&g, a)))
    Assert(LoptBlockOf(&g, helios_ir.Op.LoadField) == 0)
    guard := RngFind(&g, helios_ir.Op.Guard, 0)
    Assert(g.NodeAt(guard).block == 0 && g.NodeAt(guard).check == helios_ir.CheckKind.Hoist)
    // At its own site (fs0's offset 4), with the loop entry's state (fs1's offset 2, the phis' entry values).
    Assert(g.SiteOf(guard).offset == 4)
    fs := g.NodeAt(guard).frame_state
    Assert(g.FrameStateAt(fs).offset == 2 && g.FrameStateValue(fs, 4) == RngFind(&g, helios_ir.Op.ConstInt32, 0))
    // On an object the loop sums the same field: the same Outcome and heap for every trip count.
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    // On a non-object the moved guard exits at the loop entry with Hoist, before any iteration.
    for n in [i32(0), 1, 5] {
        inputs := HtInputs(word.Undefined, HtW(n))
        var m := try Model.New(a, 13, 6000)
        o := try Run(a, &g, inputs[..], mut m)
        Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Hoist && o.frames[0].offset == 2)
    }
}

test "L7-11 load motion: a load whose class the loop may write stays" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    bodies := [
        // A store to the same field class.
        "v50 = StoreField:- v1, v2 #0x18 {0x1}",
        // A call that may write anything.
        "v50 = CallRuntime:T v0 #0x3",
    ]
    for body in bodies {
        text := try LoptFieldText.Replace(a, "BODY", body)
        before := RngParse(a, text)
        var g := RngParse(a, text)
        p := try LoptRunLicm(a, mut g, DefaultStepBudget)
        Assert(p.Moved() == 0 && LoptBlockOf(&g, helios_ir.Op.LoadField) == 2)
        Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    }
    // A store to another class does not hold it back.
    var other := RngParse(a, try LoptFieldText.Replace(a, "BODY", "v50 = StoreField:- v1, v2 #0x20 {0x2}"))
    Assert((try LoptRunLicm(a, mut other, DefaultStepBudget)).Moved() == 1)
}

test "L7-11 load motion (L-293): a typed-array load stays in a loop holding an Atomic node, a Call or a Poll" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // The control: nothing in the loop may write a view, so the load moves.
    quiet := try LoptTypedText.Replace(a, "BODY", "v50 = ConstInt32:I32")
    before := RngParse(a, quiet)
    var g := RngParse(a, quiet)
    Assert((try LoptRunLicm(a, mut g, DefaultStepBudget)).Moved() == 1 && LoptBlockOf(&g, helios_ir.Op.LoadTypedArray) == 0)
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    bodies := [
        // An Atomics store to the same element: the load must see it on the next iteration.
        "v50 = Atomic:W v40, v41, v42 #0x0 {0x100000000000}",
        // An Atomics operation on another view kind's class: views may share the buffer.
        "v50 = Atomic:W v40, v41 #0x0 {0x200000000000}",
        // A call that writes nothing the sets name still counts as a write of every typed-array view.
        "v50 = CallRuntime:T v2 #0x3 {0x0}",
        // The back-edge poll is a Call too.
        "v50 = Poll:- {0x0} @fs0",
    ]
    for body in bodies {
        text := try LoptTypedText.Replace(a, "BODY", body)
        b := RngParse(a, text)
        var h := RngParse(a, text)
        Assert((try LoptRunLicm(a, mut h, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&h, helios_ir.Op.LoadTypedArray) == 2)
        Assert(try LoptSameOn(a, &b, &h, HtObj(9)))
    }
}

test "L7-11 load motion stepped with budget 1 equals unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    text := try LoptFieldText.Replace(a, "BODY", "v50 = ConstInt32:I32")
    var g1 := RngParse(a, text)
    var g2 := RngParse(a, text)
    _ = try LoptRunLicm(a, mut g1, 1)
    _ = try LoptRunLicm(a, mut g2, DefaultStepBudget)
    Assert((try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
}

// `for (i = 0; i < n; i++) { GUARDS; s += LOAD }` with o argument 0 and n argument 1, the loop's poll carrying the
// header's state; two distinct nodes of one constant object (cage index 9), and FLOAT's detached nodes.
const LoptGuardText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v60 = ConstTagged:T #0xfffb000000000009
      v62 = ConstTagged:T #0xfffb000000000009
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      GUARDS
      v11 = LOAD
      v21 = UnboxInt32:I32 v11
      v22 = Int32Add:I32 v20, v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    floating:
      v1 = UnboxIndex:X v0
      v32 = TagTest:B v0 #0x6
      v61 = UnboxIndex:X v62
      FLOAT
    fs0 = 0 4 - - [v0, v0, v0, v0, v7, v20]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7, v20]
    """

// The guard-test graph with GUARDS, LOAD and FLOAT replaced.
LoptGuardGraph(a: &Arena, guards: str, load: str, float: str): layout.CompileError!helios_ir.Graph from a {
    return try LoptParse(a, LoptGuardText, ["GUARDS", "LOAD", "FLOAT"][..], [guards, load, float][..])
}

// The position of node `n` in its block's list.
LoptPosition(g: &helios_ir.Graph, n: helios_ir.NodeId): int {
    var k := 0
    var x := g.First(g.NodeAt(n).block)
    for x != helios_ir.NoNode && x != n {
        k += 1
        x = g.Next(x)
    }
    return k
}

test "L7-11 load motion: a check on a constant object moves with a load from another node of that constant" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    guards := "v31 = CheckTag:- v60 #0x6 !Object @fs0"
    load := "LoadField:T v61 #0x18 {0x1}"
    before := try LoptGuardGraph(a, guards, load, "// none")
    var g := try LoptGuardGraph(a, guards, load, "// none")
    p := try LoptRunLicm(a, mut g, DefaultStepBudget)
    Assert(p.Moved() == 1 && p.Hoisted() == 1 && (try LoopTestSsa(&g, a)))
    check := RngFind(&g, helios_ir.Op.CheckTag, 0)
    Assert(g.NodeAt(check).block == 0 && g.NodeAt(check).check == helios_ir.CheckKind.Hoist)
    Assert(LoptPosition(&g, check) < LoptPosition(&g, RngFind(&g, helios_ir.Op.LoadField, 0)))
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
}

// `for (i = 0; i < n; i++) { if (!(o is an object)) return s; s += o.f }`: the object test is a branch out of the loop.
const LoptBranchText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b3:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b4
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      v40 = TEST
      Branch v40 -> b3, b5
    b3 <- b2:
      v11 = LoadField:T v1 #0x18 {0x1}
      v21 = UnboxInt32:I32 v11
      v22 = Int32Add:I32 v20, v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b4 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    b5 <- b2:
      v13 = BoxInt32:T v20
      Return v13
    floating:
      v1 = UnboxIndex:X v0
    fs1 = 0 2 - - [v0, v0, v0, v0, v7, v20]
    """

test "L7-11 load motion: a branch on the load's object keeps it in the loop; an unrelated branch does not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Moved, LoadField(UnboxIndex(o)) would read the cage at o's low bits before the test that o is an object.
    var tag := try LoptParse(a, LoptBranchText, ["TEST"][..], ["TagTest:B v0 #0x6"][..])
    Assert((try LoptRunLicm(a, mut tag, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&tag, helios_ir.Op.LoadField) == 3)
    // A branch on i alone says nothing about o.
    before := try LoptParse(a, LoptBranchText, ["TEST"][..], ["Int32Ne:B v7, v3"][..])
    var free := try LoptParse(a, LoptBranchText, ["TEST"][..], ["Int32Ne:B v7, v3"][..])
    Assert((try LoptRunLicm(a, mut free, DefaultStepBudget)).Moved() == 1 && LoptBlockOf(&free, helios_ir.Op.LoadField) == 0)
    Assert(try LoptSameOn(a, &before, &free, HtObj(9)))
}

test "L7-11 load motion: the kind check on the object an elements store came from moves with the element load" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // e = o.elements, then o's kind check, then e[0]: e[0] relies on the check though it names e, not o.
    guards := "v31 = Guard:- v32 !Object @fs0\n      v50 = LoadField:X v1 #0x8 {0x2}\n      v51 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs0"
    var g := try LoptGuardGraph(a, guards, "LoadElement:T v50, v4 #0x4 {0x1000000000}", "// none")
    p := try LoptRunLicm(a, mut g, DefaultStepBudget)
    Assert(p.Moved() == 2 && p.Hoisted() == 2 && (try LoopTestSsa(&g, a)))
    kind := RngFind(&g, helios_ir.Op.CheckElementsKind, 0)
    Assert(g.NodeAt(kind).block == 0 && g.NodeAt(kind).check == helios_ir.CheckKind.Hoist)
    Assert(LoptPosition(&g, kind) < LoptPosition(&g, RngFind(&g, helios_ir.Op.LoadElement, 0)))
}

test "L7-11 load motion: a guard five pure levels below the load's index moves with it; a full set keeps the load" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // The constant object's element at o's low bits plus 4 (four adds over UnboxInt32(o)), under the guard that o is an
    // object: the guard names o, five pure levels below the index.
    float := "v63 = UnboxInt32:I32 v0\n      v64 = Int32Add:I32 v63, v5\n      v65 = Int32Add:I32 v64, v5\n      v66 = Int32Add:I32 v65, v5\n      v67 = Int32Add:I32 v66, v5"
    guards := "v31 = Guard:- v32 !Object @fs0"
    load := "LoadElement:T v61, v67 #0x0 {0x100000000}"
    before := try LoptGuardGraph(a, guards, load, float)
    var g := try LoptGuardGraph(a, guards, load, float)
    p := try LoptRunLicm(a, mut g, DefaultStepBudget)
    Assert(p.Moved() == 1 && p.Hoisted() == 1 && LoptBlockOf(&g, helios_ir.Op.Guard) == 0)
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    // An index more than `LoptKeyCap` values deep fills the load's set, which then meets every guard on the path, the
    // exit test (a branch, which cannot move) included, so the load stays.
    var deep := try LoptGuardGraph(a, "// none", "LoadElement:T v61, v63 #0x0 {0x100000000}", "v63 = UnboxInt32:I32 v0")
    ld := RngFind(&deep, helios_ir.Op.LoadElement, 0)
    one := RngFind(&deep, helios_ir.Op.ConstInt32, 1)
    var x := deep.Input(ld, 1)
    for _ in 0..40 {
        x = try deep.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, one][..])
    }
    try deep.SetInput(ld, 1, x)
    Assert((try LoptRunLicm(a, mut deep, DefaultStepBudget)).Moved() == 0)
}

test "L7-11 load motion: a load whose related check reads a class the loop writes stays" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    load := "LoadField:T v1 #0x18 {0x1}"
    // o's shape check reads class 0x2; the store writes it (a transition, say), though not the loaded field's 0x1.
    var g := try LoptGuardGraph(a, "v31 = CheckShape:- v1 [0x5] !Shape {0x2} @fs0\n      v52 = StoreField:- v1, v2 #0x20 {0x2}", load, "// none")
    Assert((try LoptRunLicm(a, mut g, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&g, helios_ir.Op.CheckShape) == 2)
    // A store to another class lets both move.
    var h := try LoptGuardGraph(a, "v31 = CheckShape:- v1 [0x5] !Shape {0x2} @fs0\n      v52 = StoreField:- v1, v2 #0x20 {0x4}", load, "// none")
    p := try LoptRunLicm(a, mut h, DefaultStepBudget)
    Assert(p.Moved() == 1 && p.Hoisted() == 1 && LoptBlockOf(&h, helios_ir.Op.CheckShape) == 0)
}

test "L7-11 load motion: branches over ToBoolean, TypeOf, and LoadField keep dependent loads in the loop" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var tb := try LoptParse(a, LoptBranchText, ["TEST"][..], ["ToBoolean:B v0"][..])
    Assert((try LoptRunLicm(a, mut tb, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&tb, helios_ir.Op.LoadField) == 3)

    ty_text := try LoptBranchText.Replace(a, "v40 = TEST", "v41 = TypeOf:T v0\n      v42 = ConstTagged:T #0xfffc000000000001\n      v40 = TaggedEq:B v41, v42")
    var ty := RngParse(a, ty_text)
    Assert((try LoptRunLicm(a, mut ty, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&ty, helios_ir.Op.LoadField) == 3)

    sh_text := try LoptBranchText.Replace(a, "v40 = TEST", "v41 = LoadField:I32 v1 #0x0 {0x1}\n      v42 = ConstInt32:I32 #0x5\n      v40 = Int32Eq:B v41, v42")
    var sh := RngParse(a, sh_text)
    Assert((try LoptRunLicm(a, mut sh, DefaultStepBudget)).Moved() == 0 && sh.NodeAt(RngFind(&sh, helios_ir.Op.LoadField, 1)).block == 3)
}

test "L7-11 load motion: cross-width integer constants relate bounds checks to typed-array and element loads" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    body := "v50 = ConstUint32:U32\n      v51 = Int32ToUint32:U32 v7\n      v52 = CheckBounds:- v50, v51 !Bounds @fs0"
    var ta := try LoptParse(a, LoptTypedText, ["BODY"][..], [body][..])
    Assert((try LoptRunLicm(a, mut ta, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&ta, helios_ir.Op.LoadTypedArray) == 2)

    guards := "v80 = ConstUint32:U32\n      v81 = Int32ToUint32:U32 v7\n      v31 = CheckBounds:- v80, v81 !Bounds @fs0"
    var el := try LoptGuardGraph(a, guards, "LoadElement:T v61, v82 #0x4 {0x1000000000}", "v82 = ConstInt32:I32")
    Assert((try LoptRunLicm(a, mut el, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&el, helios_ir.Op.LoadElement) == 2)
}

test "L7-11 load motion: default-empty memory checks respect header and buffer writes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    load := "LoadField:T v1 #0x18 {0x1}"
    var shape := try LoptGuardGraph(a, "v31 = CheckShape:- v1 [0x5] !Shape @fs0\n      v52 = StoreField:- v1, v2 #0x0 {0x8}", load, "// none")
    Assert((try LoptRunLicm(a, mut shape, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&shape, helios_ir.Op.CheckShape) == 2)

    var brand := try LoptGuardGraph(a, "v31 = CheckBrandRange:- v1 #0x64000000c8 !BrandRange @fs0\n      v52 = StoreField:- v1, v2 #0x0 {0x8}", load, "// none")
    Assert((try LoptRunLicm(a, mut brand, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&brand, helios_ir.Op.CheckBrandRange) == 2)

    var detach := try LoptGuardGraph(a, "v31 = CheckNotDetached:- v1 !NotDetached @fs0\n      v52 = StoreField:- v1, v2 #0x20 {0x400000000000000}", load, "// none")
    Assert((try LoptRunLicm(a, mut detach, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&detach, helios_ir.Op.CheckNotDetached) == 2)
}

test "L7-11 load motion (01 E6/E7): safepoint keeps OffAux8, partial OffElements, and shared CheckElementsKind" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // 1. Word-0 / OffAux8 read stays in a Poll loop.
    var aux := try LoptGuardGraph(a, "v31 = Guard:- v32 !Object @fs0", "LoadField:X v1 #0x4 {0x8}", "// none")
    Assert((try LoptRunLicm(a, mut aux, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&aux, helios_ir.Op.LoadField) == 2)

    // 2. OffElements:X stays when its LoadElement user uses loop-variant index v7 (stays in loop).
    var part := try LoptGuardGraph(a, "v31 = Guard:- v32 !Object @fs0\n      v50 = LoadField:X v1 #0x8 {0x2}\n      v51 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs0", "LoadElement:T v50, v7 #0x4 {0x1000000000}", "// none")
    Assert((try LoptRunLicm(a, mut part, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&part, helios_ir.Op.LoadField) == 2)

    // 3. OffElements:X and CheckElementsKind stay when a StoreElement also exists in the loop.
    var st := try LoptGuardGraph(a, "v31 = Guard:- v32 !Object @fs0\n      v50 = LoadField:X v1 #0x8 {0x2}\n      v51 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs0\n      v52 = StoreElement:- v50, v7, v4 #0x4 {0x1000000000}", "LoadElement:T v50, v4 #0x4 {0x1000000000}", "// none")
    pst := try LoptRunLicm(a, mut st, DefaultStepBudget)
    Assert(pst.Moved() == 0 && pst.Hoisted() == 0 && LoptBlockOf(&st, helios_ir.Op.LoadField) == 2 && LoptBlockOf(&st, helios_ir.Op.CheckElementsKind) == 2)

    // 4. CheckElementsKind stays if any other LoadElement remains in the loop across Poll.
    pre_text := try LoptGuardText.Replace(a, "v5 = ConstInt32:I32 #0x1", "v5 = ConstInt32:I32 #0x1\n      v50 = LoadField:X v1 #0x8 {0x2}")
    shared_text := try LoptParse(a, pre_text, ["GUARDS", "LOAD", "FLOAT"][..], ["v51 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs0\n      v52 = LoadElement:T v50, v7 #0x4 {0x1000000000}", "LoadElement:T v50, v4 #0x4 {0x1000000000}", "// none"][..])
    var shared := shared_text
    ps := try LoptRunLicm(a, mut shared, DefaultStepBudget)
    Assert(ps.Hoisted() == 0 && LoptBlockOf(&shared, helios_ir.Op.CheckElementsKind) == 2)

    // 5. AllocObject (without Poll) also marks the loop a safepoint.
    alloc_text := try LoptFieldText.Replace(a, "v30 = Poll:- {0x0} @fs1", "// no poll")
    alloc_body := try alloc_text.Replace(a, "BODY", "v50 = AllocObject:X #0x7")
    alloc_hdr := try alloc_body.Replace(a, "v11 = LoadField:T v1 #0x18 {0x1}", "v11 = LoadField:X v1 #0x4 {0x8}")
    var al := RngParse(a, alloc_hdr)
    Assert((try LoptRunLicm(a, mut al, DefaultStepBudget)).Moved() == 0)
}

test "L7-11 load motion: zero-operand LoadGlobal and LoadIntrinsic obey checks and body branches" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var realm := try LoptGuardGraph(a, "v31 = CheckSameRealm:- v0 !SameRealm @fs0", "LoadGlobal:T #0x2 {0x100000000000000}", "// none")
    Assert((try LoptRunLicm(a, mut realm, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&realm, helios_ir.Op.LoadGlobal) == 2)

    var fn_chk := try LoptGuardGraph(a, "v31 = CheckFunction:- v0 #0x4d !Function @fs0", "LoadIntrinsic:T #0x1 {0x0}", "// none")
    Assert((try LoptRunLicm(a, mut fn_chk, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&fn_chk, helios_ir.Op.LoadIntrinsic) == 2)

    br_text := try LoptBranchText.Replace(a, "v11 = LoadField:T v1 #0x18 {0x1}", "v11 = LoadGlobal:T #0x2 {0x100000000000000}")
    var br := try LoptParse(a, br_text, ["TEST"][..], ["Int32Ne:B v7, v3"][..])
    Assert((try LoptRunLicm(a, mut br, DefaultStepBudget)).Moved() == 0 && LoptBlockOf(&br, helios_ir.Op.LoadGlobal) == 3)

    // Without checks or in-body branches, a pure intrinsic load still moves out of a counted loop.
    var ok := try LoptGuardGraph(a, "// none", "LoadIntrinsic:T #0x1 {0x0}", "// none")
    Assert((try LoptRunLicm(a, mut ok, DefaultStepBudget)).Moved() == 1 && LoptBlockOf(&ok, helios_ir.Op.LoadIntrinsic) == 0)
}

test "V1 review [B4]/[B6]: nested user zero-trip inner loop never hoists body check to preheader; OffStoreLength respects E6" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // [B4]: Nested user loop (`b1` outer with Poll in `b6`, `b3` inner with no Poll and check in `b4`).
    // `b3` is NOT a `TryStripMine` chunk loop (M can be 0!), so `LoptEntryState` must return NoFrameState and
    // `LoptLicm` must NOT hoist `b4`'s `CheckShape` into `b2` (inner preheader).
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    b5 := try g.AddBlock()
    b6 := try g.AddBlock()
    p_a := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_n := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    p_m := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    obj := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p_a][..])
    n_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p_n][..])
    m_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p_m][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond_i := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, n_i][..])
    _ = try g.SetBranch(b1, cond_i, b2, b5)

    // Inner preheader `b2`
    _ = try g.SetJump(b2, b3)

    // Inner header `b3`
    phi_j := try g.AddPhi(b3, helios_ir.Rep.Int32)
    cond_j := try g.Add(b3, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_j, m_i][..])
    _ = try g.SetBranch(b3, cond_j, b4, b6)

    // Inner body `b4` (no Poll, CheckShape with inside-body PC 42!)
    fs_body := try g.InternFrameState(0, 42, helios_ir.NoFrameState, helios_ir.NoReg, [p_a, p_a, p_a, p_a][..])
    sh_ex := try g.AddExtra([u32(7)][..])
    chk := try g.AddImm(b4, helios_ir.Op.CheckShape, helios_ir.Rep.None, sh_ex, [obj][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Shape)
    try g.SetFrameState(chk, fs_body)
    j_next := try g.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_j, c1][..])
    _ = try g.SetJump(b4, b3)
    try g.SetInputs(phi_j, [c0, j_next][..])

    // Outer latch `b6` (holds Poll at outer header PC 10)
    fs_outer := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p_a, p_a, p_a, p_a][..])
    i_next := try g.Add(b6, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    poll := try g.Add(b6, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFlags(poll, helios_ir.CallMayCollect)
    try g.SetFrameState(poll, fs_outer)
    _ = try g.SetJump(b6, b1)
    try g.SetInputs(phi_i, [c0, i_next][..])

    _ = try g.SetReturn(b5, p_a)

    _ = try LoptRunLicm(a, mut g, DefaultStepBudget)
    Assert(g.NodeAt(chk).block == b4)

    // [B6]: Safepoint loop with `elems = LoadField:X(v1, OffElements)`, `CheckElementsKind`, `OffStoreLength`,
    // and an unrelated remaining `LoadElement(v50_other, v7)` across `Poll`: `CheckElementsKind` MUST stay in loop!
    pre_b6 := try LoptGuardText.Replace(a, "v5 = ConstInt32:I32 #0x1", "v5 = ConstInt32:I32 #0x1\n      v49 = LoadField:X v1 #0x8 {0x2}")
    b6_g := try LoptParse(a, pre_b6, ["GUARDS", "LOAD", "FLOAT"][..],
        ["v50 = LoadField:X v1 #0x8 {0x2}\n      v51 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs0\n      v52 = LoadElement:T v49, v7 #0x4 {0x1000000000}",
            "LoadField:I32 v50 #0x10 {0x4000000000000000}", "// none"][..])
    var gb6 := b6_g
    pb6 := try LoptRunLicm(a, mut gb6, DefaultStepBudget)
    Assert(pb6.Hoisted() == 0 && LoptBlockOf(&gb6, helios_ir.Op.CheckElementsKind) == 2)
}
