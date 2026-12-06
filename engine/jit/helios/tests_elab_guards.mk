// Why: Elaboration must never hoist an unboxed or checked value above a dominating guard or choose an e-class member whose skeleton inputs do not dominate the use.
// What: Three correctness tests and one error-handling test (ElabBuildUnbox, ElabTestForeign, ElabBuildSibling, ElabBuildLater, ElabTestRefused, ElabBuildUnboxSameBlock).
// How: Builds graphs with guarded cage unboxes, cross-block skeleton values, and same-block guards, verifying pinned guards keep order and invalid choices fail with CompileError.

import helios_ir
import layout
import std.mem
import tuning

// for (i = 0; i < y; i++) { if (x is an object) CheckShape(UnboxIndex x) } return i. x is loop-invariant and its
// tag test is hoisted; its cage index is valid only on the branch's true side.
ElabBuildUnbox(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 6]
    for k in 0..6 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[5])
    obj := u64(u8(helios_ir.TagKind.Object))
    is_obj := try g.AddImm(b[2], helios_ir.Op.TagTest, helios_ir.Rep.Bit, obj, [e.p0][..])
    _ = try g.SetBranch(b[2], is_obj, b[3], b[4])
    o := try g.Add(b[3], helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [e.p0][..])
    shape_ids: [1]u32 = [7]
    shapes := try g.AddExtra(shape_ids[..])
    cs := try g.AddImm(b[3], helios_ir.Op.CheckShape, helios_ir.Rep.None, shapes, [o][..])
    try g.SetCheckKind(cs, helios_ir.CheckKind.Shape)
    fs := try g.InternFrameState(0, 3, helios_ir.NoFrameState, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, e.p0][..])
    try g.SetFrameState(cs, fs)
    _ = try g.SetJump(b[3], b[4])
    i2 := try g.Add(b[4], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[4], b[1])
    r := try g.Add(b[5], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b[5], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[4], i2)
}

test "L7-05 elaboration: a cage index unboxed behind a check in the loop is not hoisted above it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildUnbox(mut orig)
    try ElabBuildUnbox(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 1 && tree.LoopAt(0).preheader == 0)
    // The invariant tag test is hoisted to the preheader; the index it guards stays on the checked path.
    Assert(ElabTestCount(&g, helios_ir.Op.TagTest, 0) == 1 && ElabTestCount(&g, helios_ir.Op.TagTest, 2) == 0)
    Assert(ElabTestCount(&g, helios_ir.Op.UnboxIndex, 3) == 1 && ElabTestCount(&g, helios_ir.Op.UnboxIndex, 0) == 0)
}

// A test matcher that is wrong about availability, not about values: it rewrites `Copy x` to the first
// `LoadGlobal` leaf other than x, as a rule built from another block's member of a shared class could.
ElabTestForeign(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Copy {
        return
    }
    for k in 0..eg.Count() {
        id := Trunc[u32](k)
        if eg.IsLeaf(id) && eg.Op(id) == helios_ir.Op.LoadGlobal && !eg.Same(id, eg.Arg(n, 0)) {
            _ = try eg.Rewrite(n, id)
            return
        }
    }
}

// b0 branches to b1 (stores Copy(LoadGlobal 0)) or b2 (stores Copy(x)); both join b3. Under `ElabTestForeign` the
// Copy in b2 is chosen as b1's load, which does not dominate b2.
ElabBuildSibling(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    cond := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    _ = try g.SetBranch(b[0], cond, b[1], b[2])
    ld := try g.AddImm(b[1], helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    u := try g.Add(b[1], helios_ir.Op.Copy, helios_ir.Rep.Tagged, [ld][..])
    _ = try g.AddImm(b[1], helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [u][..])
    _ = try g.SetJump(b[1], b[3])
    t := try g.Add(b[2], helios_ir.Op.Copy, helios_ir.Rep.Tagged, [e.p0][..])
    _ = try g.AddImm(b[2], helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [t][..])
    _ = try g.SetJump(b[2], b[3])
    _ = try g.SetReturn(b[3], e.p0)
}

// One block: StoreGlobal(Copy x); y = LoadGlobal 0; StoreGlobal(Copy y), the load made first (a lower id, so its
// leaf exists when the first Copy enters) but placed after the first store. Under `ElabTestForeign` the first Copy
// is chosen as the load, which comes after it.
ElabBuildLater(g: mut helios_ir.Graph): layout.CompileError!void {
    b := try g.AddBlock()
    e := try ElabBuildEntry(g, b)
    ld := try g.AddImm(b, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    u := try g.Add(helios_ir.NoBlock, helios_ir.Op.Copy, helios_ir.Rep.Tagged, [ld][..])
    _ = try g.AddImm(b, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [u][..])
    t := try g.Add(helios_ir.NoBlock, helios_ir.Op.Copy, helios_ir.Rep.Tagged, [e.p0][..])
    first := try g.InsertBefore(ld, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, [t][..])
    try g.SetImm(first, 1)
    _ = try g.SetReturn(b, e.p0)
}

// True when the O2 middle end refuses `g` under `matcher`.
ElabTestRefused(a: &Arena, g: mut helios_ir.Graph, matcher: EgraphMatcher): bool {
    ElabTestPipeline(a, g, matcher, 1 << 20) else { return true }
    return false
}

test "L7-05 elaboration: a chosen skeleton value that does not reach its use fails the compile" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for shape in 0..2 {
        var good := helios_ir.Graph.New(&arena)
        var bad := helios_ir.Graph.New(&arena)
        if shape == 0 {
            try ElabBuildSibling(mut good)
            try ElabBuildSibling(mut bad)
        } else {
            try ElabBuildLater(mut good)
            try ElabBuildLater(mut bad)
        }
        // Without the foreign rewrite the graph elaborates cleanly; with it, the compile fails with an error value
        // rather than a use of a value that does not reach it.
        Assert(!ElabTestRefused(&arena, mut good, EgTestNoRules) && try ElabTestClean(&arena, &good))
        Assert(ElabTestRefused(&arena, mut bad, ElabTestForeign))
    }
}

// for (i = 0; i < y; i++) { CheckTag(Object, x); CheckShape(UnboxIndex(x)) } return i: same block holds both the
// guard and the cage index unbox, so `TagTest` may hoist to the preheader while `UnboxIndex` must stay after `Guard`.
ElabBuildUnboxSameBlock(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    fs := try g.InternFrameState(0, 3, helios_ir.NoFrameState, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, e.p0][..])
    ck_tag := try g.AddImm(b[2], helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Object)), [e.p0][..])
    try g.SetCheckKind(ck_tag, helios_ir.CheckKind.Object)
    try g.SetFrameState(ck_tag, fs)
    o := try g.Add(b[2], helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [e.p0][..])
    shape_ids: [1]u32 = [7]
    shapes := try g.AddExtra(shape_ids[..])
    cs := try g.AddImm(b[2], helios_ir.Op.CheckShape, helios_ir.Rep.None, shapes, [o][..])
    try g.SetCheckKind(cs, helios_ir.CheckKind.Shape)
    try g.SetFrameState(cs, fs)
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[2], b[1])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b[3], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[2], i2)
}

test "L7-05 elaboration: same-block Guard stays before pinned UnboxIndex even when TagTest hoists" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildUnboxSameBlock(mut orig)
    try ElabBuildUnboxSameBlock(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    Assert(ElabTestCount(&g, helios_ir.Op.TagTest, 0) == 1 && ElabTestCount(&g, helios_ir.Op.UnboxIndex, 0) == 0)
    Assert(ElabTestCount(&g, helios_ir.Op.Guard, 2) == 1 && ElabTestCount(&g, helios_ir.Op.UnboxIndex, 2) == 1)
    pos := try helios_ir.ComputePositions(&g, &arena)
    var guard := helios_ir.NoNode
    var unbox := helios_ir.NoNode
    var cs := helios_ir.NoNode
    var n := g.First(2)
    for n != helios_ir.NoNode {
        if g.Op(n) == helios_ir.Op.Guard {
            guard = n
        } else if g.Op(n) == helios_ir.Op.UnboxIndex {
            unbox = n
        } else if g.Op(n) == helios_ir.Op.CheckShape {
            cs = n
        }
        n = g.Next(n)
    }
    Assert(guard != helios_ir.NoNode && unbox != helios_ir.NoNode && cs != helios_ir.NoNode)
    Assert(pos[int(guard)] < pos[int(unbox)] && pos[int(unbox)] < pos[int(cs)])
}

test "L7-05 elaboration: empty graph, unfinished extraction, failed re-step and arena exhaustion fail without panicking" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var empty := helios_ir.Graph.New(&arena)
    var eg_empty := try Egraph.New(&arena, &empty, EgTestNoRules)
    var ext_empty := try Extraction.New(&arena, eg_empty, tuning.OpCostsX64)
    _ = try RunStepped(mut ext_empty, mut empty, 1 << 20)
    var empty_failed := false
    _ = Elaborate.New(&arena, &empty, ext_empty) else { empty_failed = true }
    Assert(empty_failed)

    // Unfinished extraction is refused.
    var g1 := helios_ir.Graph.New(&arena)
    try ElabBuildUnbox(mut g1)
    var split1 := SkelSplit.New(&g1)
    _ = try RunStepped(mut split1, mut g1, 1 << 20)
    var shape1 := try LoopShape.New(&arena, &g1)
    _ = try RunStepped(mut shape1, mut g1, 1 << 20)
    var eg1 := try Egraph.New(&arena, &g1, EgTestNoRules)
    _ = try RunStepped(mut eg1, mut g1, 1 << 20)
    ext1 := try Extraction.New(&arena, eg1, tuning.OpCostsX64)
    var not_done := false
    _ = Elaborate.New(&arena, &g1, ext1) else { not_done = true }
    Assert(not_done)

    // Failing on an unavailable skeleton choice marks the pass failed so a subsequent Step refuses to continue.
    var bad := helios_ir.Graph.New(&arena)
    try ElabBuildSibling(mut bad)
    var split := SkelSplit.New(&bad)
    _ = try RunStepped(mut split, mut bad, 1 << 20)
    var shape := try LoopShape.New(&arena, &bad)
    _ = try RunStepped(mut shape, mut bad, 1 << 20)
    var eg := try Egraph.New(&arena, &bad, ElabTestForeign)
    _ = try RunStepped(mut eg, mut bad, 1 << 20)
    var ext := try Extraction.New(&arena, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut bad, 1 << 20)
    var el := try Elaborate.New(&arena, &bad, ext)
    var first_err := false
    _ = RunStepped(mut el, mut bad, 1) else { first_err = true }
    Assert(first_err)
    var second_err := false
    _ = el.Step(mut bad, 1) else { second_err = true }
    Assert(second_err)

    // Bounded arena OOM returns Limit cleanly (both during New and during Step).
    // One 4 KiB chunk fits `Arena.NewIn`, while `Elaborate.New` on a larger graph overflows it and returns `Limit`.
    var g_oom := helios_ir.Graph.New(&arena)
    b_oom := try g_oom.AddBlock()
    e_oom := try ElabBuildEntry(mut g_oom, b_oom)
    var acc_oom := e_oom.x
    for k in 0..350 {
        c := try g_oom.AddImm(b_oom, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](k)), helios_ir.NoInputs)
        acc_oom = try g_oom.Add(b_oom, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc_oom, c][..])
    }
    _ = try g_oom.SetReturn(b_oom, try g_oom.Add(b_oom, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc_oom][..]))
    var split_oom := SkelSplit.New(&g_oom)
    _ = try RunStepped(mut split_oom, mut g_oom, 1 << 20)
    var eg_oom := try Egraph.New(&arena, &g_oom, EgTestNoRules)
    _ = try RunStepped(mut eg_oom, mut g_oom, 1 << 20)
    var ext_oom := try Extraction.New(&arena, eg_oom, tuning.OpCostsX64)
    _ = try RunStepped(mut ext_oom, mut g_oom, 1 << 20)
    var buf: [4352]u8 = [0; 4352]
    f := mem.Fixed.New(mut buf[..])
    var tiny := try Arena.NewIn(f.Alloc())
    defer tiny.Free()
    var oom := false
    _ = Elaborate.New(&tiny, &g_oom, ext_oom) else err {
        Assert(err.kind == layout.CompileErrorKind.Limit)
        oom = true
    }
    Assert(oom)

    // Pick a pure-chain size whose `Elaborate.New` fits in the single 4 KiB chunk while `Elaborate.Step` overflows it.
    counts: [6]int = [80, 120, 160, 200, 240, 280]
    var step_oom := false
    for n_ops in counts {
        var g2 := helios_ir.Graph.New(&arena)
        b2 := try g2.AddBlock()
        e2 := try ElabBuildEntry(mut g2, b2)
        var acc := e2.x
        for k in 0..n_ops {
            c := try g2.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](k)), helios_ir.NoInputs)
            acc = try g2.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc, c][..])
        }
        rb := try g2.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
        _ = try g2.SetReturn(b2, rb)
        var split2 := SkelSplit.New(&g2)
        _ = try RunStepped(mut split2, mut g2, 1 << 20)
        var shape2 := try LoopShape.New(&arena, &g2)
        _ = try RunStepped(mut shape2, mut g2, 1 << 20)
        var eg2 := try Egraph.New(&arena, &g2, EgTestNoRules)
        _ = try RunStepped(mut eg2, mut g2, 1 << 20)
        var ext2 := try Extraction.New(&arena, eg2, tuning.OpCostsX64)
        _ = try RunStepped(mut ext2, mut g2, 1 << 20)
        var step_buf: [4352]u8 = [0; 4352]
        sf := mem.Fixed.New(mut step_buf[..])
        var s_arena := try Arena.NewIn(sf.Alloc())
        defer s_arena.Free()
        var el2 := Elaborate.New(&s_arena, &g2, ext2) else err {
            Assert(err.kind == layout.CompileErrorKind.Limit)
            continue
        }
        _ = RunStepped(mut el2, mut g2, 1) else err {
            Assert(err.kind == layout.CompileErrorKind.Limit)
            step_oom = true
            var restep := false
            _ = el2.Step(mut g2, 1) else rerr {
                Assert(rerr.kind == layout.CompileErrorKind.Internal)
                restep = true
            }
            Assert(restep)
            break
        }
    }
    Assert(step_oom)
}
