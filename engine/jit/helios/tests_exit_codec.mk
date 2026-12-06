// Why: The exit-descriptor encoder and decoder must round-trip all recipe tags, shared/delta descriptors, lazy results, back-edge polls, save-area layouts, and cyclic rematerialized object tables.
// What: `ExitTest`, `ExitTestBuild`, `ExitTestDecodesTo`, `ExitTestStream`, `ExitGenRecipe`, `ExitGenDecodes`, and 4 `test` blocks covering codec round-trips, register save-area order, malformed streams, and 40 generated multi-frame exits.
// How: Exercises hand-built and pseudo-random multi-frame exits against `ExitTable` decoding, verifying exact recipe tag/index reconstruction and malformed-stream rejection.

import helios_ir
import layout

// A recipe from its fields.
ExitTR(tag: helios_ir.RecipeTag, reg: u8, kind: helios_ir.TagKind, at: i32): helios_ir.Recipe {
    return helios_ir.Recipe(tag: tag, reg: reg, kind: kind, at: at)
}

// A recipe with no operand.
ExitTP(tag: helios_ir.RecipeTag): helios_ir.Recipe {
    return ExitTR(tag, 0, helios_ir.TagKind.Object, 0)
}

// A general-register recipe.
ExitTG(tag: helios_ir.RecipeTag, r: helios_ir.Gpr): helios_ir.Recipe {
    return ExitTR(tag, u8(r), helios_ir.TagKind.Object, 0)
}

// The test function: its graph, machine form, allocation, and the exits' recipes as built.
view struct ExitTest {
    g: helios_ir.Graph
    f: helios_ir.MachFunc
    alloc: helios_ir.MachAlloc
}

// Exit A's recipes (two frames: the outer one 3 registers, the inner one 2), and C's: A's with one inner register
// changed.
ExitTestRecipesA(changed: bool): [13]helios_ir.Recipe {
    callee := ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -3)
    return [
        callee, ExitTP(helios_ir.RecipeTag.Keep), ExitTP(helios_ir.RecipeTag.Undefined), ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.Rbx),
        ExitTR(helios_ir.RecipeTag.SlotI32, 0, helios_ir.TagKind.Object, -4), ExitTP(helios_ir.RecipeTag.Undefined),
        ExitTR(helios_ir.RecipeTag.SlotF64, 0, helios_ir.TagKind.Object, -6),
        callee, helios_ir.Recipe.Constant(0), ExitTP(helios_ir.RecipeTag.Undefined), ExitTP(helios_ir.RecipeTag.True), ExitTG(helios_ir.RecipeTag.RegI32, helios_ir.Gpr.Rcx),
        ExitTR(helios_ir.RecipeTag.Xmm, if changed { 4 } else { 3 }, helios_ir.TagKind.Object, 0),
    ]
}

// Exit D's recipes (the lazy exit: one frame, 3 registers).
ExitTestRecipesD(): [7]helios_ir.Recipe {
    return [
        ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -3), ExitTP(helios_ir.RecipeTag.Keep), ExitTP(helios_ir.RecipeTag.Undefined), ExitTP(helios_ir.RecipeTag.False),
        ExitTP(helios_ir.RecipeTag.Undefined), ExitTG(helios_ir.RecipeTag.RegBit, helios_ir.Gpr.Rsi),
        ExitTG(helios_ir.RecipeTag.RegU32, helios_ir.Gpr.Rdx),
    ]
}

// Exit F's recipes (one frame, 3 registers: an `arguments` object, `Remat` object 0, a bit, a symbol index).
ExitTestRecipesF(): [7]helios_ir.Recipe {
    return [
        ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -3), ExitTP(helios_ir.RecipeTag.Keep), ExitTP(helios_ir.RecipeTag.Undefined), ExitTP(helios_ir.RecipeTag.Arguments),
        helios_ir.Recipe.RematOf(0), ExitTR(helios_ir.RecipeTag.SlotBit, 0, helios_ir.TagKind.Object, -7),
        ExitTR(helios_ir.RecipeTag.SlotU32, 0, helios_ir.TagKind.Object, -8),
    ]
}

// Twelve frame-state values, with a distinct argc header (a test slices the count it needs).
ExitTestValues(p: helios_ir.NodeId, argc: helios_ir.NodeId): [12]helios_ir.NodeId {
    return [p, argc, p, p, p, p, p, p, p, p, p, p]
}

// Builds the test function. Instructions: i0, i1 two `Int32` guards at the inner frame state (A, B: equal
// recipes); i2 a `Shape` guard with its own site (C: A's recipes but one); i3 a call with a lazy exit (D, its
// result in rax); i4 a poll (E: all `Keep`); i5 an `Unreached` exit with two `Remat` objects that name each other
// (F), and an object no recipe reaches; i6 the terminator.
ExitTestBuild(a: &Arena): layout.CompileError!ExitTest from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    inline_argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    vals := ExitTestValues(p, argc)
    inline_vals := ExitTestValues(p, inline_argc)
    var outer := vals
    outer[5] = helios_ir.NoNode
    fs0 := try g.InternFrameState(0, 10, helios_ir.NoFrameState, 2, outer[0..7])
    fs1 := try g.InternFrameState(1, 4, fs0, helios_ir.NoReg, inline_vals[0..6])
    var lazy_vals := vals
    lazy_vals[4] = helios_ir.NoNode
    fs2 := try g.InternFrameState(0, 12, helios_ir.NoFrameState, 1, lazy_vals[0..7])
    fs3 := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, vals[0..6])
    fs4 := try g.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, vals[0..7])
    var nodes: [6]helios_ir.NodeId = [helios_ir.NoNode; 6]
    kinds := [helios_ir.CheckKind.Int32, helios_ir.CheckKind.Int32, helios_ir.CheckKind.Shape]
    for k in 0..3 {
        nodes[k] = try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [p][..])
        try g.SetCheckKind(nodes[k], kinds[k])
        try g.SetFrameState(nodes[k], fs1)
    }
    try g.SetSite(nodes[2], 1, 3)
    nodes[3] = try g.Add(b0, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [p, p][..])
    try g.SetFrameState(nodes[3], fs2)
    nodes[4] = try g.Add(b0, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(nodes[4], fs3)
    x := try g.SetExit(b0, helios_ir.CheckKind.Unreached, fs4)
    nodes[5] = x
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    _ = try f.AddConst(2, helios_ir.Rep.Word64)
    _ = try f.AddConst(5, helios_ir.Rep.Int32)
    v := try f.AddVreg(helios_ir.Rep.Tagged, nodes[3])
    _ = try f.StartBlock(b0)
    // The flags `MachLift` gives each node (a `Poll` is a call-effect node with a frame state: a lazy exit).
    flags := [helios_ir.InstExit, helios_ir.InstExit, helios_ir.InstExit, helios_ir.InstLazyExit | helios_ir.InstCallJs | helios_ir.InstSafepoint, helios_ir.InstLazyExit | helios_ir.InstSafepoint, helios_ir.InstExit | helios_ir.InstTerminator]
    for k in 0..6 {
        i := try f.AddInst(0, 0, flags[k], helios_ir.RegSet.None())
        try f.SetInstNode(i, nodes[k])
        try f.SetInstState(i, g.NodeAt(nodes[k]).frame_state)
        if k == 3 {
            try f.DefFixed(v, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        }
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    b.SetFrameSlots(5)
    try b.SetOperandLoc(&f, 3, 0, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    _ = try b.AddRematObj(100, [helios_ir.Recipe.RematOf(1), helios_ir.Recipe.Constant(1)][..])
    _ = try b.AddRematObj(101, [helios_ir.Recipe.RematOf(0), ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.R12)][..])
    _ = try b.AddRematObj(102, [ExitTP(helios_ir.RecipeTag.Undefined)][..])
    ra := ExitTestRecipesA(false)
    rc := ExitTestRecipesA(true)
    rd := ExitTestRecipesD()
    rf := ExitTestRecipesF()
    keep := [ExitTP(helios_ir.RecipeTag.Keep); 6]
    try b.AddExit(0, fs1, 2, ra[..])
    try b.AddExit(1, fs1, 2, ra[..])
    try b.AddExit(2, fs1, 2, rc[..])
    try b.AddExit(3, fs2, 1, rd[..])
    try b.AddExit(4, fs3, 1, keep[..])
    try b.AddExit(5, fs4, 1, rf[..])
    alloc := try b.Finish(a)
    return ExitTest(g: g, f: f, alloc: alloc)
}

// The decoded frames and recipes of descriptor `d`, flattened: true when they are `frames` (code, offset, pending,
// nregs) and `want`'s recipes, with each `Remat` id mapped through `remap` (allocation id -> descriptor id).
ExitTestDecodesTo(t: &ExitTable, d: &ExitDesc, frames: [][4]u32, want: []helios_ir.Recipe, remap: []u32, seen: mut [19]bool): bool {
    var fc := t.Frames(d)
    var at := 0
    for k in 0..frames.Len() {
        fr := fc.Next() else { return false }
        w := frames[k]
        if fr.code != w[0] || fr.offset != w[1] || fr.pending != w[2] || fr.nregs != w[3] {
            return false
        }
        for {
            r := fc.Recipe() else { break }
            if at >= want.Len() {
                return false
            }
            var x := want[at]
            if x.tag == helios_ir.RecipeTag.Remat {
                x.at = Trunc[i32](remap[int(x.at)])
            }
            if !ExitSameRecipe(r, x) {
                return false
            }
            seen[int(u8(r.tag))] = true
            at += 1
        }
    }
    return fc.Next().IsNone() && at == want.Len()
}

test "L5-13 exits: encode and decode round trip over producible tags, shared and delta descriptors" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    tt := try ExitTestBuild(&arena)
    enc := try ExitEncode(&tt.g, &tt.f, &tt.alloc, &arena)
    t := ExitTable.Open(enc.Bytes()) else {
        Assert(false)
        return
    }
    // Six exits, five descriptors: A and B share one (same frame state, kind and recipes), so one snippet.
    Assert(t.Count() == 5 && enc.Count() == 5)
    Assert(enc.DescriptorOf(0) == enc.DescriptorOf(1) && enc.DescriptorOf(0) != enc.DescriptorOf(2))
    Assert(enc.DescriptorOf(6) == helios_ir.NoMachIndex)
    var seen: [19]bool = [false; 19]
    none_map := [u32(0)]
    // A: the Int32 guard, two frames outermost first.
    two := [[u32(0), 10, 2, 3], [u32(1), 4, helios_ir.NoReg, 2]]
    da := t.Descriptor(int(enc.DescriptorOf(0))) else {
        Assert(false)
        return
    }
    Assert(ExitKindIs(&da, helios_ir.CheckKind.Int32) && da.site.code == 1 && da.site.offset == 4 && da.nframes == 2)
    Assert(!da.has_result && da.nobjects == 0)
    ra := ExitTestRecipesA(false)
    Assert(ExitTestDecodesTo(&t, &da, two[..], ra[..], none_map[..], mut seen))
    // C: the Shape guard at its own site, a delta against A that lists the one differing recipe.
    dci := int(enc.DescriptorOf(2))
    dc := t.Descriptor(dci) else {
        Assert(false)
        return
    }
    Assert(ExitKindIs(&dc, helios_ir.CheckKind.Shape) && dc.site.code == 1 && dc.site.offset == 3)
    off := ExitU32At(enc.Bytes(), 4 + 4 * dci) else {
        Assert(false)
        return
    }
    Assert((enc.Bytes()[int(off)] & ExitFlagBase) != 0)
    rc := ExitTestRecipesA(true)
    Assert(ExitTestDecodesTo(&t, &dc, two[..], rc[..], none_map[..], mut seen))
    // D: the lazy exit, no ledger kind, the result in rax for pending register 1.
    dd := t.Descriptor(int(enc.DescriptorOf(3))) else {
        Assert(false)
        return
    }
    Assert(dd.Kind().IsNone() && dd.kind == ExitNoKind && dd.has_result)
    Assert(ExitSameRecipe(dd.result, ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.Rax)))
    seen[int(u8(dd.result.tag))] = true
    one_d := [[u32(0), 12, 1, 3]]
    rd := ExitTestRecipesD()
    Assert(ExitTestDecodesTo(&t, &dd, one_d[..], rd[..], none_map[..], mut seen))
    // E: the poll's exit records nothing.
    de := t.Descriptor(int(enc.DescriptorOf(4))) else {
        Assert(false)
        return
    }
    keep := [ExitTP(helios_ir.RecipeTag.Keep); 6]
    one_e := [[u32(0), 2, helios_ir.NoReg, 2]]
    Assert(de.kind == ExitNoKind && ExitTestDecodesTo(&t, &de, one_e[..], keep[..], none_map[..], mut seen))
    // F: two objects (the third is unreachable and left out), naming each other.
    df := t.Descriptor(int(enc.DescriptorOf(5))) else {
        Assert(false)
        return
    }
    Assert(ExitKindIs(&df, helios_ir.CheckKind.Unreached) && df.nobjects == 2 && df.nfields == 4)
    one_f := [[u32(0), 20, helios_ir.NoReg, 3]]
    rf := ExitTestRecipesF()
    remap := [u32(0), 1, 2]
    Assert(ExitTestDecodesTo(&t, &df, one_f[..], rf[..], remap[..], mut seen))
    var oc := t.Objects(&df)
    o0 := oc.Next() else {
        Assert(false)
        return
    }
    Assert(o0.shape == 100 && o0.nfields == 2)
    f00 := oc.Field() else {
        Assert(false)
        return
    }
    f01 := oc.Field() else {
        Assert(false)
        return
    }
    Assert(ExitSameRecipe(f00, helios_ir.Recipe.RematOf(1)) && ExitSameRecipe(f01, helios_ir.Recipe.Constant(1)))
    o1 := oc.Next() else {
        Assert(false)
        return
    }
    f10 := oc.Field() else {
        Assert(false)
        return
    }
    f11 := oc.Field() else {
        Assert(false)
        return
    }
    Assert(o1.shape == 101 && ExitSameRecipe(f10, helios_ir.Recipe.RematOf(0)))
    Assert(ExitSameRecipe(f11, ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.R12)))
    Assert(oc.Next().IsNone())
    // The independent decoder corpus covers both index tags until the producer can prove their reference kind.
    for k, s in seen {
        Assert(s == (k != int(u8(helios_ir.RecipeTag.SlotIdx)) && k != int(u8(helios_ir.RecipeTag.RegIdx))))
    }
}

test "L5-13 exits: the save area holds every general register but the pinned ones, then xmm0 to xmm15" (sys: &System) {
    _ = sys
    // Each saved general register has its own word, in ExitSavedGprs's order; the pinned ones have none.
    var used: [28]bool = [false; 28]
    for k, r in ExitSavedGprs {
        w := ExitSaveGprWord(u8(r)) else {
            Assert(false)
            return
        }
        Assert(w == k && !used[w])
        used[w] = true
        Assert(!helios_ir.PinnedRegs().HasGpr(r))
    }
    Assert(ExitSavedGprs.Len() == ExitSaveGprCount)
    for r in [helios_ir.Gpr.Rsp, helios_ir.Gpr.Rbp, helios_ir.Gpr.R14, helios_ir.Gpr.R15] {
        Assert(ExitSaveGprWord(u8(r)).IsNone())
    }
    Assert(ExitSaveGprWord(16).IsNone())
    // The XMM words follow, xmm0 to xmm15, and fill the area exactly.
    for x in 0..16 {
        w := ExitSaveXmmWord(Trunc[u8](x)) else {
            Assert(false)
            return
        }
        Assert(w == ExitSaveGprCount + x && !used[w])
        used[w] = true
    }
    Assert(ExitSaveXmmWord(16).IsNone())
    for u in used {
        Assert(u)
    }
    Assert(ExitSaveAreaBytes == 28 * 8 && ExitSaveAreaBytes % 16 == 0)
    // Every allocatable and scratch register is saved (a recipe can name any of them).
    for r in 0..16 {
        g := Cast[helios_ir.Gpr](Trunc[u8](r))
        if helios_ir.AllocatableRegs().Union(helios_ir.ScratchRegs()).HasGpr(g) {
            Assert(ExitSaveGprWord(Trunc[u8](r)).IsSome())
        }
    }
    // A recipe reads the word of its register.
    Assert(ExitTestWord(ExitTG(helios_ir.RecipeTag.RegIdx, helios_ir.Gpr.R13)) == 11)
    Assert(ExitTestWord(ExitTR(helios_ir.RecipeTag.Xmm, 14, helios_ir.TagKind.Object, 0)) == 26)
    Assert(ExitTestWord(ExitTR(helios_ir.RecipeTag.Xmm, 15, helios_ir.TagKind.Object, 0)) == -1)
    Assert(ExitTestWord(ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.R11)) == -1)
    Assert(ExitSaveWordOf(ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -4)).IsNone())
}

// A stream of the descriptors `descs` (each a run of `body`, given by its start and end).
ExitTestStream(a: &Arena, body: []u8, starts: []int): layout.CompileError![]u8 from a {
    n := starts.Len()
    var out := a.Slice[u8](4 + 4 * n + body.Len()) else { fail layout.CompileError.Internal() }
    ExitPutU32(out, 0, Trunc[u32](n))
    for k, s in starts {
        ExitPutU32(out, 4 + 4 * k, Trunc[u32](4 + 4 * n + s))
    }
    for k, c in body {
        out[4 + 4 * n + k] = c
    }
    return out[..]
}

test "L5-13 exits: the decoder refuses malformed streams" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Too short for the count, or for its offset table.
    Assert(ExitTable.Open([u8(1), 0, 0][..]).IsNone())
    Assert(ExitTable.Open([u8(1), 0, 0, 0][..]).IsNone())
    // d0: a full one-frame descriptor of no registers; d1: a delta on d0; d2: a delta on d1 (a delta base); d3: a
    // delta on itself; d4: a recipe tag past the last; d5: `Reg rsp` (pinned); d6: `Xmm 16`; d7: a `Remat` with no
    // object table.
    full := [u8(0), ExitNoKind, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0]
    n := ExitNoKind
    body := [
        u8(0), n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0,
        1, n, 0, 1, 0, 0, 0, 0, 1, 2, 1,
        1, n, 1, 1, 0, 0, 0, 0, 0,
        1, n, 3, 1, 0, 0, 0, 0, 0,
        0, n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 19,
        0, n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 10, 4,
        0, n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 16, 16,
        0, n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 17, 0,
    ]
    starts := [0, 13, 24, 33, 42, 55, 69, 83]
    bytes := try ExitTestStream(&arena, body[..], starts[..])
    t := ExitTable.Open(bytes) else {
        Assert(false)
        return
    }
    Assert(t.Count() == 8)
    Assert(t.Descriptor(0).IsSome())
    // d1's one differing recipe, at position 2, is `True`; the rest is d0's.
    d1 := t.Descriptor(1) else {
        Assert(false)
        return
    }
    var fc := t.Frames(&d1)
    _ = fc.Next() else {
        Assert(false)
        return
    }
    var tags: [4]u8 = [9; 4]
    for k in 0..4 {
        r := fc.Recipe() else {
            Assert(false)
            return
        }
        tags[k] = u8(r.tag)
    }
    Assert(tags[0] == 0 && tags[1] == 15 && tags[2] == 1 && tags[3] == 0 && fc.Recipe().IsNone())
    for k in 2..8 {
        Assert(t.Descriptor(k).IsNone())
    }
    Assert(t.Descriptor(8).IsNone() && t.Descriptor(-1).IsNone())
    // Every truncation of d0's stream fails to decode d0 (its last byte is the stream's last).
    one := try ExitTestStream(&arena, full[..], [0][..])
    for cut in 0..one.Len() {
        if x := ExitTable.Open(one[0..cut]) {
            Assert(x.Descriptor(0).IsNone())
        }
    }
    whole := ExitTable.Open(one) else {
        Assert(false)
        return
    }
    Assert(whole.Descriptor(0).IsSome())
}

// True when descriptor `d` records ledger kind `k`.
ExitKindIs(d: &ExitDesc, k: helios_ir.CheckKind): bool {
    if x := d.Kind() {
        return x == k
    }
    return false
}

// The save word recipe `r` reads, or -1.
ExitTestWord(r: helios_ir.Recipe): int {
    if w := ExitSaveWordOf(r) {
        return w
    }
    return -1
}

// The generated encoder test's exit count.
const ExitGenCount: int = 40

// Recipe j of generated exit k: exits k % 3 == 0 repeat the pattern, k % 3 == 1 change its last recipe, k % 3 == 2
// change every one (so their delta is not shorter and they become their shape's new base).
ExitGenRecipe(k: int, j: int): helios_ir.Recipe {
    var off := -4 - j
    if k % 3 == 2 || (k % 3 == 1 && j == 9) {
        off = -4 - j - 16 * k
    }
    return ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, Trunc[i32](off))
}

// True when descriptor `d` holds generated exit `x`'s recipes and, for a lazy exit, its result in rax.
ExitGenDecodes(t: &ExitTable, d: &ExitDesc, want: []helios_ir.Recipe, lazy: bool): bool {
    if d.has_result != lazy || (lazy && !ExitSameRecipe(d.result, ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.Rax))) {
        return false
    }
    var fc := t.Frames(d)
    var at := 0
    for {
        _ = fc.Next() else { break }
        for {
            r := fc.Recipe() else { break }
            if at >= want.Len() || !ExitSameRecipe(r, want[at]) {
                return false
            }
            at += 1
        }
    }
    return at == want.Len()
}

test "L5-13 exits: forty generated exits over two frame shapes decode to their own recipes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    inline_argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    vals := ExitTestValues(p, argc)
    inline_vals := ExitTestValues(p, inline_argc)
    // Shape one: one frame of 6 registers (10 recipes); shape two: an outer frame of 1 and an inner of 5 (5 + 9). A
    // guard's innermost frame has no pending register; a lazy exit's names its call's destination.
    one := try g.InternFrameState(0, 7, helios_ir.NoFrameState, helios_ir.NoReg, vals[0..10])
    var lazy_vals := vals
    lazy_vals[4] = helios_ir.NoNode
    one_lazy := try g.InternFrameState(0, 7, helios_ir.NoFrameState, 1, lazy_vals[0..10])
    outer := try g.InternFrameState(0, 9, helios_ir.NoFrameState, 1, lazy_vals[0..5])
    inner := try g.InternFrameState(1, 2, outer, helios_ir.NoReg, inline_vals[0..9])
    var inl_lazy_vals := inline_vals
    inl_lazy_vals[6] = helios_ir.NoNode
    inner_lazy := try g.InternFrameState(1, 2, outer, 3, inl_lazy_vals[0..9])
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    _ = try f.AddConst(2, helios_ir.Rep.Word64)
    _ = try f.StartBlock(b0)
    var lazy: [40]bool = [false; 40]
    var states: [40]helios_ir.FrameStateId = [helios_ir.NoFrameState; 40]
    for k in 0..ExitGenCount {
        lazy[k] = k % 5 == 4
        states[k] = if k % 2 == 0 { if lazy[k] { one_lazy } else { one } } else { if lazy[k] { inner_lazy } else { inner } }
        fs := states[k]
        n := try g.Add(b0, if lazy[k] { helios_ir.Op.CallJs } else { helios_ir.Op.Guard }, helios_ir.Rep.Tagged, [p][..])
        try g.SetFrameState(n, fs)
        try g.SetCheckKind(n, helios_ir.CheckKind.Bounds)
        flags := if lazy[k] { helios_ir.InstLazyExit } else { helios_ir.InstExit }
        i := try f.AddInst(0, 0, flags | if k == ExitGenCount - 1 { helios_ir.InstTerminator } else { 0 }, helios_ir.RegSet.None())
        try f.SetInstNode(i, n)
        try f.SetInstState(i, fs)
        if lazy[k] {
            try f.DefFixed(try f.AddVreg(helios_ir.Rep.Tagged, n), helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        }
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    b.SetFrameSlots(640)
    var recipes: [40][14]helios_ir.Recipe = [[ExitTP(helios_ir.RecipeTag.Undefined); 14]; 40]
    for k in 0..ExitGenCount {
        i := Trunc[u32](k)
        if lazy[k] {
            try b.SetOperandLoc(&f, i, 0, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        }
        n := if k % 2 == 0 { 10 } else { 14 }
        for j in 0..n {
            if (j == 4 && (k % 2 != 0 || lazy[k])) || (j == 11 && lazy[k] && k % 2 != 0) {
                recipes[k][j] = ExitTP(helios_ir.RecipeTag.Undefined)
            } else {
                recipes[k][j] = if j == helios_ir.FsArgc { ExitTP(helios_ir.RecipeTag.Keep) } else if k % 2 != 0 && j == 5 + helios_ir.FsArgc { helios_ir.Recipe.Constant(0) } else { ExitGenRecipe(k, j) }
            }
        }
        try b.AddExit(i, states[k], if k % 2 == 0 { 1 } else { 2 }, recipes[k][0..n])
    }
    alloc := try b.Finish(a)
    enc := try ExitEncode(&g, &f, &alloc, a)
    t := ExitTable.Open(enc.Bytes()) else {
        Assert(false)
        return
    }
    // Equal exits share (more than eight descriptors, so the table grew), and deltas, full rebases and a lazy delta
    // all occur.
    Assert(t.Count() > 8 && t.Count() < ExitGenCount)
    var deltas := 0
    var lazy_deltas := 0
    var fulls := 0
    for k in 0..ExitGenCount {
        di := int(enc.DescriptorOf(Trunc[u32](k)))
        d := t.Descriptor(di) else {
            Assert(false)
            return
        }
        n := if k % 2 == 0 { 10 } else { 14 }
        Assert(ExitGenDecodes(&t, &d, recipes[k][0..n], lazy[k]))
        off := ExitU32At(enc.Bytes(), 4 + 4 * di) else {
            Assert(false)
            return
        }
        flags := enc.Bytes()[int(off)]
        if (flags & ExitFlagBase) != 0 {
            deltas += 1
            if (flags & ExitFlagResult) != 0 {
                lazy_deltas += 1
            }
        } else {
            fulls += 1
        }
    }
    Assert(deltas > 0 && lazy_deltas > 0 && fulls > 2)
}
