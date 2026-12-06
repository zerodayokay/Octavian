// Why: The exit encoder must share descriptors only when full exit bytes match, reject unencodable recipes or lost results at compile time, and handle cyclic `Remat` object graphs.
// What: `ExitPairSeed`, `ExitPairBuild`, `ExitPairCount`, `ExitPairSite`, `ExitSelfRemat`, `ExitWideRoundTrip`, and 4 `test` blocks covering byte-exact sharing, refusal cases, cyclic `Remat` object round-trips, and wide field encoding.
// How: Compiles minimal graphs differing only by site, check kind, or result liveness to verify strict sharing keys, compile-error refusals, and worst-case wide-field varint runs.

import helios_ir
import layout

// What the second exit of `ExitPairBuild` differs in.
enum ExitPairSeed {
    // Nothing: both guards are Int32 guards at the frame state's site.
    Same
    // Its kind: a Shape guard.
    Kind
    // Its site: its own (code 0, offset 2), as a hoisted check has.
    Site
    // Its frame state names a pending register, though it is an eager guard.
    EagerPending
    // It is a lazy exit (a call) whose frame state names a pending register, but the call defines nothing.
    LazyNoDef
    // The control of `LazyNoDef`: the call defines its result in rax.
    LazyDef
    // Its last recipe reads `[rbp-16]`, the raw Lumen-frame offset.
    SlotLumen
    // Its last recipe is `Remat` of an object whose field is `Arguments`.
    FieldArguments
    PendingThis
    PendingPast
    SlotIncoming
    WordInValue
    UnknownIndex
    ArgcConst
    ArgcWrongConst
    ArgcLarge
    ArgcTagged
    ConstMissing
    ConstWrongRep
    ConstSentinel
    UnprovedIndexRecipe
    PendingRecipe
    SlotPastFrame
    MixedKeep
}

// Two exits at one frame state (one frame, one register) with equal recipes but for `seed`; the encoding.
ExitPairBuild(a: &Arena, seed: ExitPairSeed): layout.CompileError!ExitEncoding from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    bits: u64 = if seed == ExitPairSeed.ArgcLarge { 0x1000_0000 } else { 0x0FFF_FFFF }
    argc_const := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, bits, helios_ir.NoInputs)
    index := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
    argc_val := match seed {
        .ArgcTagged { p }
        .ArgcConst | .ArgcWrongConst | .ArgcLarge { argc_const }
        _ { argc }
    }
    v := match seed {
        .WordInValue { argc_const }
        .UnknownIndex { index }
        _ { p }
    }
    vals := [p, argc_val, p, p, v]
    fs := try g.InternFrameState(0, 6, helios_ir.NoFrameState, helios_ir.NoReg, vals[..])
    pending: u32 = if seed == ExitPairSeed.PendingThis { 0 } else if seed == ExitPairSeed.PendingPast { 2 } else { 1 }
    pending_vals := [p, argc_val, p, p, helios_ir.NoNode]
    fs_pending := try g.InternFrameState(0, 6, helios_ir.NoFrameState, pending, pending_vals[..])
    lazy := seed == ExitPairSeed.LazyNoDef || seed == ExitPairSeed.LazyDef || seed == ExitPairSeed.PendingThis || seed == ExitPairSeed.PendingPast || seed == ExitPairSeed.PendingRecipe
    g0 := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [p][..])
    try g.SetCheckKind(g0, helios_ir.CheckKind.Int32)
    try g.SetFrameState(g0, fs)
    g1 := try g.Add(b0, if lazy { helios_ir.Op.CallJs } else { helios_ir.Op.Guard }, if lazy { helios_ir.Rep.Tagged } else { helios_ir.Rep.None }, [p][..])
    try g.SetCheckKind(g1, if seed == ExitPairSeed.Kind { helios_ir.CheckKind.Shape } else { helios_ir.CheckKind.Int32 })
    fs1 := if seed == ExitPairSeed.EagerPending || lazy { fs_pending } else { fs }
    try g.SetFrameState(g1, fs1)
    if seed == ExitPairSeed.Site {
        try g.SetSite(g1, 0, 2)
    }
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    _ = try f.AddConst(if seed == ExitPairSeed.ArgcWrongConst { bits - 1 } else { bits }, helios_ir.Rep.Word64)
    _ = try f.AddConst(0xFFFF_FFFF_FFFF_FFFF, helios_ir.Rep.Tagged)
    _ = try f.AddConst(7, helios_ir.Rep.Int32)
    _ = try f.StartBlock(b0)
    i0 := try f.AddInst(0, 0, helios_ir.InstExit, helios_ir.RegSet.None())
    try f.SetInstNode(i0, g0)
    try f.SetInstState(i0, fs)
    i1 := try f.AddInst(0, 0, (if lazy { helios_ir.InstLazyExit } else { helios_ir.InstExit }) | helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.SetInstNode(i1, g1)
    try f.SetInstState(i1, fs1)
    if lazy && seed != ExitPairSeed.LazyNoDef {
        try f.DefFixed(try f.AddVreg(helios_ir.Rep.Tagged, g1), helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    if lazy && seed != ExitPairSeed.LazyNoDef {
        try b.SetOperandLoc(&f, i1, 0, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    }
    _ = try b.AddRematObj(30, [ExitTP(helios_ir.RecipeTag.Arguments)][..])
    var rs := [ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -3), ExitTP(helios_ir.RecipeTag.Keep), ExitTP(helios_ir.RecipeTag.Undefined), ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -5), ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.Rbx)]
    b.SetFrameSlots(2)
    var rs1 := rs
    if argc_val == argc_const {
        rs[helios_ir.FsArgc] = helios_ir.Recipe.Constant(0)
        rs1[helios_ir.FsArgc] = rs[helios_ir.FsArgc]
    }
    if seed == ExitPairSeed.SlotLumen {
        rs1[4] = ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, helios_ir.SlotLumenFrame)
    } else if seed == ExitPairSeed.SlotIncoming {
        rs1[4] = ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, 2)
    } else if seed == ExitPairSeed.FieldArguments {
        rs1[4] = helios_ir.Recipe.RematOf(0)
    } else if seed == ExitPairSeed.ConstMissing || seed == ExitPairSeed.ConstSentinel || seed == ExitPairSeed.ConstWrongRep {
        rs1[4] = helios_ir.Recipe.Constant(if seed == ExitPairSeed.ConstMissing { 99 } else if seed == ExitPairSeed.ConstSentinel { 1 } else { 2 })
    } else if seed == ExitPairSeed.UnprovedIndexRecipe {
        rs1[4] = ExitTR(helios_ir.RecipeTag.RegIdx, u8(helios_ir.Gpr.Rbx), helios_ir.TagKind.Object, 0)
    } else if seed == ExitPairSeed.SlotPastFrame {
        rs1[4] = ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -6)
    } else if seed == ExitPairSeed.MixedKeep {
        rs1[4] = ExitTP(helios_ir.RecipeTag.Keep)
    } else if lazy && seed != ExitPairSeed.PendingRecipe {
        rs1[4] = ExitTP(helios_ir.RecipeTag.Undefined)
    }
    try b.AddExit(i0, fs, 1, rs[..])
    try b.AddExit(i1, fs1, 1, rs1[..])
    alloc := try b.Finish(a)
    return try ExitEncode(&g, &f, &alloc, a)
}

// The descriptor count of `seed`'s pair, or -1 when the encoder refused it.
ExitPairCount(a: &Arena, seed: ExitPairSeed): int {
    enc := ExitPairBuild(a, seed) else { return -1 }
    return enc.Count()
}

// The ledger site of the second exit of `seed`'s pair, decoded, or (99, 99) when anything fails.
ExitPairSite(a: &Arena, seed: ExitPairSeed): helios_ir.Site {
    bad := helios_ir.Site(code: 99, offset: 99)
    enc := ExitPairBuild(a, seed) else { return bad }
    t := ExitTable.Open(enc.Bytes()) else { return bad }
    d := t.Descriptor(int(enc.DescriptorOf(1))) else { return bad }
    return d.site
}

test "L5-13 exits: a descriptor is shared only when its full bytes are equal (not across kinds or sites)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Equal guards share one descriptor, so one snippet.
    Assert(ExitPairCount(a, ExitPairSeed.Same) == 1)
    // The same frame state and recipes, but another kind, or another site (a hoisted check's): two descriptors, each
    // recording its own (ledgers are keyed per site and kind).
    Assert(ExitPairCount(a, ExitPairSeed.Kind) == 2)
    Assert(ExitPairCount(a, ExitPairSeed.Site) == 2)
    s := ExitPairSite(a, ExitPairSeed.Site)
    Assert(s.code == 0 && s.offset == 2)
    t := ExitPairSite(a, ExitPairSeed.Same)
    Assert(t.code == 0 && t.offset == 6)
}

test "L5-13 exits: an exit whose result would be lost, or a recipe the decoder refuses, fails the compile" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // An eager guard cannot deliver a call result to its frame's pending register, and a lazy exit with no def has
    // none to deliver: the destination register would be `undefined` in the resumed frame.
    Assert(ExitPairCount(a, ExitPairSeed.EagerPending) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.LazyNoDef) == -1)
    // The same lazy exit with its def encodes: a lazy exit and a guard, two descriptors.
    Assert(ExitPairCount(a, ExitPairSeed.LazyDef) == 2)
    Assert(ExitPairCount(a, ExitPairSeed.PendingThis) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.PendingPast) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ArgcConst) == 1)
    Assert(ExitPairCount(a, ExitPairSeed.ArgcWrongConst) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ArgcLarge) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ArgcTagged) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.WordInValue) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.UnknownIndex) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.SlotIncoming) == -1)
    // `[rbp-16]` holds no value; an object field has no frame to take `arguments` from.
    Assert(ExitPairCount(a, ExitPairSeed.SlotLumen) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.FieldArguments) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ConstMissing) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ConstSentinel) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.ConstWrongRep) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.UnprovedIndexRecipe) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.PendingRecipe) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.SlotPastFrame) == -1)
    Assert(ExitPairCount(a, ExitPairSeed.MixedKeep) == -1)
}

// One `Unreached` exit whose register 0 is object 0; object 0's fields are itself and object 1, object 1's object 0
// and itself (all objects allocated first, then linked). The decoded object table, flattened: shape, field count,
// then each field's `Remat` id (or 99 for another recipe).
ExitSelfRemat(a: &Arena): layout.CompileError![8]u32 {
    var out: [8]u32 = [99; 8]
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 3, helios_ir.NoFrameState, helios_ir.NoReg, [p, argc, p, p, p][..])
    x := try g.SetExit(b0, helios_ir.CheckKind.Unreached, fs)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    _ = try f.StartBlock(b0)
    i := try f.AddInst(0, 0, helios_ir.InstExit | helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.SetInstNode(i, x)
    try f.SetInstState(i, fs)
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    _ = try b.AddRematObj(50, [helios_ir.Recipe.RematOf(0), helios_ir.Recipe.RematOf(1)][..])
    _ = try b.AddRematObj(51, [helios_ir.Recipe.RematOf(0), helios_ir.Recipe.RematOf(1)][..])
    var rs := [ExitTR(helios_ir.RecipeTag.Slot, 0, helios_ir.TagKind.Object, -3), ExitTP(helios_ir.RecipeTag.Keep), ExitTP(helios_ir.RecipeTag.Undefined), ExitTP(helios_ir.RecipeTag.Undefined), helios_ir.Recipe.RematOf(0)]
    try b.AddExit(i, fs, 1, rs[..])
    alloc := try b.Finish(a)
    enc := try ExitEncode(&g, &f, &alloc, a)
    t := ExitTable.Open(enc.Bytes()) else { return out }
    d := t.Descriptor(0) else { return out }
    var oc := t.Objects(&d)
    var at := 0
    for {
        o := oc.Next() else { break }
        if at + 4 > 8 {
            return out
        }
        out[at] = o.shape
        out[at + 1] = o.nfields
        at += 2
        for {
            r := oc.Field() else { break }
            if at < 8 && r.tag == helios_ir.RecipeTag.Remat {
                out[at] = Trunc[u32](r.at)
            }
            at += 1
        }
    }
    return out
}

test "L5-13 exits: Remat objects that name themselves and each other round-trip" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    got := try ExitSelfRemat(&arena)
    want := [u32(50), 2, 0, 1, 51, 2, 0, 1]
    for k in 0..8 {
        Assert(got[k] == want[k])
    }
}

// Three guards at one frame state whose code record and offset are near 2^32 (one frame, four registers), each at
// its own site near 2^32: A with the widest recipes (slots at the most negative `i32`, `Const` 2^31 - 1, a cage index
// of each width) and a `Remat` object of shape 2^32 - 1; B plain; C with every recipe differing from B's, so the
// delta the encoder computes for it holds all eight. True when each decodes to its own site, frame and recipes, and
// A's object to its shape and fields: the writer's worst-case runs (exit_format.mk) hold the widest fields.
ExitWideRoundTrip(a: &Arena): layout.CompileError!bool {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    big: u32 = 0xFFFF_FFF0
    fs := try g.InternFrameState(big, big + 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, argc, p, p, p, p, p, p][..])
    kinds := [helios_ir.CheckKind.Int32, helios_ir.CheckKind.Shape, helios_ir.CheckKind.Shape]
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    top := helios_ir.Recipe.Constant(try f.AddConst(0, helios_ir.Rep.Tagged))
    _ = try f.StartBlock(b0)
    for k in 0..3 {
        n := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [p][..])
        try g.SetCheckKind(n, kinds[k])
        try g.SetFrameState(n, fs)
        try g.SetSite(n, 0xFFFF_FFFE, 0xFFFF_FFFD - Trunc[u32](k))
        i := try f.AddInst(0, 0, helios_ir.InstExit | (if k == 2 { helios_ir.InstTerminator } else { 0 }), helios_ir.RegSet.None())
        try f.SetInstNode(i, n)
        try f.SetInstState(i, fs)
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    lo := Trunc[i32](u32(0x8000_0000))
    o := helios_ir.TagKind.Object
    b.SetFrameSlots(0x7FFF_FFFD)
    keep := ExitTP(helios_ir.RecipeTag.Keep)
    _ = try b.AddRematObj(0xFFFF_FFFF, [ExitTR(helios_ir.RecipeTag.SlotI32, 0, o, lo), top, helios_ir.Recipe.RematOf(0)][..])
    ra := [ExitTR(helios_ir.RecipeTag.Slot, 0, o, -3), keep, top, ExitTR(helios_ir.RecipeTag.Slot, 0, o, lo), ExitTR(helios_ir.RecipeTag.SlotU32, 0, o, lo), ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.R13), ExitTR(helios_ir.RecipeTag.Xmm, 14, o, 0), helios_ir.Recipe.RematOf(0)]
    rb := [ExitTR(helios_ir.RecipeTag.Slot, 0, o, -3), keep, ExitTP(helios_ir.RecipeTag.Undefined), ExitTR(helios_ir.RecipeTag.Slot, 0, o, -4), ExitTR(helios_ir.RecipeTag.Slot, 0, o, -5), ExitTR(helios_ir.RecipeTag.Slot, 0, o, -6), ExitTR(helios_ir.RecipeTag.Slot, 0, o, -7), ExitTR(helios_ir.RecipeTag.Slot, 0, o, -8)]
    rc := [ExitTR(helios_ir.RecipeTag.Slot, 0, o, lo), keep, ExitTP(helios_ir.RecipeTag.True), ExitTR(helios_ir.RecipeTag.SlotBit, 0, o, lo), ExitTG(helios_ir.RecipeTag.Reg, helios_ir.Gpr.R12), ExitTR(helios_ir.RecipeTag.Xmm, 14, o, 0), ExitTG(helios_ir.RecipeTag.RegU32, helios_ir.Gpr.R10), ExitTR(helios_ir.RecipeTag.SlotF64, 0, o, lo)]
    try b.AddExit(0, fs, 1, ra[..])
    try b.AddExit(1, fs, 1, rb[..])
    try b.AddExit(2, fs, 1, rc[..])
    alloc := try b.Finish(a)
    enc := try ExitEncode(&g, &f, &alloc, a)
    t := ExitTable.Open(enc.Bytes()) else { return false }
    frame := [[big, big + 1, helios_ir.NoReg, 4]]
    ids := [u32(0)]
    var seen: [19]bool = [false; 19]
    for k in 0..3 {
        d := t.Descriptor(int(enc.DescriptorOf(Trunc[u32](k)))) else { return false }
        if d.site.code != 0xFFFF_FFFE || d.site.offset != 0xFFFF_FFFD - Trunc[u32](k) {
            return false
        }
        want := if k == 0 { ra[..] } else if k == 1 { rb[..] } else { rc[..] }
        if !ExitTestDecodesTo(&t, &d, frame[..], want, ids[..], mut seen) {
            return false
        }
    }
    da := t.Descriptor(int(enc.DescriptorOf(0))) else { return false }
    var oc := t.Objects(&da)
    obj := oc.Next() else { return false }
    f0 := oc.Field() else { return false }
    f1 := oc.Field() else { return false }
    f2 := oc.Field() else { return false }
    return obj.shape == 0xFFFF_FFFF && obj.nfields == 3 && ExitSameRecipe(f0, ExitTR(helios_ir.RecipeTag.SlotI32, 0, o, lo)) && ExitSameRecipe(f1, top) && ExitSameRecipe(f2, helios_ir.Recipe.RematOf(0)) && oc.Next().IsNone()
}

test "L5-13 exits: the widest fields round-trip (the writer's worst-case runs hold them)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(try ExitWideRoundTrip(&arena))
}
