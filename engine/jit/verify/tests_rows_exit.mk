// Why: exit recipe, post-call sentinel/TERM, and assumption-breaking rows must catch every seeded violation.
//
// What: 3 unit tests covering CheckRecipeForms, CheckPostCall, and CheckAssume.
//
// How: constructs clean exit, call-edge, and assumption-breaking graphs, then seeds missing/wrong recipes,
// frame-state mismatches, misplaced stores/effects, missing lazy exits, and non-call flags.

import helios_ir
import layout
import oct_heap.word

// Which violation the recipe-form test seeds.
enum ExitRecipeSeed {
    None
    // No recipes for the exit.
    Missing
    // One recipe too few.
    Short
    // A dead register's recipe is `True`.
    DeadNotUndefined
    // The int32 register holds an `Addr` value.
    AddrValue
    // The int32 in rcx is read as a tagged word (`Reg`).
    WrongTag
    // The int32 is read from rdx, not rcx.
    WrongPlace
    // A `Remat` recipe for a value that is no `RematObject`.
    RematOfPlain
    // The int32 in rcx is recorded as the constant `true` (a wrong value in the resumed frame).
    ConstForLive
    // A tagged constant `null` is recorded as `true`.
    TaggedConstWrong
    // The constant register is recorded as another constant-table entry.
    ConstWrong
    ConstWrongType
    ConstWrongBits
    // One recipe is `Keep` in an exit that rewrites the others.
    KeepMixed
    // Every recipe is `Keep` despite an inlined frame.
    AllKeep
    RawWord
    UnknownIndex
    WrongArgc
    // The scalar-replaced object is read from a slot instead of rematerialized.
    RematFromSlot
    // The `Remat` object has another shape than the node's.
    RematWrongShape
    // The recipes are for another frame state than the instruction's.
    StateMismatch
    // The terminator, which cannot exit, has recipes too.
    UnflaggedExit
}

// The recipe-form test: an exit with two frames. Outer (code 0, offset 1, pending 1): the four header values, all
// the parameter `p` in slot -4, and r0 the constant 7 (constant-table entry 0). Inner (code 1, offset 3): the header
// values `p`, then r0 an int32 in rcx, r1 a double in xmm2, r2 dead, r3 a scalar-replaced object (`Remat` 0).
ExitRecipeBuild(a: &Arena, seed: ExitRecipeSeed): layout.CompileError!?RecipeFinding {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    inline_argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    seven := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    var i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    if seed == ExitRecipeSeed.AddrValue {
        x := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
        i = try g.Add(b0, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, [x][..])
    }
    if seed == ExitRecipeSeed.RawWord {
        i = inline_argc
    } else if seed == ExitRecipeSeed.UnknownIndex {
        i = try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
    } else if seed == ExitRecipeSeed.TaggedConstWrong {
        i = try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Null, helios_ir.NoInputs)
    }
    d := try g.Add(b0, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [p][..])
    ro := try g.AddImm(b0, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 9, [p][..])
    outer := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p, argc, p, p, seven][..])
    inner := try g.InternFrameState(1, 3, outer, helios_ir.NoReg, [p, inline_argc, p, p, i, d, helios_ir.NoNode, if seed == ExitRecipeSeed.RematOfPlain { p } else { ro }][..])
    c := try g.Add(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, [p][..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Int32)
    try g.SetFrameState(guard, inner)
    _ = try g.SetReturn(b0, p)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    vp := try f.AddVreg(helios_ir.Rep.Tagged, p)
    vk := try f.AddVreg(helios_ir.Rep.Int32, seven)
    try f.SetVregConst(vk, try f.AddConst(if seed == ExitRecipeSeed.ConstWrongBits { 8 } else { 7 }, if seed == ExitRecipeSeed.ConstWrongType { helios_ir.Rep.Uint32 } else { helios_ir.Rep.Int32 }))
    va := try f.AddVreg(helios_ir.Rep.Word64, argc)
    vc := try f.AddVreg(helios_ir.Rep.Word64, inline_argc)
    try f.SetVregConst(vc, try f.AddConst(2, helios_ir.Rep.Word64))
    vi := try f.AddVreg(g.RepOf(i), i)
    vd := try f.AddVreg(helios_ir.Rep.Float64, d)
    vr := try f.AddVreg(helios_ir.Rep.Tagged, if seed == ExitRecipeSeed.RematOfPlain { p } else { ro })
    _ = try f.StartBlock(b0)
    gi := try f.AddInst(1, 0, helios_ir.InstExit, helios_ir.RegSet.None())
    try f.SetInstNode(gi, guard)
    try f.SetInstState(gi, if seed == ExitRecipeSeed.StateMismatch { outer } else { inner })
    // The exit operands, innermost frame first, dead entries skipped.
    uses := [vp, vc, vp, vp, vi, vd, vr, vp, va, vp, vp, vk]
    for v in uses {
        try f.Use(v, helios_ir.Constraint.Any)
    }
    ti := try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    s4 := helios_ir.Location.InSlot(-4)
    locs := [s4, helios_ir.Location.OfConst(1), s4, s4, helios_ir.Location.InGpr(helios_ir.Gpr.Rcx), helios_ir.Location.InXmm(2), helios_ir.Location.None(), s4, s4, s4, s4, helios_ir.Location.OfConst(0)]
    for k, l in locs {
        try b.SetOperandLoc(&f, gi, k, l)
    }
    _ = try b.AddRematObj(if seed == ExitRecipeSeed.RematWrongShape { 8 } else { 9 }, [ExitRecipeSlot()][..])
    var recipes := ExitRecipeList(seed)
    n := if seed == ExitRecipeSeed.Short { 12 } else { 13 }
    if seed != ExitRecipeSeed.Missing {
        try b.AddExit(gi, inner, 2, recipes[0..n])
    }
    if seed == ExitRecipeSeed.UnflaggedExit {
        try b.AddExit(ti, inner, 2, recipes[..])
    }
    alloc := try b.Finish(a)
    return try CheckRecipeForms(&g, &f, &alloc, a)
}

// The tagged word in slot -4.
ExitRecipeSlot(): helios_ir.Recipe {
    return helios_ir.Recipe(tag: helios_ir.RecipeTag.Slot, reg: 0, kind: helios_ir.TagKind.Object, at: -4)
}

// The recipe-form test's thirteen recipes, outermost frame first, with `seed`'s violation.
ExitRecipeList(seed: ExitRecipeSeed): [13]helios_ir.Recipe {
    o := helios_ir.TagKind.Object
    slot := ExitRecipeSlot()
    keep := helios_ir.Recipe(tag: helios_ir.RecipeTag.Keep, reg: 0, kind: o, at: 0)
    if seed == ExitRecipeSeed.AllKeep {
        return [keep; 13]
    }
    ri := match seed {
        .WrongTag { helios_ir.Recipe(tag: helios_ir.RecipeTag.Reg, reg: u8(helios_ir.Gpr.Rcx), kind: o, at: 0) }
        .WrongPlace { helios_ir.Recipe(tag: helios_ir.RecipeTag.RegI32, reg: u8(helios_ir.Gpr.Rdx), kind: o, at: 0) }
        .ConstForLive | .TaggedConstWrong { helios_ir.Recipe(tag: helios_ir.RecipeTag.True, reg: 0, kind: o, at: 0) }
        .KeepMixed { keep }
        _ { helios_ir.Recipe(tag: helios_ir.RecipeTag.RegI32, reg: u8(helios_ir.Gpr.Rcx), kind: o, at: 0) }
    }
    dead := helios_ir.Recipe(tag: if seed == ExitRecipeSeed.DeadNotUndefined { helios_ir.RecipeTag.True } else { helios_ir.RecipeTag.Undefined }, reg: 0, kind: o, at: 0)
    xmm := helios_ir.Recipe(tag: helios_ir.RecipeTag.Xmm, reg: 2, kind: o, at: 0)
    konst := helios_ir.Recipe.Constant(if seed == ExitRecipeSeed.ConstWrong { 1 } else { 0 })
    remat := if seed == ExitRecipeSeed.RematFromSlot { slot } else { helios_ir.Recipe.RematOf(0) }
    argc := helios_ir.Recipe.Constant(if seed == ExitRecipeSeed.WrongArgc { 0 } else { 1 })
    return [slot, keep, slot, slot, konst, slot, argc, slot, slot, ri, xmm, dead, remat]
}

// True when `seed`'s finding is `row` at recipe `k`.
ExitRecipeIs(a: &Arena, seed: ExitRecipeSeed, row: RecipeRow, k: u32): layout.CompileError!bool {
    got := try ExitRecipeBuild(a, seed)
    x := got else { return false }
    return x.row == row && x.inst == 0 && x.recipe == k
}

test "L5-13 recipe-form row (CT4.1, J42): a clean exit passes; each seeded violation is caught" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try ExitRecipeBuild(&arena, ExitRecipeSeed.None)).IsNone())
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.Missing, RecipeRow.Missing, 0))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.Short, RecipeRow.Shape, 0))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.DeadNotUndefined, RecipeRow.Dead, 11))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.AddrValue, RecipeRow.Form, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.WrongTag, RecipeRow.Mismatch, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.WrongPlace, RecipeRow.Location, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.RematOfPlain, RecipeRow.Mismatch, 12))
    // A recipe that rebuilds another value than the frame state's.
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.ConstForLive, RecipeRow.Mismatch, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.TaggedConstWrong, RecipeRow.Mismatch, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.ConstWrong, RecipeRow.Mismatch, 4))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.ConstWrongType, RecipeRow.Mismatch, 4))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.ConstWrongBits, RecipeRow.Mismatch, 4))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.KeepMixed, RecipeRow.Mismatch, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.AllKeep, RecipeRow.Mismatch, 6))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.RawWord, RecipeRow.Form, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.UnknownIndex, RecipeRow.Form, 9))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.WrongArgc, RecipeRow.Mismatch, 6))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.RematFromSlot, RecipeRow.Mismatch, 12))
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.RematWrongShape, RecipeRow.Mismatch, 12))
    // Recipes for another frame state than the instruction's, or for an instruction that cannot exit.
    Assert(try ExitRecipeIs(&arena, ExitRecipeSeed.StateMismatch, RecipeRow.Shape, 0))
    unflagged := try ExitRecipeBuild(&arena, ExitRecipeSeed.UnflaggedExit)
    u := unflagged else {
        Assert(false)
        return
    }
    Assert(u.row == RecipeRow.Shape && u.inst == 1)
}

// Which violation the post-call test seeds.
enum ExitCallSeed {
    None
    // A store follows the call in its block.
    StoreAfter
    // The block branches on a sentinel test of another value.
    TestsOther
    // The sentinel edge's TERM test leads to `ReturnSentinel(EXC)`.
    TermToExc
    // The call has no frame state.
    NoState
    // The TERM edge reaches its `ReturnSentinel` through an empty `Jump` block (a dedicated loop exit): valid.
    TermViaJump
    // The TERM edge goes through a block that does something before its `Jump`.
    TermViaWork
    // The sentinel edge's block stores before it tests TERM.
    EffectBeforeTerm
    EffectOnTerm
    BadPending
    NonScriptNoState
}

// b0: p = Param; c = CallJs(p, p) (may throw, may collect, may run script; its lazy exit's frame state);
// s = TagTest(c, Sentinel); Branch s -> b1, b2. b1: t = TagTest(c, Term); Branch t -> b3, b4. b3: ReturnSentinel
// TERM. b4: ReturnSentinel EXC. b2: Return c.
ExitCallBuild(g: mut helios_ir.Graph, seed: ExitCallSeed): layout.CompileError!helios_ir.NodeId {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.Add(b0, if seed == ExitCallSeed.NonScriptNoState { helios_ir.Op.CallRuntime } else { helios_ir.Op.CallJs }, helios_ir.Rep.Tagged, [p, p][..])
    try g.SetFlags(c, helios_ir.CallMayThrow | helios_ir.CallMayCollect | if seed == ExitCallSeed.NonScriptNoState { 0 } else { helios_ir.CallMayRunScript })
    if seed != ExitCallSeed.NoState && seed != ExitCallSeed.NonScriptNoState {
        fs := try g.InternFrameState(0, 5, helios_ir.NoFrameState, if seed == ExitCallSeed.BadPending { 0 } else { 1 }, [p, p, p, p, helios_ir.NoNode][..])
        try g.SetFrameState(c, fs)
    }
    if seed == ExitCallSeed.StoreAfter {
        _ = try g.AddImm(b0, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [p][..])
    }
    s := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Sentinel)), [if seed == ExitCallSeed.TestsOther { p } else { c }][..])
    _ = try g.SetBranch(b0, s, b1, b2)
    if seed == ExitCallSeed.EffectBeforeTerm {
        _ = try g.AddImm(b1, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [p][..])
    }
    t := try g.AddImm(b1, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Term)), [c][..])
    _ = try g.SetBranch(b1, t, b3, b4)
    var term_at := b3
    if seed == ExitCallSeed.TermViaJump || seed == ExitCallSeed.TermViaWork {
        b5 := try g.AddBlock()
        if seed == ExitCallSeed.TermViaWork {
            _ = try g.AddImm(b3, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [p][..])
        }
        _ = try g.SetJump(b3, b5)
        term_at = b5
    }
    if seed == ExitCallSeed.EffectOnTerm {
        _ = try g.AddImm(term_at, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [p][..])
    }
    _ = try g.SetReturnSentinel(term_at, if seed == ExitCallSeed.TermToExc { helios_ir.SentinelExc } else { helios_ir.SentinelTerm })
    _ = try g.SetReturnSentinel(b4, helios_ir.SentinelExc)
    _ = try g.SetReturn(b2, c)
    return c
}

// The post-call row's finding over the seeded graph.
ExitCallCheck(a: &Arena, seed: ExitCallSeed, has_deps: bool): layout.CompileError!?PostCallFinding {
    var g := helios_ir.Graph.New(a)
    _ = try ExitCallBuild(mut g, seed)
    return CheckPostCall(&g, has_deps)
}

// True when the seeded graph's finding is `row` at the call (node 1).
ExitCallIs(a: &Arena, seed: ExitCallSeed, has_deps: bool, row: PostCallRow): layout.CompileError!bool {
    got := try ExitCallCheck(a, seed, has_deps)
    x := got else { return false }
    return x.row == row && x.node == 1
}

test "L5-13 post-call row (CT9.2, J14): the sentinel test, TERM first, the lazy exit when the code has deps" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try ExitCallCheck(&arena, ExitCallSeed.None, true)).IsNone())
    Assert(try ExitCallIs(&arena, ExitCallSeed.StoreAfter, false, PostCallRow.NotLast))
    Assert(try ExitCallIs(&arena, ExitCallSeed.TestsOther, false, PostCallRow.NoSentinel))
    Assert(try ExitCallIs(&arena, ExitCallSeed.TermToExc, false, PostCallRow.TermNotFirst))
    Assert((try ExitCallCheck(&arena, ExitCallSeed.TermViaJump, true)).IsNone())
    Assert(try ExitCallIs(&arena, ExitCallSeed.TermViaWork, false, PostCallRow.TermNotFirst))
    // A store before the TERM test runs on a TERM.
    Assert(try ExitCallIs(&arena, ExitCallSeed.EffectBeforeTerm, false, PostCallRow.TermNotFirst))
    Assert(try ExitCallIs(&arena, ExitCallSeed.EffectOnTerm, false, PostCallRow.TermNotFirst))
    Assert(try ExitCallIs(&arena, ExitCallSeed.BadPending, true, PostCallRow.NoLazyExit))
    Assert(try ExitCallIs(&arena, ExitCallSeed.NonScriptNoState, true, PostCallRow.NoLazyExit))
    // A call with no lazy exit is a finding only in code that has deps (nothing to invalidate otherwise).
    Assert(try ExitCallIs(&arena, ExitCallSeed.NoState, true, PostCallRow.NoLazyExit))
    Assert((try ExitCallCheck(&arena, ExitCallSeed.NoState, false)).IsNone())
}

// b0: p = Param; a runtime call that may break an assumption (with its lazy exit's frame state unless
// `no_state`); a global store carrying the flag when `store_flagged`; Return p. The CT12.6 row's finding.
ExitAssumeCheck(a: &Arena, no_state: bool, store_flagged: bool, has_deps: bool): layout.CompileError!?AssumeFinding {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 3, [p][..])
    try g.SetFlags(c, helios_ir.CallMayBreakAssumption | helios_ir.CallMayCollect)
    if !no_state {
        fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, 1, [p, p, p, p, helios_ir.NoNode][..])
        try g.SetFrameState(c, fs)
    }
    st := try g.AddImm(b0, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [p][..])
    if store_flagged {
        try g.SetFlags(st, helios_ir.CallMayBreakAssumption)
    }
    _ = try g.SetReturn(b0, p)
    return CheckAssume(&g, has_deps)
}

test "L5-13 CT12.6 row: an assumption-breaking operation is a call with its post-call check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try ExitAssumeCheck(&arena, false, false, true)).IsNone())
    no_check := try ExitAssumeCheck(&arena, true, false, true)
    x := no_check else {
        Assert(false)
        return
    }
    Assert(x.row == AssumeRow.NoCheck && x.node == 1)
    Assert((try ExitAssumeCheck(&arena, true, false, false)).IsNone())
    inlined := try ExitAssumeCheck(&arena, false, true, true)
    y := inlined else {
        Assert(false)
        return
    }
    Assert(y.row == AssumeRow.NotACall && y.node == 2)
}
