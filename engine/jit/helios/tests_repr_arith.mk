// Why: Representation selection for int32 arithmetic must elide overflow checks under truncating uses, insert `NotMinusZero` guards only when observable, rewrite ledger-failed ops to Float64, and handle `cvttsd2si` overflow.
// What: `ReprUse`, `ReprArith`, `ReprOperands`, `ReprBuildArith`, `ReprBuildRef`, `ReprArithCase`, `ReprAgreeOrRef`, `ReprAgreeMinusZero`, `ReprLedgerAt`, `ReprBuildTwice`, `ReprBuildPair`, `ReprBuildStore`, and 14 `test` blocks.
// How: Constructs arithmetic graphs with varying user contexts (return, exit observation, chain, bitwise truncation, typed-array stores, comparisons) and compares interpreter outcomes against double-precision reference graphs.

import helios_ir
import layout
import oct_heap.word
import std.math

// How a test graph uses its arithmetic result.
enum ReprUse {
    // `(r | 0)` through the builder's box, proved check and unbox (truncating).
    Truncate
    // `Int32Or(r, 0)` on the raw result (truncating).
    TruncDirect
    // `return r` (boxed).
    Return
    // `r < 0` (cannot tell -0).
    Compare
    // `(r | 0)` while a later exit's frame state names r's box.
    Observed
    // `((r + b) | 0)` on the raw sum: r feeds another add.
    Chain
}

// What a test graph's builder made.
struct ReprArith {
    r: helios_ir.NodeId
    outer: helios_ir.NodeId
}

// The parameters, checked and unboxed: (a, b, x, y), and the frame state of the arithmetic (code 0, offset 0).
ReprOperands(g: mut helios_ir.Graph, b: helios_ir.BlockId, fop: bool): layout.CompileError![5]u32 {
    a := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [a, a, a, a, a, c][..])
    tag := u64(u8(helios_ir.TagKind.Int32))
    for p in [a, c] {
        chk := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, tag, [p][..])
        try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
        try g.SetFrameState(chk, fs)
    }
    op := if fop { helios_ir.Op.UnboxFloat64 } else { helios_ir.Op.UnboxInt32 }
    rep := if fop { helios_ir.Rep.Float64 } else { helios_ir.Rep.Int32 }
    x := try g.Add(b, op, rep, [a][..])
    y := try g.Add(b, op, rep, [c][..])
    return [a, c, x, y, fs]
}

// b0: a + b (or `op`) in int32 with its check, the right operand `k` when given, used by `use`.
ReprBuildArith(g: mut helios_ir.Graph, op: helios_ir.Op, k: ?i32, use: ReprUse): layout.CompileError!ReprArith {
    b := try g.AddBlock()
    o := try ReprOperands(g, b, false)
    var rhs := o[3]
    if c := k {
        rhs = try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](c)), helios_ir.NoInputs)
    }
    ins: [2]helios_ir.NodeId = [o[2], rhs]
    r := try g.Add(b, op, helios_ir.Rep.Int32, ins[0..int(helios_ir.Info(op).fixed)])
    try g.SetCheckKind(r, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(r, o[4])
    var v := r
    var outer := helios_ir.NoNode
    if use == ReprUse.Chain {
        outer = try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [r, o[3]][..])
        try g.SetCheckKind(outer, helios_ir.CheckKind.NoOverflow)
        try g.SetFrameState(outer, o[4])
        v = outer
    }
    zero := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    if use == ReprUse.TruncDirect || use == ReprUse.Chain {
        or := try g.Add(b, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [v, zero][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [or][..]))
        return ReprArith(r: r, outer: outer)
    }
    if use == ReprUse.Compare {
        lt := try g.Add(b, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [v, zero][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [lt][..]))
        return ReprArith(r: r, outer: outer)
    }
    t := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [v][..])
    if use == ReprUse.Return {
        _ = try g.SetReturn(b, t)
        return ReprArith(r: r, outer: outer)
    }
    // The next bytecode, `t | 0`: its tag check (which the lattice proves), the unbox and the or.
    fs1 := try g.InternFrameState(0, 6, helios_ir.NoFrameState, helios_ir.NoReg, [o[0], o[0], o[0], o[0], t][..])
    chk := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [t][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs1)
    u := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [t][..])
    or := try g.Add(b, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [u, zero][..])
    if use == ReprUse.Observed {
        // A later exit (a guard the pass cannot prove) whose frame state names t.
        one := try g.AddImm(b, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 1, helios_ir.NoInputs)
        guard := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [one][..])
        try g.SetCheckKind(guard, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(guard, fs1)
    }
    _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [or][..]))
    return ReprArith(r: r, outer: outer)
}

// The reference graph: the same JavaScript in doubles (exact for int32 operands), with JavaScript's ToInt32
// for `| 0`.
ReprBuildRef(g: mut helios_ir.Graph, fop: helios_ir.Op, k: ?i32, use: ReprUse): layout.CompileError!void {
    b := try g.AddBlock()
    o := try ReprOperands(g, b, true)
    var rhs := o[3]
    if c := k {
        rhs = try g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, f64(c).Bits(), helios_ir.NoInputs)
    }
    ins: [2]helios_ir.NodeId = [o[2], rhs]
    var s := try g.Add(b, fop, helios_ir.Rep.Float64, ins[0..int(helios_ir.Info(fop).fixed)])
    if use == ReprUse.Chain {
        s = try g.Add(b, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [s, o[3]][..])
    }
    if use == ReprUse.Return {
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [s][..]))
        return
    }
    if use == ReprUse.Compare {
        zero := try g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0, helios_ir.NoInputs)
        lt := try g.Add(b, helios_ir.Op.Float64Lt, helios_ir.Rep.Bit, [s, zero][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [lt][..]))
        return
    }
    i := try g.Add(b, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, [s][..])
    _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..]))
}

// One arithmetic case: `before` and `after` built alike, the passes run on `after` with `ledger`, and both run on
// the boundary inputs against the reference in doubles where `before` exits with NoOverflow. Returns the built
// nodes of `after` and how many input pairs the reference decided.
ReprArithCase(a: &Arena, after: mut helios_ir.Graph, op: helios_ir.Op, fop: helios_ir.Op, k: ?i32, use: ReprUse, ledger: &ReprLedger): layout.CompileError![3]int {
    var before := helios_ir.Graph.New(a)
    _ = try ReprBuildArith(mut before, op, k, use)
    n := try ReprBuildArith(after, op, k, use)
    _ = try ReprRunPasses(a, after, ledger, 1 << 30)
    var ref := helios_ir.Graph.New(a)
    try ReprBuildRef(mut ref, fop, k, use)
    used := try ReprAgreeOrRef(a, &before, &*after, &ref)
    return [int(n.r), int(n.outer), used]
}

// `ReprAgree`'s comparison where an exit of `before` with NoOverflow lets `after` keep it or compute `ref`'s result.
ReprAgreeOrRef(a: &Arena, before: &helios_ir.Graph, after: &helios_ir.Graph, ref: &helios_ir.Graph): layout.CompileError!int {
    ins := ReprBoundary()
    var used := 0
    for x in ins {
        for y in ins {
            o1 := try ReprRun(a, before, x, y)
            o2 := try ReprRun(a, after, x, y)
            if o2.kind == OutcomeKind.Malformed {
                fail layout.CompileError.Verify()
            }
            if o1.kind == OutcomeKind.Exited && o1.check == helios_ir.CheckKind.NoOverflow && !ReprSameOutcome(&o1, &o2) {
                o3 := try ReprRun(a, ref, x, y)
                if !ReprSameOutcome(&o2, &o3) {
                    fail layout.CompileError.Verify()
                }
                used += 1
                continue
            }
            if !ReprSameOutcome(&o1, &o2) {
                fail layout.CompileError.Verify()
            }
        }
    }
    return used
}

// Runs one case with no ledger.
ReprPlainCase(a: &Arena, g: mut helios_ir.Graph, op: helios_ir.Op, fop: helios_ir.Op, k: ?i32, use: ReprUse): layout.CompileError![3]int {
    e := ReprLedger.Empty()
    return try ReprArithCase(a, g, op, fop, k, use, &e)
}

test "L5-06 repr: int32 + and - whose uses all truncate wrap, with no NoOverflow" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for pair in [[helios_ir.Op.Int32AddChecked, helios_ir.Op.Float64Add, helios_ir.Op.Int32Add], [helios_ir.Op.Int32SubChecked, helios_ir.Op.Float64Sub, helios_ir.Op.Int32Sub]] {
        for use in [ReprUse.Truncate, ReprUse.TruncDirect] {
            var g := helios_ir.Graph.New(&arena)
            c := try ReprPlainCase(&arena, mut g, pair[0], pair[1], none, use)
            r := Trunc[u32](c[0])
            // Pure now: no check kind payload, no frame state; the reference decided the overflowing pairs.
            Assert(g.Op(r) == pair[2] && g.NodeAt(r).frame_state == helios_ir.NoFrameState && g.NodeAt(r).effect == helios_ir.Effect.Pure)
            Assert(c[2] > 0)
        }
    }
}

test "L5-06 repr: an add that is returned or observed keeps its check; bounded acyclic chains under truncation wrap" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for use in [ReprUse.Return, ReprUse.Observed] {
        var g := helios_ir.Graph.New(&arena)
        c := try ReprPlainCase(&arena, mut g, helios_ir.Op.Int32AddChecked, helios_ir.Op.Float64Add, none, use)
        Assert(g.Op(Trunc[u32](c[0])) == helios_ir.Op.Int32AddChecked)
        Assert(c[2] == 0)
    }
    // Bounded acyclic chain `((a + b) + b) | 0` has max magnitude 3*2^31 << 2^53: both adds wrap safely.
    var gc := helios_ir.Graph.New(&arena)
    cc := try ReprPlainCase(&arena, mut gc, helios_ir.Op.Int32AddChecked, helios_ir.Op.Float64Add, none, ReprUse.Chain)
    Assert(GOpEq(&gc, Trunc[u32](cc[0]), helios_ir.Op.Int32Add))
    Assert(GOpEq(&gc, Trunc[u32](cc[1]), helios_ir.Op.Int32Add))
    Assert(cc[2] > 0)
}

GOpEq(g: &helios_ir.Graph, n: helios_ir.NodeId, op: helios_ir.Op): bool {
    return g.Op(n) == op
}

test "V1 repr: >2^53 mul chain keeps inner check; positive-const mul skips NotMinusZero" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `((a * 2097151) * 2097151) | 0` exceeds 2^53: outer wraps (since inner stays int32), inner MUST stay checked!
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    p0 := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, p0][..])
    ct := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p0][..])
    try g.SetCheckKind(ct, helios_ir.CheckKind.Int32)
    try g.SetFrameState(ct, fs0)
    a := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    k := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2097151, helios_ir.NoInputs)
    m1 := try g.Add(b, helios_ir.Op.Int32MulChecked, helios_ir.Rep.Int32, [a, k][..])
    try g.SetCheckKind(m1, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(m1, fs0)
    m2 := try g.Add(b, helios_ir.Op.Int32MulChecked, helios_ir.Rep.Int32, [m1, k][..])
    try g.SetCheckKind(m2, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(m2, fs0)
    z := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    or0 := try g.Add(b, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [m2, z][..])
    bx := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [or0][..])
    _ = try g.SetReturn(b, bx)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    Assert(g.Op(m1) == helios_ir.Op.Int32MulChecked)
    Assert(g.Op(m2) == helios_ir.Op.Int32Mul)
    // Positive constant multiplier `a * 3` returned: cannot be `-0.0`, so zero `NotMinusZero` guards!
    var gp := helios_ir.Graph.New(&arena)
    _ = try ReprBuildArith(mut gp, helios_ir.Op.Int32MulChecked, some(i32(3)), ReprUse.Return)
    _ = try ReprRunPlain(&arena, mut gp, 1 << 30)
    Assert(ReprCount(&gp, helios_ir.Op.Guard) == 0)

    // V1 review [B1]: 3-step `(((a * 2097151) * 2097151) * 2097151) | 0` exceeds 2^53 at `m2`; `m2` and `m1` must stay checked!
    var g3 := helios_ir.Graph.New(&arena)
    b3 := try g3.AddBlock()
    p3 := try g3.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs3 := try g3.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p3, p3, p3, p3][..])
    chk3 := try g3.AddImm(b3, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p3][..])
    try g3.SetCheckKind(chk3, helios_ir.CheckKind.Int32)
    try g3.SetFrameState(chk3, fs3)
    a3 := try g3.Add(b3, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p3][..])
    k3 := try g3.AddImm(b3, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2097151, helios_ir.NoInputs)
    x1 := try g3.Add(b3, helios_ir.Op.Int32MulChecked, helios_ir.Rep.Int32, [a3, k3][..])
    try g3.SetCheckKind(x1, helios_ir.CheckKind.NoOverflow)
    try g3.SetFrameState(x1, fs3)
    x2 := try g3.Add(b3, helios_ir.Op.Int32MulChecked, helios_ir.Rep.Int32, [x1, k3][..])
    try g3.SetCheckKind(x2, helios_ir.CheckKind.NoOverflow)
    try g3.SetFrameState(x2, fs3)
    x3 := try g3.Add(b3, helios_ir.Op.Int32MulChecked, helios_ir.Rep.Int32, [x2, k3][..])
    try g3.SetCheckKind(x3, helios_ir.CheckKind.NoOverflow)
    try g3.SetFrameState(x3, fs3)
    z3 := try g3.AddImm(b3, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    or3 := try g3.Add(b3, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [x3, z3][..])
    bx3 := try g3.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [or3][..])
    _ = try g3.SetReturn(b3, bx3)
    _ = try ReprRunPlain(&arena, mut g3, 1 << 30)
    Assert(g3.Op(x1) == helios_ir.Op.Int32MulChecked)
    Assert(g3.Op(x2) == helios_ir.Op.Int32MulChecked)
    Assert(g3.Op(x3) == helios_ir.Op.Int32Mul)
}

test "L5-06 repr: * wraps under truncation only with a constant below 2^21 in magnitude" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    wraps: [4]i32 = [2097151, -2097151, 3, -1]
    keeps: [2]i32 = [2097152, -2097152]
    for k in wraps {
        var g := helios_ir.Graph.New(&arena)
        c := try ReprPlainCase(&arena, mut g, helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul, some(k), ReprUse.Truncate)
        Assert(g.Op(Trunc[u32](c[0])) == helios_ir.Op.Int32Mul)
    }
    for k in keeps {
        var g := helios_ir.Graph.New(&arena)
        c := try ReprPlainCase(&arena, mut g, helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul, some(k), ReprUse.Truncate)
        Assert(g.Op(Trunc[u32](c[0])) == helios_ir.Op.Int32MulChecked && c[2] == 0)
    }
    // Two variable operands: checked, whatever the uses.
    var g := helios_ir.Graph.New(&arena)
    c := try ReprPlainCase(&arena, mut g, helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul, none, ReprUse.Truncate)
    Assert(g.Op(Trunc[u32](c[0])) == helios_ir.Op.Int32MulChecked)
}

// Asserts the -0 rows on `after`: where it exits with NotMinusZero, JavaScript's result (the reference) is -0, and
// elsewhere it agrees with `before`. Returns the number of such exits.
ReprAgreeMinusZero(a: &Arena, before: &helios_ir.Graph, after: &helios_ir.Graph, ref: &helios_ir.Graph): layout.CompileError!int {
    ins := ReprBoundary()
    var exits := 0
    for x in ins {
        for y in ins {
            o1 := try ReprRun(a, before, x, y)
            o2 := try ReprRun(a, after, x, y)
            if o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.NotMinusZero {
                o3 := try ReprRun(a, ref, x, y)
                if o3.kind != OutcomeKind.Returned || o3.value != word.Box(-0.0) {
                    fail layout.CompileError.Verify()
                }
                exits += 1
                continue
            }
            if !ReprSameOutcome(&o1, &o2) {
                fail layout.CompileError.Verify()
            }
        }
    }
    return exits
}

test "L5-06 repr: *, /, % and neg get a NotMinusZero guard when a use can tell -0 from 0, and only then" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    ops: [4][3]helios_ir.Op = [
        [helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul, helios_ir.Op.Int32MulNotMinusZero],
        [helios_ir.Op.Int32DivChecked, helios_ir.Op.Float64Div, helios_ir.Op.Int32DivNotMinusZero],
        [helios_ir.Op.Int32ModChecked, helios_ir.Op.Float64Mod, helios_ir.Op.Int32ModNotMinusZero],
        // `-x` is -0 for x = 0: its test is x != 0, against a zero constant placed before it.
        [helios_ir.Op.Int32NegChecked, helios_ir.Op.Float64Neg, helios_ir.Op.Int32Ne],
    ]
    for o in ops {
        var before := helios_ir.Graph.New(&arena)
        _ = try ReprBuildArith(mut before, o[0], none, ReprUse.Return)
        var g := helios_ir.Graph.New(&arena)
        n := try ReprBuildArith(mut g, o[0], none, ReprUse.Return)
        _ = try ReprRunPlain(&arena, mut g, 1 << 30)
        // Right after the op: the predicate, then the guard with the op's frame state.
        var pred := g.Next(n.r)
        if pred != helios_ir.NoNode && g.Op(pred) == helios_ir.Op.ConstInt32 {
            pred = g.Next(pred)
        }
        guard := g.Next(pred)
        Assert(g.Op(pred) == o[2] && g.Op(guard) == helios_ir.Op.Guard && g.Input(guard, 0) == pred)
        Assert(g.NodeAt(guard).check == helios_ir.CheckKind.NotMinusZero && g.NodeAt(guard).frame_state == g.NodeAt(n.r).frame_state)
        var ref := helios_ir.Graph.New(&arena)
        try ReprBuildRef(mut ref, o[1], none, ReprUse.Return)
        Assert(try ReprAgreeMinusZero(&arena, &before, &g, &ref) > 0)
        // A compare and a truncation cannot tell -0: no guard.
        for use in [ReprUse.Compare, ReprUse.Truncate] {
            var h := helios_ir.Graph.New(&arena)
            _ = try ReprBuildArith(mut h, o[0], none, use)
            _ = try ReprRunPlain(&arena, mut h, 1 << 30)
            Assert(ReprCount(&h, helios_ir.Op.Guard) == 0)
        }
    }
}

test "L5-06 repr: a NotMinusZero guard takes the site of its op, its own site included (J23)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    n := try ReprBuildArith(mut g, helios_ir.Op.Int32MulChecked, none, ReprUse.Return)
    // A hoisted check keeps its own site (0, 9), while its frame state resumes at (0, 0).
    try g.SetSite(n.r, 0, 9)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    guard := ReprFind(&g, helios_ir.Op.Guard)
    Assert(guard != helios_ir.NoNode)
    s := g.SiteOf(guard)
    Assert(s.code == 0 && s.offset == 9)
}

// The ledger holding `kind` at site (0, 0), the arithmetic's.
ReprLedgerAt(kind: helios_ir.CheckKind): [1]BuildSiteLedger {
    return [BuildSiteLedger(code: 0, offset: 0, bits: u32(1) << u32(u8(kind)))]
}

test "L5-06 repr: the ledger's NoOverflow makes int32 arithmetic Float64, with its conversions" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    sites := ReprLedgerAt(helios_ir.CheckKind.NoOverflow)
    ledger := try ReprLedger.New(sites[..])
    for use in [ReprUse.Return, ReprUse.TruncDirect, ReprUse.Compare] {
        var g := helios_ir.Graph.New(&arena)
        c := try ReprArithCase(&arena, mut g, helios_ir.Op.Int32AddChecked, helios_ir.Op.Float64Add, none, use, &ledger)
        // The checked add is gone: no NoOverflow guard at a site whose ledger holds it.
        Assert(g.IsDead(Trunc[u32](c[0])) && ReprCount(&g, helios_ir.Op.Int32AddChecked) == 0)
        Assert(ReprCount(&g, helios_ir.Op.Float64Add) == 1 && ReprCount(&g, helios_ir.Op.Int32ToFloat64) >= 2)
        Assert(c[2] > 0)
        match use {
            .Return { Assert(ReprCount(&g, helios_ir.Op.BoxFloat64) == 1 && ReprCount(&g, helios_ir.Op.BoxInt32) == 0) }
            .TruncDirect { Assert(ReprCount(&g, helios_ir.Op.TruncateFloat64ToInt32) == 1) }
            .Compare { Assert(ReprCount(&g, helios_ir.Op.Float64Lt) == 1 && ReprCount(&g, helios_ir.Op.Int32Lt) == 0) }
            _ {}
        }
    }
    // A checked add that uses the rewritten one is rewritten in turn.
    var g := helios_ir.Graph.New(&arena)
    c := try ReprArithCase(&arena, mut g, helios_ir.Op.Int32AddChecked, helios_ir.Op.Float64Add, none, ReprUse.Chain, &ledger)
    Assert(g.IsDead(Trunc[u32](c[1])) && ReprCount(&g, helios_ir.Op.Float64Add) == 2)
    // The ledger's NotMinusZero at a * or neg site makes it Float64 too.
    msites := ReprLedgerAt(helios_ir.CheckKind.NotMinusZero)
    mledger := try ReprLedger.New(msites[..])
    for pair in [[helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul], [helios_ir.Op.Int32NegChecked, helios_ir.Op.Float64Neg]] {
        var m := helios_ir.Graph.New(&arena)
        _ = try ReprBuildArith(mut m, pair[0], none, ReprUse.Return)
        _ = try ReprRunPasses(&arena, mut m, &mledger, 1 << 30)
        Assert(ReprCount(&m, pair[1]) == 1 && ReprCount(&m, pair[0]) == 0 && ReprCount(&m, helios_ir.Op.Guard) == 0)
        // It computes what JavaScript does, -0 included, on every input: the reference in doubles.
        var mref := helios_ir.Graph.New(&arena)
        try ReprBuildRef(mut mref, pair[1], none, ReprUse.Return)
        _ = try ReprAgree(&arena, &mref, &m, none, helios_ir.CheckKind.Unreached)
    }
}

// b0: r = `a + a` (checked, at the ledger's site), then `(r | 0) + (r ^ 1)` (two truncating users, wrapping); with
// `fop`, the same JavaScript in doubles with ToInt32 for the truncation.
ReprBuildTwice(g: mut helios_ir.Graph, fop: bool): layout.CompileError!void {
    b := try g.AddBlock()
    o := try ReprOperands(g, b, fop)
    var t := helios_ir.NoNode
    if fop {
        s := try g.Add(b, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [o[2], o[2]][..])
        t = try g.Add(b, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, [s][..])
    } else {
        t = try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [o[2], o[2]][..])
        try g.SetCheckKind(t, helios_ir.CheckKind.NoOverflow)
        try g.SetFrameState(t, o[4])
    }
    zero := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    one := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    or := try g.Add(b, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [t, zero][..])
    xor := try g.Add(b, helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, [t, one][..])
    sum := try g.Add(b, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [or, xor][..])
    _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..]))
}

test "L5-06 repr: a ledger node's truncating users share one truncation; `x + x` takes one conversion" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    sites := ReprLedgerAt(helios_ir.CheckKind.NoOverflow)
    ledger := try ReprLedger.New(sites[..])
    var before := helios_ir.Graph.New(&arena)
    try ReprBuildTwice(mut before, false)
    var g := helios_ir.Graph.New(&arena)
    try ReprBuildTwice(mut g, false)
    _ = try ReprRunPasses(&arena, mut g, &ledger, 1 << 30)
    Assert(ReprCount(&g, helios_ir.Op.Int32AddChecked) == 0 && ReprCount(&g, helios_ir.Op.Float64Add) == 1)
    Assert(ReprCount(&g, helios_ir.Op.Int32ToFloat64) == 1 && ReprCount(&g, helios_ir.Op.TruncateFloat64ToInt32) == 1)
    add := ReprFind(&g, helios_ir.Op.Float64Add)
    Assert(g.Input(add, 0) == g.Input(add, 1))
    var ref := helios_ir.Graph.New(&arena)
    try ReprBuildTwice(mut ref, true)
    Assert(try ReprAgreeOrRef(&arena, &before, &g, &ref) > 0)
}

// b0: `(a + b) user (a - b)`, both operands checked int32 arithmetic at the ledger's site and `user` an int32
// compare or a checked add (rewritten in turn); with `fop`, the same JavaScript in doubles.
ReprBuildPair(g: mut helios_ir.Graph, user: helios_ir.Op, fop: bool): layout.CompileError!void {
    b := try g.AddBlock()
    o := try ReprOperands(g, b, fop)
    cmp := user == helios_ir.Op.Int32Lt
    if fop {
        s := try g.Add(b, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [o[2], o[3]][..])
        d := try g.Add(b, helios_ir.Op.Float64Sub, helios_ir.Rep.Float64, [o[2], o[3]][..])
        if cmp {
            lt := try g.Add(b, helios_ir.Op.Float64Lt, helios_ir.Rep.Bit, [s, d][..])
            _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [lt][..]))
            return
        }
        t := try g.Add(b, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [s, d][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [t][..]))
        return
    }
    var r: [2]helios_ir.NodeId = [helios_ir.NoNode, helios_ir.NoNode]
    for i, op in [helios_ir.Op.Int32AddChecked, helios_ir.Op.Int32SubChecked] {
        r[i] = try g.Add(b, op, helios_ir.Rep.Int32, [o[2], o[3]][..])
        try g.SetCheckKind(r[i], helios_ir.CheckKind.NoOverflow)
        try g.SetFrameState(r[i], o[4])
    }
    if cmp {
        lt := try g.Add(b, user, helios_ir.Rep.Bit, [r[0], r[1]][..])
        _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [lt][..]))
        return
    }
    u := try g.Add(b, user, helios_ir.Rep.Int32, [r[0], r[1]][..])
    try g.SetCheckKind(u, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(u, o[4])
    _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [u][..]))
}

test "L5-06 repr: a compare or a checked add over two ledger nodes reads both doubles, never a removed node" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    sites := ReprLedgerAt(helios_ir.CheckKind.NoOverflow)
    ledger := try ReprLedger.New(sites[..])
    for user in [helios_ir.Op.Int32Lt, helios_ir.Op.Int32AddChecked] {
        var before := helios_ir.Graph.New(&arena)
        try ReprBuildPair(mut before, user, false)
        var g := helios_ir.Graph.New(&arena)
        try ReprBuildPair(mut g, user, false)
        _ = try ReprRunPasses(&arena, mut g, &ledger, 1 << 30)
        Assert(ReprCount(&g, helios_ir.Op.Int32AddChecked) == 0 && ReprCount(&g, helios_ir.Op.Int32SubChecked) == 0)
        // No conversion reads a node the rewrite removed: each ledger node's users read its own double.
        for i in 0..g.NodeCount() {
            n := Trunc[u32](i)
            if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.Int32ToFloat64 {
                Assert(!g.IsDead(g.Input(n, 0)))
            }
        }
        var ref := helios_ir.Graph.New(&arena)
        try ReprBuildPair(mut ref, user, true)
        Assert(try ReprAgreeOrRef(&arena, &before, &g, &ref) > 0)
    }
}

test "L5-06 repr: TruncateFloat64ToInt32 on the inputs whose cvttsd2si result is 0x80000000 (the slow path)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // A Float64 phi (an int32 edge and a Number edge) used by `| 0`: after the pass the truncation reads the phi.
    text := """
        b0:
          v0 = Param:T #0x4
          v1 = TagTest:B v0 #0x0
          Branch v1 -> b1, b2
        b1 <- b0:
          v2 = UnboxInt32:I32 v0
          v3 = BoxInt32:T v2
          Jump -> b3
        b2 <- b0:
          v4 = CheckTag:- v0 #0x2 !Number @fs0
          v5 = UnboxFloat64:F64 v0
          v6 = BoxFloat64:T v5
          Jump -> b3
        b3 <- b1, b2:
          v7 = Phi:T v3, v6
          v8 = CheckTag:- v7 #0x2 !Number @fs0
          v9 = UnboxFloat64:F64 v7
          v10 = TruncateFloat64ToInt32:I32 v9
          v11 = BoxInt32:T v10
          Return v11
        fs0 = 0 0 - - [v0, v0, v0, v0, v0]
        """
    before := try ReprParse(&arena, text)
    var g := try ReprParse(&arena, text)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    np := g.FirstPhi(3)
    Assert(g.RepOf(np) == helios_ir.Rep.Float64)
    var trunc := helios_ir.NoNode
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.TruncateFloat64ToInt32 {
            trunc = n
        }
    }
    Assert(trunc != helios_ir.NoNode && g.Input(trunc, 0) == np)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
    // JavaScript's ToInt32 where cvttsd2si gives 0x80000000: out of range, NaN, the infinities, and -2^31 itself.
    cases: [8][2]u64 = [
        [word.Box(2147483648.0), ReprW(-2147483648)],
        [word.Box(4294967295.0), ReprW(-1)],
        [word.Box(9007199254740992.0), ReprW(0)],
        [word.Box(-2147483649.0), ReprW(2147483647)],
        [word.Box(-2147483648.0), ReprW(-2147483648)],
        [word.Box(math.Nan), ReprW(0)],
        [word.Box(math.Inf), ReprW(0)],
        [word.Box(-math.Inf), ReprW(0)],
    ]
    for c in cases {
        o := try ReprRun(&arena, &g, c[0], ReprW(0))
        Assert(o.kind == OutcomeKind.Returned && o.value == c[1])
    }
}

test "L5-06 repr: a user that needs the exact int32 of a ledger Float64 node abandons the compile, never panics" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    sites := ReprLedgerAt(helios_ir.CheckKind.NoOverflow)
    ledger := try ReprLedger.New(sites[..])
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    o := try ReprOperands(mut g, b, false)
    r := try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [o[2], o[3]][..])
    try g.SetFrameState(r, o[4])
    len := try g.AddImm(b, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    bounds := try g.Add(b, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [r, len][..])
    try g.SetFrameState(bounds, o[4])
    _ = try g.SetReturn(b, o[0])
    var f := try ReprFloatPass.New(&arena, &g, &ledger)
    failed := match RunStepped(mut f, mut g, 1 << 30) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    }
    Assert(failed)
    // An unsorted ledger is refused.
    bad: [2]BuildSiteLedger = [BuildSiteLedger(code: 0, offset: 4, bits: 1), BuildSiteLedger(code: 0, offset: 2, bits: 1)]
    refused := match ReprLedger.New(bad[..]) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(refused)
}

test "L5-06 repr: the ledger rewrite and the arithmetic rows stepped with budget 1 give the unstepped graph" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    sites := ReprLedgerAt(helios_ir.CheckKind.NoOverflow)
    ledger := try ReprLedger.New(sites[..])
    empty := ReprLedger.Empty()
    for use in [ReprUse.Truncate, ReprUse.Return, ReprUse.Compare, ReprUse.Chain] {
        for l in [&ledger, &empty] {
            var g1 := helios_ir.Graph.New(&arena)
            var g2 := helios_ir.Graph.New(&arena)
            _ = try ReprBuildArith(mut g1, helios_ir.Op.Int32MulChecked, none, use)
            _ = try ReprBuildArith(mut g2, helios_ir.Op.Int32MulChecked, none, use)
            _ = try ReprRunPasses(&arena, mut g1, l, 1)
            _ = try ReprRunPasses(&arena, mut g2, l, 1 << 30)
            Assert(try PrintGraph(&arena, &g1) == try PrintGraph(&arena, &g2))
        }
    }
    // An empty ledger (every function's first compile) rewrites nothing, in one step of one unit.
    var g0 := helios_ir.Graph.New(&arena)
    _ = try ReprBuildArith(mut g0, helios_ir.Op.Int32AddChecked, none, ReprUse.Return)
    var f0 := try ReprFloatPass.New(&arena, &g0, &empty)
    Assert((try RunStepped(mut f0, mut g0, 1)) == 1)
}

// b0: `a + b` stored to a typed array of elements kind `kind` (a truncating use when the kind wraps), then returned
// through `| 0`.
ReprBuildStore(g: mut helios_ir.Graph, kind: u64): layout.CompileError!helios_ir.NodeId {
    b := try g.AddBlock()
    o := try ReprOperands(g, b, false)
    r := try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [o[2], o[3]][..])
    try g.SetCheckKind(r, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(r, o[4])
    data := try g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    _ = try g.AddImm(b, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, kind, [data, data, r][..])
    zero := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    or := try g.Add(b, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [r, zero][..])
    _ = try g.SetReturn(b, try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [or][..]))
    return r
}

test "L5-06 repr: an integer typed-array store truncates; a Uint8Clamped store does not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Typed-array element kinds: 17 is Int32, 13 Uint8, 14 Uint8Clamped, 21 Float64.
    for kind in [u64(17), 13, 14, 21] {
        var g := helios_ir.Graph.New(&arena)
        r := try ReprBuildStore(mut g, kind)
        _ = try ReprRunPlain(&arena, mut g, 1 << 30)
        want := if kind == 17 || kind == 13 { helios_ir.Op.Int32Add } else { helios_ir.Op.Int32AddChecked }
        Assert(g.Op(r) == want)
    }
}

test "L5-06 repr: uses that cannot tell -0 (a compare, a truncation) compute JavaScript's result with no guard" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    ops: [4][2]helios_ir.Op = [
        [helios_ir.Op.Int32MulChecked, helios_ir.Op.Float64Mul],
        [helios_ir.Op.Int32DivChecked, helios_ir.Op.Float64Div],
        [helios_ir.Op.Int32ModChecked, helios_ir.Op.Float64Mod],
        [helios_ir.Op.Int32NegChecked, helios_ir.Op.Float64Neg],
    ]
    ins := ReprBoundary()
    for o in ops {
        for use in [ReprUse.Compare, ReprUse.TruncDirect] {
            var g := helios_ir.Graph.New(&arena)
            _ = try ReprBuildArith(mut g, o[0], none, use)
            _ = try ReprRunPlain(&arena, mut g, 1 << 30)
            Assert(ReprCount(&g, helios_ir.Op.Guard) == 0)
            var ref := helios_ir.Graph.New(&arena)
            try ReprBuildRef(mut ref, o[1], none, use)
            // Wherever the int32 code returns, it returns what the doubles do (-0 operands and results included).
            for x in ins {
                for y in ins {
                    o2 := try ReprRun(&arena, &g, x, y)
                    if o2.kind != OutcomeKind.Returned {
                        continue
                    }
                    o3 := try ReprRun(&arena, &ref, x, y)
                    Assert(ReprSameOutcome(&o2, &o3))
                }
            }
        }
    }
}

test "HI1 representation: a sentinel check can exit and observe a value also used by truncation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    r := try ReprBuildArith(mut g, helios_ir.Op.Int32AddChecked, none, ReprUse.Truncate)
    b := g.NodeAt(r.r).block
    boxed := ReprFind(&g, helios_ir.Op.BoxInt32)
    fs := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [boxed, boxed, boxed, boxed, boxed][..])
    chk := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Sentinel)), [boxed][..])
    try g.SetFrameState(chk, fs)
    empty := ReprLedger.Empty()
    _ = try ReprRunPasses(&arena, mut g, &empty, DefaultStepBudget)
    Assert(g.Op(r.r) == helios_ir.Op.Int32AddChecked)
}
