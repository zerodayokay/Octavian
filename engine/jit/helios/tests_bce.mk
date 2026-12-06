// Why: Bounds-check elimination must prove and eliminate safe checks (intervals, counted loops, ABCD, hoisting) while preserving unsafe checks and Spectre masks.
// What: Nine unit tests and IR test fixtures (RngIvText through RngNestedPollText) verifying BCE proofs, hoisting, stepped determinism, Spectre mask retention, and interpreter equivalence.
// How: Runs BcePass (unstepped and budget=1) on parsed IR loop fixtures, inspects remaining CheckBounds/Guard nodes and recorded Hoist proofs, and cross-checks execution outcomes in the IR interpreter.

import helios_ir
import layout

// `for (i = 0; i < n; i++) a[i]` with n = a.length (loaded once before the loop), the check on that length.
const RngIvText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      v11 = LoadElement:T v1, v7 #0x0 {0x100000000}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// The same loop in the skeleton split's form: `Guard !Bounds` on `Uint32Lt(Int32ToUint32(i), len)`, placed.
const RngSplitText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v13 = Int32ToUint32:U32 v7
      v14 = Uint32Lt:B v13, v2
      v9 = Guard:- v14 !Bounds @fs0
      v11 = LoadElement:T v1, v7 #0x0 {0x100000000}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// `for (i = 0; i < 10; i++) a[i]` on a length of 100: the intervals prove it.
const RngConstText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = ConstUint32:U32 #0x64
      v3 = ConstInt32:I32 #0xa
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// `for (i = 1; i < n; i++) a[i - 1]` with n = a.length: no interval or induction proof, ABCD's chain i - 1 < i < n <= len.
const RngAbcdText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v5, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v13 = Int32Sub:I32 v7, v5
      v9 = CheckBounds:- v13, v2 !Bounds @fs0
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// `for (i = 0; i < n; i++) a[i]` with n argument 1, unrelated to a.length: hoisted to the preheader b0. The loop's
// `Poll` carries the header's frame state (offset 2, register 0 the phi).
const RngHoistText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v14 = Param:T #0x5
      v3 = UnboxInt32:I32 v14
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v20 = Poll:- {0x0} @fs1
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      v11 = LoadElement:T v1, v7 #0x0 {0x100000000}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7]
    """

// `for (i = 0; i < len0; i++) { BODY; a[i] }` with the check on a reload of the length in the loop: proof 2 holds
// only when BODY may write neither the length nor the buffer state. LOCS is the length's location class.
const RngReloadText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {LOCS}
      v3 = Uint32ToInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v21 = ConstUint32:U32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      BODY
      v13 = LoadField:U32 v1 #0x10 {LOCS}
      v9 = CheckBounds:- v7, v13 !Bounds @fs0
      v11 = LoadElement:T v1, v7 #0x0 {0x100000000}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// Checks no proof covers, one graph each: INDEX computes v13, the checked index, from argument 0 (v1) and the
// loop's i (v7); the length is a constant 16.
const RngOverflowText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v14 = Param:T #0x5
      v3 = UnboxInt32:I32 v14
      v2 = ConstUint32:U32 #0x10
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #0x7fffffff
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = TEST
      Branch v8 -> b2, b3
    b2 <- b1:
      INDEX
      v9 = CheckBounds:- v13, v2 !Bounds @fs0
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// An exit test that does not run on every iteration: when argument 1 is undefined the latch b6 is reached through b4,
// past `i < n`, so i grows past n and wraps at 2^31 to a negative index the check must catch.
const RngSkipTestText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v14 = Param:T #0x5
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b6:
      v7 = Phi:I32 v4, v10
      v15 = TagTest:B v14 #0x7
      Branch v15 -> b4, b2
    b2 <- b1:
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b3, b5
    b3 <- b2:
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      Jump -> b6
    b4 <- b1:
      Jump -> b6
    b6 <- b3, b4:
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b5 <- b2:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """
// A typed-array load behind the Cage's mask and clamp, after its check on `x & 3` against 4 (the intervals prove it).
const RngMaskText: str = """
    b0:
      v0 = Param:T #0x4
      v12 = UnboxInt32:I32 v0
      v13 = ConstInt32:I32 #0x3
      v1 = Int32And:I32 v12, v13
      v2 = ConstUint32:U32 #0x4
      v3 = ConstWord64:W #0x1000
      v4 = CageMask:W v3 #0xfffffffff
      v5 = Int32ToWord64:W v1
      v6 = Uint32ToWord64:W v2
      v7 = IndexClamp:W v5, v6
      v8 = CheckBounds:- v1, v2 !Bounds @fs0
      v9 = LoadTypedArray:W v4, v7 #0xc {0x100000000000}
      v10 = Word64ToInt32:I32 v9
      v11 = BoxInt32:T v10
      Return v11
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// The number of live nodes of `g` whose op is `op`.
RngCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var k := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            k += 1
        }
    }
    return k
}

// The number of live `Bounds` checks of `g`, in either form.
RngChecks(g: &helios_ir.Graph): int {
    var k := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && BceBoundsOf(g, n).IsSome() {
            k += 1
        }
    }
    return k
}

// Runs `g` on object 9 (argument 0) and int32 `n` (argument 1), with object 9's length field `len` (class `locs`).
RngRunLen(a: &Arena, g: &helios_ir.Graph, x: u64, n: i32, len: u64, locs: helios_ir.LocSet): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 11, 4000)
    try m.Write(ModelClass.Field, 9, 0x10, locs, len)
    inputs := HtInputs(x, HtW(n))
    return try Run(a, g, inputs[..], mut m)
}

// True when `g1` and `g2` agree on every (length, n) pair here, over in-range and out-of-range indexes alike.
RngSameOnLengths(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, locs: helios_ir.LocSet): layout.CompileError!bool {
    for len in [u64(0), 1, 3, 8] {
        for n in [i32(-5), 0, 1, 3, 4, 9, 2147483647, -2147483648] {
            o1 := try RngRunLen(a, g1, HtObj(9), n, len, locs)
            o2 := try RngRunLen(a, g2, HtObj(9), n, len, locs)
            if o1.kind == OutcomeKind.Malformed || o1.kind == OutcomeKind.Unsupported || !RngSame(&o1, &o2) {
                return false
            }
        }
    }
    return true
}

// One adversarial body: the length's location class and the loop body's line.
struct RngBodyCase {
    locs: str
    body: str
}

// One check no proof covers: the loop's exit test and the lines computing the index v13.
struct RngIndexCase {
    cond: str
    index: str
}

// Parses `text` with `old` replaced by `new` (a test graph's placeholder).
RngParseWith(a: &Arena, text: str, old: str, new: str): layout.CompileError!helios_ir.Graph from a {
    t := text.Replace(a, old, new) else { fail RngOom() }
    return RngParse(a, t)
}

test "L7-10 proof 2 removes the counted loop's check, in both forms, and the Outcome is kept" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    lengths := helios_ir.LocSet.Lengths()
    for text in [RngIvText, RngSplitText] {
        before := RngParse(a, text)
        var g := RngParse(a, text)
        proofs := try BceRun(a, mut g, DefaultStepBudget)
        Assert(proofs.Len() == 1 && proofs[0].kind == BceProofKind.Induction && proofs[0].iv == g.FirstPhi(1))
        Assert(g.IsDead(proofs[0].check) && RngChecks(&g) == 0 && proofs[0].block == 2)
        Assert(try RngSameOnLengths(a, &before, &g, lengths))
        // The loop really ran: a length of 3 returns 3.
        o := try RngRunLen(a, &g, HtObj(9), 0, 3, lengths)
        Assert(o.kind == OutcomeKind.Returned && o.value == HtW(3))
    }
}

test "L7-10 proof 1 (intervals) and proof 3 (ABCD) remove what they prove" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var c := RngParse(a, RngConstText)
    cp := try BceRun(a, mut c, DefaultStepBudget)
    Assert(cp.Len() == 1 && cp[0].kind == BceProofKind.Interval && RngChecks(&c) == 0)
    Assert(cp[0].index.lo == 0 && cp[0].index.hi == 9 && cp[0].length.lo == 100)
    before := RngParse(a, RngAbcdText)
    var g := RngParse(a, RngAbcdText)
    proofs := try BceRun(a, mut g, DefaultStepBudget)
    Assert(proofs.Len() == 1 && proofs[0].kind == BceProofKind.Abcd && RngChecks(&g) == 0)
    Assert(try RngSameOnLengths(a, &before, &g, helios_ir.LocSet.Lengths()))
}

test "L7-10 proof 2 over a reloaded length: removed when the loop writes nothing, kept for a call, a length store, a detach, a resize" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    lengths := "0x200000000000000"
    buffer := "0x400000000000000"
    // No write in the loop: the reload equals the length before it.
    var quiet := try RngParseWith(a, try RngReloadText.Replace(a, "LOCS", lengths), "BODY", "v20 = ConstInt32:I32")
    qp := try BceRun(a, mut quiet, DefaultStepBudget)
    Assert(qp.Len() == 1 && qp[0].kind == BceProofKind.Induction)
    // Each body may change the length the check reloads.
    cases := [
        // A call that may write anything.
        RngBodyCase(locs: lengths, body: "v20 = CallRuntime:T v0 #0x3"),
        // A store to the array's length: the length becomes 1.
        RngBodyCase(locs: lengths, body: "v20 = StoreField:- v1, v21 #0x10 {0x200000000000000}"),
        // A call that may detach the typed array's buffer.
        RngBodyCase(locs: buffer, body: "v20 = CallRuntime:T v0 #0x5 {0x400000000000000}"),
        // A resize of the buffer: its length becomes 1.
        RngBodyCase(locs: buffer, body: "v20 = StoreField:- v1, v21 #0x10 {0x400000000000000}"),
    ]
    for k in cases {
        text := try RngReloadText.Replace(a, "LOCS", k.locs)
        before := try RngParseWith(a, text, "BODY", k.body)
        var g := try RngParseWith(a, text, "BODY", k.body)
        proofs := try BceRun(a, mut g, DefaultStepBudget)
        Assert(proofs.Len() == 0 && RngChecks(&g) == 1)
        cls := if k.locs == lengths { helios_ir.LocSet.Lengths() } else { helios_ir.LocSet.BufferState() }
        Assert(try RngSameOnLengths(a, &before, &g, cls))
    }
    // The store really shrinks the length: with 3 elements the loop exits at i = 1 with Bounds, with or without the
    // pass.
    text := try RngReloadText.Replace(a, "LOCS", lengths)
    var store := try RngParseWith(a, text, "BODY", "v20 = StoreField:- v1, v21 #0x10 {0x200000000000000}")
    _ = try BceRun(a, mut store, DefaultStepBudget)
    o := try RngRunLen(a, &store, HtObj(9), 0, 3, helios_ir.LocSet.Lengths())
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Bounds)
}

test "L7-10 overflow at 2^31 and 2^32 and an index changed through a call keep the check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    lt := "Int32Lt:B v7, v3"
    cases := [
        // i <= n: at n = 2^31 - 1 the increment wraps to -2^31.
        RngIndexCase(cond: "Int32Le:B v7, v3", index: "v13 = Copy:I32 v7"),
        // x + (2^31 - 1) wraps at 2^31.
        RngIndexCase(cond: lt, index: "v13 = Int32Add:I32 v1, v6"),
        // x & 15 is in range, minus 1 is -1: 2^32 - 1 as a uint32.
        RngIndexCase(cond: lt, index: "v15 = ConstInt32:I32 #0xf\n      v16 = Int32And:I32 v1, v15\n      v13 = Int32Sub:I32 v16, v5"),
        // An index from a call, not an induction variable.
        RngIndexCase(cond: lt, index: "v15 = CallRuntime:T v0 #0x3\n      v13 = UnboxInt32:I32 v15"),
        // i + 1 where i < n: below 2^31, but not below the length once n passes it.
        RngIndexCase(cond: lt, index: "v13 = Int32Add:I32 v7, v5"),
    ]
    for k in cases {
        text := try RngOverflowText.Replace(a, "TEST", k.cond)
        before := try RngParseWith(a, text, "INDEX", k.index)
        var g := try RngParseWith(a, text, "INDEX", k.index)
        proofs := try BceRun(a, mut g, DefaultStepBudget)
        Assert(proofs.Len() == 0 && RngChecks(&g) == 1)
        // In-range and out-of-range indexes alike: argument 0 x and argument 1 n.
        for x in [i32(0), 3, 15, 16, -1, 2147483647, -2147483648] {
            for n in [i32(0), 2, 17, 2147483647] {
                inputs := HtInputs(HtW(x), HtW(n))
                var m1 := try Model.New(a, 5, 3000)
                var m2 := try Model.New(a, 5, 3000)
                o1 := try Run(a, &before, inputs[..], mut m1)
                o2 := try Run(a, &g, inputs[..], mut m2)
                Assert(o1.kind != OutcomeKind.Malformed && RngSame(&o1, &o2))
            }
        }
    }
}

test "L7-10 hoisting: one preheader check of kind Hoist, exiting at the loop entry; zero-trip loops pass" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    lengths := helios_ir.LocSet.Lengths()
    before := RngParse(a, RngHoistText)
    var g := RngParse(a, RngHoistText)
    proofs := try BceRun(a, mut g, DefaultStepBudget)
    Assert(proofs.Len() == 1 && proofs[0].kind == BceProofKind.Hoist && RngChecks(&g) == 0)
    guard := proofs[0].hoisted
    Assert(g.Op(guard) == helios_ir.Op.Guard && g.NodeAt(guard).check == helios_ir.CheckKind.Hoist && g.NodeAt(guard).block == 0)
    // The guard takes the check's site (fs0's offset 4) and the loop entry's state (fs1 with the phi read on entry).
    site := g.SiteOf(guard)
    Assert(site.code == 0 && site.offset == 4)
    fs := g.FrameStateAt(g.NodeAt(guard).frame_state)
    Assert(fs.offset == 2 && g.FrameStateValue(g.NodeAt(guard).frame_state, 4) == RngFind(&g, helios_ir.Op.ConstInt32, 0))
    for len in [u64(0), 3, 8] {
        for n in [i32(-5), 0, 1, 3, 8] {
            o1 := try RngRunLen(a, &before, HtObj(9), n, len, lengths)
            o2 := try RngRunLen(a, &g, HtObj(9), n, len, lengths)
            if n <= 0 || u64(Trunc[u32](n)) <= len {
                // Every original check passes (or none runs): the hoisted one passes too.
                Assert(o1.kind == OutcomeKind.Returned && o1.Same(&o2))
            } else {
                // The original exits at i = len with Bounds; the hoisted check exits before the loop with Hoist, at the
                // header's offset, i = 0.
                Assert(o1.kind == OutcomeKind.Exited && o1.check == helios_ir.CheckKind.Bounds)
                Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.Hoist && o2.frames.Len() == 1 && o2.frames[0].offset == 2)
            }
        }
    }
    // Without a Poll (no entry frame state) the check stays in the loop.
    var nopoll := try RngParseWith(a, RngHoistText, "v20 = Poll:- {0x0} @fs1", "v20 = ConstInt32:I32")
    Assert((try BceRun(a, mut nopoll, DefaultStepBudget)).Len() == 0 && RngChecks(&nopoll) == 1)
}

test "L7-10 stepped with budget 1 equals unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for text in [RngIvText, RngHoistText, RngAbcdText] {
        var g1 := RngParse(a, text)
        var g2 := RngParse(a, text)
        p1 := try BceRun(a, mut g1, 1)
        p2 := try BceRun(a, mut g2, DefaultStepBudget)
        Assert(p1.Len() == p2.Len() && (try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
        for i in 0..p1.Len() {
            Assert(p1[i].kind == p2[i].kind && p1[i].check == p2[i].check)
        }
    }
}

test "L7-10 J35: the pass removes the check but never the Cage's mask or clamp" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := RngParse(a, RngMaskText)
    masks := RngCount(&g, helios_ir.Op.CageMask)
    clamps := RngCount(&g, helios_ir.Op.IndexClamp)
    proofs := try BceRun(a, mut g, DefaultStepBudget)
    Assert(proofs.Len() == 1 && proofs[0].kind == BceProofKind.Interval && RngChecks(&g) == 0)
    Assert(RngCount(&g, helios_ir.Op.CageMask) == masks && RngCount(&g, helios_ir.Op.IndexClamp) == clamps && masks == 1 && clamps == 1)
}

test "L7-10 an exit test that does not dominate the latch keeps the check (the index may wrap past it)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := RngParse(a, RngSkipTestText)
    var g := RngParse(a, RngSkipTestText)
    proofs := try BceRun(a, mut g, DefaultStepBudget)
    Assert(proofs.Len() == 0 && RngChecks(&g) == 1)
    Assert(try RngSameOnLengths(a, &before, &g, helios_ir.LocSet.Lengths()))
}

const RngChainAbcdText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v14 = Param:T #0x5
      v4 = UnboxInt32:I32 v14
      v5 = ConstInt32:I32
      v6 = Int32Lt:B v4, v5
      Branch v6 -> b3, b1
    b1 <- b0:
      v7 = Int32Lt:B v4, v3
      Branch v7 -> b2, b3
    b2 <- b1:
      v8 = CheckBounds:- v4, v2 !Bounds @fs0
      v9 = BoxInt32:T v4
      Return v9
    b3 <- b0, b1:
      v10 = BoxInt32:T v5
      Return v10
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

const RngNestedPollText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v14 = Param:T #0x5
      v3 = UnboxInt32:I32 v14
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #0x2
      Jump -> b1
    b1 <- b0, b4:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b5
    b2 <- b1, b3:
      v15 = Phi:I32 v4, v16
      v17 = Int32Lt:B v15, v6
      Branch v17 -> b3, b4
    b3 <- b2:
      v20 = Poll:- {0x0} @fs1
      v16 = Int32Add:I32 v15, v5
      Jump -> b2
    b4 <- b2:
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b5 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    fs1 = 0 2 - - [v0, v0, v0, v0, v15]
    """

test "L7-10 adversarial BCE regressions: chained ABCD, 0-input Phi, wrong rep, inner Poll, word-0 header, script Call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    lengths := helios_ir.LocSet.Lengths()
    // 1. Chained refinement (`i >= 0` then `i < u32_to_i32(len)`) proves `CheckBounds(i, len)` via ABCD.
    before_c := RngParse(a, RngChainAbcdText)
    var chain := RngParse(a, RngChainAbcdText)
    cp := try BceRun(a, mut chain, DefaultStepBudget)
    Assert(cp.Len() == 1 && cp[0].kind == BceProofKind.Abcd && RngChecks(&chain) == 0)
    Assert(try RngSameOnLengths(a, &before_c, &chain, lengths))
    // 2. Malformed 0-input Phi never proves vacuously true in ABCD.
    var zphi := helios_ir.Graph.New(a)
    zb := try zphi.AddBlock()
    z_p := try zphi.AddPhi(zb, helios_ir.Rep.Int32)
    z_len := try zphi.AddImm(zb, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    z_cb := try zphi.Add(zb, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [z_p, z_len][..])
    _ = try zphi.SetReturn(zb, z_p)
    Assert(z_cb != helios_ir.NoNode && (try BceRun(a, mut zphi, DefaultStepBudget)).Len() == 0 && RngChecks(&zphi) == 1)
    // 3. Word64 constant used as length of CheckBounds is rejected cleanly (no truncation unsoundness).
    var wlen := helios_ir.Graph.New(a)
    wb := try wlen.AddBlock()
    w_i := try wlen.AddImm(wb, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    w_l := try wlen.AddImm(wb, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x1_0000_0005, helios_ir.NoInputs)
    _ = try wlen.Add(wb, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [w_i, w_l][..])
    _ = try wlen.SetReturn(wb, w_i)
    Assert((try BceRun(a, mut wlen, DefaultStepBudget)).Len() == 0 && RngCount(&wlen, helios_ir.Op.CheckBounds) == 1)
    wfacts := try BceFacts.Build(a, &wlen)
    var wsearch := try BceSearch.New(a, wlen.NodeCount())
    Assert(!(try wsearch.Prove(&wfacts, &wlen, BceBounds(index: w_i, length: w_l, split: false))))
    // 4. Nested loop: only the inner loop carries a Poll, so the outer check must NOT hoist.
    var nested := RngParse(a, RngNestedPollText)
    Assert((try BceRun(a, mut nested, DefaultStepBudget)).Len() == 0 && RngChecks(&nested) == 1)
    // 5. LoadField word-0 (< 8) is never reused across a Poll, while regular length reload across an empty-locs Poll still proves.
    poll_base := try RngReloadText.Replace(a, "LOCS", "0x200000000000000")
    var poll_ok := try RngParseWith(a, poll_base, "BODY", "v20 = Poll:- {0x0}")
    Assert((try BceRun(a, mut poll_ok, DefaultStepBudget)).Len() == 1 && RngChecks(&poll_ok) == 0)
    hdr_text := try poll_base.Replace(a, "#0x10", "#0x4")
    var hdr_bad := try RngParseWith(a, hdr_text, "BODY", "v20 = Poll:- {0x0}")
    Assert((try BceRun(a, mut hdr_bad, DefaultStepBudget)).Len() == 0 && RngChecks(&hdr_bad) == 1)
    // 6. A Call with CallMayRunScript invalidates reloads even if its LocSet was narrowed to empty.
    var script_call := try RngParseWith(a, poll_base, "BODY", "v20 = CallRuntime:T v0 #0x3 {0x0}")
    call_nd := RngFind(&script_call, helios_ir.Op.CallRuntime, 0)
    try script_call.SetFlags(call_nd, helios_ir.CallMayRunScript)
    Assert((try BceRun(a, mut script_call, DefaultStepBudget)).Len() == 0 && RngChecks(&script_call) == 1)
}
