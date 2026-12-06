// Why: The `helios_ir` text printer and parser must round-trip printed graphs identically, preserve interpreter outcomes, report accurate error line numbers, and never panic on malformed or mutated input.
// What: `HtSample`, `HtMalformedCorpus`, `HtMutationBytes`, `HtFailLine`, `HtFailsAt`, `HtMutated`, `HtParseRunPrint`, and 5 `test` blocks covering round-trips, interpreter parity, line-numbered errors, malformed corpus, and mutation testing.
// How: Parses and prints builder-constructed and text graphs, validates line numbers on bad inputs, and runs truncations and single-byte mutations across `HtSample` without panicking.

import helios_ir
import layout

// A graph with a loop, a detached node, a two-frame state, a check with its own site, call flags, a location set,
// a switch, an effect override and a sentinel return: every attribute the form has.
const HtSample: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32
      v3 = CallRuntime:T v0 #0x3 %0x3 {0x100000000000000} @fs1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v7
      v5 = Int32Lt:B v4, v1
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Guard:- v5 !Hoist @fs0 ^0:12
      v7 = Int32Add:I32 v4, v9
      Jump -> b1
    b3 <- b1:
      v8 = BoxInt32:T v4 ~Read
      Switch v1 -> b4, b4, b5 [5, 6]
    b4 <- b3, b3:
      Return v8
    b5 <- b3:
      ReturnSentinel #0x1
    floating:
      v9 = ConstInt32:I32 #0x1
    fs0 = 0 4 - - [v0, v0, v0, v0, v4, -]
    fs1 = 1 0 fs0 2 [v0, v0, v0, v0]
    """

test "L7-31 text form: printing a parsed graph gives the same text, and it parses again" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    g := ParseGraph(&arena, HtSample) else { Panic("the sample does not parse") }
    once := try PrintGraph(&arena, &g)
    g2 := ParseGraph(&arena, once) else { Panic("the printed sample does not parse") }
    twice := try PrintGraph(&arena, &g2)
    Assert(once == twice)
    // The sample's attributes survive: the phi's operands follow its edges, the site and the flags are kept.
    Assert(g.BlockCount() == 6 && g.Preds(4).Len() == 2 && g.Preds(1).Len() == 2)
    phi := g.FirstPhi(1)
    Assert(g.Op(g.Input(phi, 1)) == helios_ir.Op.Int32Add)
    Assert(once.Has("^0:12") && once.Has("%0x3") && once.Has("~Read") && once.Has("[5, 6]") && once.Has("fs1 = 1 0 fs0 2"))
    // A call's flags are printed only when they differ from a fresh call's (every flag): both texts parse alike.
    plain := ParseGraph(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = CallRuntime:T v0\n  Return v1\n") else { Panic("no parse") }
    all := ParseGraph(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = CallRuntime:T v0 %0xf\n  Return v1\n") else { Panic("no parse") }
    none_ := ParseGraph(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = CallRuntime:T v0 %0x0\n  Return v1\n") else { Panic("no parse") }
    Assert(plain.NodeAt(1).flags == helios_ir.CallAll && all.NodeAt(1).flags == helios_ir.CallAll && none_.NodeAt(1).flags == 0)
    Assert((try PrintGraph(&arena, &plain)) == (try PrintGraph(&arena, &all)) && (try PrintGraph(&arena, &none_)).Has("%0x0"))
}

test "L7-31 text form: a graph built with the builders prints, parses and runs to the same outcomes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var built := helios_ir.Graph.New(&arena)
    try HtSumLoop(mut built, true)
    text := try PrintGraph(&arena, &built)
    parsed := ParseGraph(&arena, text) else { Panic("a printed graph does not parse") }
    Assert(text == try PrintGraph(&arena, &parsed))
    for n in [0, 3, 50] {
        x := try HtRunOn(&arena, &built, [HtW(Trunc[i32](n)), HtW(0)][..])
        y := try HtRunOn(&arena, &parsed, [HtW(Trunc[i32](n)), HtW(0)][..])
        Assert(x.Same(&y))
    }
    // A failing check's exit too: its frames are compared value by value.
    var chk := helios_ir.Graph.New(&arena)
    try HtRematExit(mut chk, HtW(4))
    ctext := try PrintGraph(&arena, &chk)
    cparsed := ParseGraph(&arena, ctext) else { Panic("a printed exit graph does not parse") }
    a := try HtRunOn(&arena, &chk, [HtW(1), HtW(0)][..])
    b := try HtRunOn(&arena, &cparsed, [HtW(1), HtW(0)][..])
    Assert(a.kind == OutcomeKind.Exited && a.Same(&b))
}

// The line a parse of `text` fails at (0: no line, the text has no block), or none when it parses.
HtFailLine(a: &Arena, text: str): ?u32 {
    _ = ParseGraph(a, text) else e {
        return match e {
            TextError(line) { some(line) }
            _ { some(0xFFFF_FFFF) }
        }
    }
    return none
}

// True when parsing `text` fails at line `line`.
HtFailsAt(a: &Arena, text: str, line: u32): bool {
    got := HtFailLine(a, text) else { return false }
    return got == line
}

test "L7-31 text form: a bad line fails with its number" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    Assert(HtFailsAt(a, "b0:\n  Return v0\n", 2))
    Assert(HtFailsAt(a, "b0:\n  v0 = NoSuchOp:T\n  Return v0\n", 2))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:Q\n  Return v0\n", 2))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T\n  v0 = Param:T\n  Return v0\n", 3))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T\n  Jump -> b9\n", 3))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T\n  Return v0\n  Return v0\n", 4))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T @fs3\n  Return v0\n", 2))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T #zz\n  Return v0\n", 2))
    Assert(HtFailsAt(a, "b0:\n  v0 = Param:T\n  Return v0\nfs0 = 0 0 - - [v0]\n", 4))
    Assert(HtFailsAt(a, "  v0 = Param:T\n", 1))
    Assert(HtFailsAt(a, "", 0))
    Assert(HtFailLine(a, "b0:\n  v0 = Param:T\n  Return v0\n").IsNone())
}

// Regression corpus for parser safety: texts that parse into graphs the interpreter once read past (a
// terminator or a store with fewer operands than its op has), each of which must run to `Malformed`.
const HtMalformedCorpus: [5]str = [
    "b0:\n  Return\n",
    "b0:\n  Branch -> b0, b0\n",
    "b0:\n  Switch -> b0 []\n",
    "b0:\n  v0 = StoreTypedArray:- #0xd\n  ReturnSentinel\n",
    "b0:\n  v0 = Param:T #0x4\n  v1 = StoreTypedArray:- v0 #0xd\n  ReturnSentinel\n",
]

test "L7-31 text form: the malformed corpus parses and runs to Malformed, never a panic (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for text in HtMalformedCorpus {
        g := ParseGraph(&arena, text) else { Panic("a corpus text does not parse") }
        params := HtInputs(HtW(2), HtW(0))
        var m := try Model.New(&arena, 1, 200)
        o := try Run(&arena, &g, params[..], mut m)
        Assert(o.kind == OutcomeKind.Malformed && o.why.StartsWith(InterpSentinel))
        _ = try PrintGraph(&arena, &g)
    }
}

test "L7-31 text form: no truncation or byte change of a valid text makes the parser panic (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    bytes := HtSample.AsBytes()
    // Every prefix.
    for n in 0..bytes.Len() {
        var scratch := try Arena.NewIn(arena.Alloc())
        defer scratch.Free()
        s := str.From(bytes[0..n]) else { continue }
        _ = ParseGraph(&scratch, s) else { helios_ir.Graph.New(&scratch) }
    }
    // Every byte replaced by, and every position given, each byte that matters to the form, and every byte deleted.
    for i in 0..bytes.Len() + 1 {
        for r in HtMutationBytes {
            try HtParseRunPrint(&arena, HtMutated(&arena, bytes, i, r, 0))
            try HtParseRunPrint(&arena, HtMutated(&arena, bytes, i, r, 1))
        }
        try HtParseRunPrint(&arena, HtMutated(&arena, bytes, i, 0, 2))
    }
}

// The bytes the mutation test puts into the sample: the form's punctuation and name letters, digits that make names
// collide or overflow, op and attribute starts, and a blank.
const HtMutationBytes: [24]u8 = [
    0x2D, 0x76, 0x62, 0x66, 0x30, 0x31, 0x39, 0x5B, 0x5D, 0x40, 0x0A, 0x2C, 0x3A, 0x3D, 0x23, 0x21, 0x25, 0x7B, 0x7D,
    0x7E, 0x5E, 0x3E, 0x20, 0x78,
]

// The sample with byte `at` replaced by `r` (`how` 0), `r` inserted at `at` (1), or byte `at` deleted (2); out of
// range positions leave it whole. Lives in `a`.
HtMutated(a: &Arena, bytes: []u8, at: int, r: u8, how: int): []u8 from a, bytes {
    var out := List[u8].New(a)
    for i, b in bytes {
        if i == at {
            if how == 1 {
                out.Push(r) else { return bytes }
            }
            if how == 0 {
                out.Push(r) else { return bytes }
                continue
            }
            if how == 2 {
                continue
            }
        }
        out.Push(b) else { return bytes }
    }
    if at == bytes.Len() && how == 1 {
        out.Push(r) else { return bytes }
    }
    return out.Done()[..]
}

// Parses `bytes` in a scratch arena; any valid parse prints and runs without panicking.
HtParseRunPrint(arena: &Arena, bytes: []u8): layout.CompileError!void {
    var scratch := Arena.NewIn(arena.Alloc()) else { fail helios_ir.LimitError() }
    defer scratch.Free()
    s := str.From(bytes) else { return }
    match ParseGraph(&scratch, s) {
        ok(g) {
            params := HtInputs(HtW(2), HtW(0))
            var m := try Model.New(&scratch, 1, 200)
            _ = try Run(&scratch, &g, params[..], mut m)
            text := try PrintGraph(&scratch, &g)
            // What the printer writes parses again.
            // INVARIANT HT-TEST: a test helper's assertion; reached only from test blocks.
            _ = ParseGraph(&scratch, text) else { Panic("a printed graph does not parse") }
        }
        err(_) {}
    }
}
