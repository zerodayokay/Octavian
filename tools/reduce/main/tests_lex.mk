// Why: Tests the reducer tokenizer, structural unit extraction, candidate edits, and panic-freedom on arbitrary prefixes.
// What: `Texts` and six `test` blocks covering lexing, statement/element spans, expression edits, and fuzz/depth safety.
// How: Exercises strings, templates, regexes, nested blocks, prefix truncation, seeded random inputs, and `MaxTemplateNest` bounds.

import std.simd

// Texts is each token's text.
Texts(a: &Arena, text: str into a): List[str] from a {
    toks := Lex(a, text.AsBytes()).Must()
    var out := List[str].New(a)
    for t in toks {
        out.Push(text[t.start..t.end]).Must()
    }
    return out
}

test "the tokenizer: strings, templates, comments, regexes, numbers, punctuators, pairs" (sys: &System) {
    a := sys.arena
    src := "var s = 'a;b' + \"c\\\"d\"; // x;\n/* y; */ t = `p${ {a: 1}.a }q` / 2; r = /a;[/]/g; n = 1.5e-7 >>> 0x1F;"
    w := Texts(a, src)
    want := ["var", "s", "=", "'a;b'", "+", "\"c\\\"d\"", ";", "t", "=", "`p${ {a: 1}.a }q`", "/", "2", ";", "r", "=", "/a;[/]/g", ";", "n", "=", "1.5e-7", ">>>", "0x1F", ";"]
    Assert(w.Len() == want.Len())
    for i, x in want {
        if w[i] != x {
            sys.PrintErr("token {i}: `{g}`, want `{x}`\n", (i, g: w[i], x)) else {}
            Assert(false)
        }
    }
    toks := Lex(a, b"f(a, [b, {c: (d)}]) }").Must()
    Assert(toks[1].pair == 15 && toks[15].pair == 1)
    Assert(toks[4].pair == 14 && toks[7].pair == 13 && toks[10].pair == 12)
    Assert(toks[16].pair == -1)
}

test "statements, blocks and elements are found where a reducer can cut" (sys: &System) {
    a := sys.arena
    text := b"var a = {x: 1, y: [2, 3]};\nif (a) { f(1, 2); } else { g(); }\nfunction h(p, q) { return p; }\nl: for (;;) { break l; }\ndo { a++; } while (a < 3);\nswitch (a) { case 1: { b(); } break; default: c(); }\n"
    toks := Lex(a, text[..]).Must()
    bodies := Bodies(a, text[..], toks).Must()
    // The program, the if's two blocks, h's body, the loop's, the do's,
    // the switch's and the case's; the object literal is not a block.
    Assert(bodies.Len() == 8)
    top := Units(a, text[..], toks, bodies[0]).Must()
    Assert(top.Len() == 6)
    Assert(simd.Equal(text[toks[top[1].lo].start..toks[top[1].hi - 1].end], b"if (a) { f(1, 2); } else { g(); }"))
    Assert(simd.Equal(text[toks[top[4].lo].start..toks[top[4].hi - 1].end], b"do { a++; } while (a < 3);"))
    cut := Removal(text[..], toks, top[0].lo, top[0].hi)
    Assert(cut.start == 0 && text[cut.end - 1] == 0xA && text[cut.end] == 0x69)
    els := Elements(a, text[..], toks).Must()
    var names := List[str].New(a)
    for e in els {
        names.Push(str.From(text[toks[e.lo].start..toks[e.hi - 1].end]).Must()).Must()
    }
    for want in ["x: 1", "y: [2, 3]", "2", "3", "1", "p", "q"] {
        var found := false
        for n in names.Items() {
            if n == want {
                found = true
            }
        }
        Assert(found)
    }
}

test "expression and literal edits" (sys: &System) {
    a := sys.arena
    text := b"x = (a + b * 2) - f(c, 'str');"
    toks := Lex(a, text[..]).Must()
    var edits := List[Edit].New(a)
    Literals(text[..], toks, mut edits).Must()
    var out := List[str].New(a)
    for e in edits.Items() {
        var t := Text.New(a)
        t.Push(str.From(Apply(a, text[..], e).Must()).Must()).Must()
        out.Push(t.Done()).Must()
    }
    for want in ["x = 0 - f(c, 'str');", "x = (a + b * 2) - 0;", "x = (0 + b * 2) - f(c, 'str');", "x = (a + b * 2) - f(c, \"\");", "x = (a + b * 0) - f(c, 'str');"] {
        var found := false
        for got in out.Items() {
            if got == want {
                found = true
            }
        }
        if !found {
            sys.PrintErr("no literal edit gives `{w}`\n", (w: want)) else {}
            Assert(false)
        }
    }
    // `x` is assigned and `f` is called: neither becomes a literal alone.
    for got in out.Items() {
        Assert(got != "0 = (a + b * 2) - f(c, 'str');")
    }
    var ops := List[Edit].New(a)
    OperandEdits(text[..], toks, Span(lo: 3, hi: 8), mut ops).Must()
    Assert(ops.Len() == 4)
    Assert(str.From(Apply(a, text[..], ops[0]).Must()).Must() == "x = (a) - f(c, 'str');")
    Assert(str.From(Apply(a, text[..], ops[1]).Must()).Must() == "x = (b * 2) - f(c, 'str');")
    var un := List[Edit].New(a)
    Unwraps(text[..], toks, mut un).Must()
    Assert(un.Len() == 1 && str.From(Apply(a, text[..], un[0]).Must()).Must() == "x = a + b * 2 - f(c, 'str');")
    Assert(str.From(DropBlankLines(a, b"a\n  \n\nb\n").Must()).Must() == "a\nb\n")
}

// Edits runs every candidate pass over text and applies each edit,
// returning how many it made.
Edits(a: &Arena, text: []u8): int {
    toks := Lex(a, text).Must()
    var edits := List[Edit].New(a)
    for body in Bodies(a, text, toks).Must() {
        for u in Units(a, text, toks, body).Must() {
            edits.Push(Removal(text, toks, u.lo, u.hi)).Must()
            OperandEdits(text, toks, Rhs(text, toks, u), mut edits).Must()
        }
    }
    for e in Elements(a, text, toks).Must() {
        edits.Push(ElementRemoval(text, toks, e)).Must()
        OperandEdits(text, toks, e, mut edits).Must()
    }
    Unwraps(text, toks, mut edits).Must()
    Literals(text, toks, mut edits).Must()
    for e in edits.Items() {
        Assert(e.start >= 0 && e.start <= e.end && e.end <= text.Len() && e.keep_lo <= e.keep_hi && e.keep_hi <= text.Len())
        _ = Apply(a, text, e).Must()
    }
    return edits.Len()
}

test "no prefix of a program makes the tokenizer or an edit leave the text (G1)" (sys: &System) {
    a := sys.arena
    src := "var s = 'a\\'b' + \"c\"; /* c */ // d\nx = /a[/\\]]b\\/c/g.test(s) ? `t${ {a: [1, (2)]}.a }` : y;\nif (s) { f(1, -2 * 3); } else do { g(); } while (0);\nr = / x /; n = 1.5e+7;\nz = /\\"
    bs := src.AsBytes()
    var total := 0
    for n in 0..bs.Len() + 1 {
        var scratch := Arena.New(sys.heap).Must()
        total += Edits(&scratch, bs[..n])
        scratch.Free()
    }
    Assert(total > 0)
    _ = a
}

// The bytes the random texts below are drawn from: JavaScript's quotes,
// brackets, operators, comment and regex starts, escapes and newlines.
const Alphabet = "ab_$0.9e+-*/%=<>!&|^?:;,(){}[]'\"`\\\n #"

test "seeded random texts never make the tokenizer or an edit leave the text (G1)" (sys: &System) {
    alphabet := Alphabet.AsBytes()
    // A 64-bit LCG (Knuth's MMIX constants), seeded, so every run draws the
    // same 3,000 texts of 0 to 63 bytes.
    var s: u64 = 0x2545F4914F6CDD1D
    var total := 0
    for k in 0..3000 {
        _ = k
        var scratch := Arena.New(sys.heap).Must()
        s = s *% 6364136223846793005 +% 1442695040888963407
        n := Cast[int](s >> 58)
        text := scratch.Slice[u8](n).Must()
        for i in 0..n {
            s = s *% 6364136223846793005 +% 1442695040888963407
            text[i] = alphabet[Cast[int]((s >> 33) % Cast[u64](alphabet.Len()))]
        }
        total += Edits(&scratch, text[..])
        scratch.Free()
    }
    Assert(total > 0)
}

test "templates nested past MaxTemplateNest end the text as one token, never past the stack (G1)" (sys: &System) {
    a := sys.arena
    // Nesting a program writes is followed: the template is one token.
    w := Texts(a, "t = `a${`b${c}`}d` + 1;")
    Assert(w.Len() == 6 && w[2] == "`a${`b${c}`}d`" && w[3] == "+")
    // 100,000 levels: without the bound the scan panicked at 40,000.
    var t := Text.New(a)
    t.Push("x = ").Must()
    for i in 0..100_000 {
        _ = i
        t.Push("`${").Must()
    }
    t.Push("1").Must()
    for i in 0..100_000 {
        _ = i
        t.Push("}`").Must()
    }
    t.Push(";\ny = 2;\n").Must()
    text := t.Str().AsBytes()
    toks := Lex(a, text).Must()
    Assert(toks.Len() == 3 && toks[2].kind == TokKind.Template && toks[2].end == text.Len())
    Assert(Edits(a, text) > 0)
}
