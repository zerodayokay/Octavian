// Why: Exercises `FuzzParse` and validates that its SIMD-vs-scalar differential checks, stack-budget checks, and fixed heap bounds are non-vacuous.
// What: `test "parse"`, `LateOnSpace`, `BlindToNewline`, and unit tests for scanner-drift detection, 4 KiB nest overflow, and heap bounds.
// How: Constructs adversarial 4 KiB shapes and planted buggy scanners to confirm `FuzzParse` catches drift and fits within `ParseHeapBytes`.

import std.testing

test "parse" {
    testing.Fuzz(FuzzParse)
}

// A scanner that stops one byte late on whitespace, testing differential drift detection.
LateOnSpace(src: []u8, offset: int, kind: ScanStopKind): int {
    at := ScanNextScalar(src, offset, kind)
    if kind == ScanStopKind.StopNonSpace && at < src.Len() {
        return at + 1
    }
    return at
}

// A scanner that misses a line terminator inside a comment.
BlindToNewline(src: []u8, offset: int, kind: ScanStopKind): int {
    if kind == ScanStopKind.StopLineComment {
        return ScanNextScalar(src, offset, ScanStopKind.StopNonIdent)
    }
    return ScanNextScalar(src, offset, kind)
}

const LexSamples: [6]str = [
    "var a = 1;   b\t= `x${ y }z` + /re[/]x/g; // tail\n c",
    "#!/usr/bin/env node\nx /* a * b \n */ <!-- html\n--> y",
    "'s\\'q' \"d\\\"q\" `t\\`${ {a: 1} }` 0x1F_FF 1e-7 9n",
    "\u{2028}\u{2029}caf\u{E9} \u{FEFF}\r\n\r\nx",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa                                  bbbbbbbbbbbbbbbb",
    "} ` @ \\u{zz} '\n 08 /",
]

test "parse: F1's comparison agrees for both vector widths and catches a planted scanner drift" (sys: &System) {
    a := sys.arena
    for s in LexSamples {
        for goal in FuzzGoals {
            Assert(SameTokens(a, s.AsBytes(), goal, ScanNextScalar, ScanNext16).Must())
            Assert(SameTokens(a, s.AsBytes(), goal, ScanNextScalar, ScanNext32).Must())
            Assert(SameTokens(a, s.AsBytes(), goal, ScanNextScalar, SelectScanner()).Must())
        }
    }
    Assert(!SameTokens(a, LexSamples[0].AsBytes(), LexGoal.Div, ScanNextScalar, LateOnSpace).Must())
    Assert(!SameTokens(a, LexSamples[1].AsBytes(), LexGoal.Div, ScanNextScalar, BlindToNewline).Must())
}

// `count` copies of `unit` in `a`.
Repeated(a: &Arena, unit: str, count: int): OutOfMemory![]u8 from a {
    u := unit.AsBytes()
    var out := try a.Slice[u8](u.Len() * count)
    for i in 0..count {
        (mut out[i * u.Len()..(i + 1) * u.Len()]).CopyFrom(u)
    }
    return out[..]
}

test "parse: a 4 KiB nest ends the tight parse in CT1.8's RangeError, and a budget changes nothing else" (sys: &System) {
    a := sys.arena
    tight := TightOptions().Must()
    for opener in ["(", "[", "{", "a=>", "!", "x?"] {
        deep := Repeated(a, opener, 4096 / opener.Len()).Must()
        v := ParseVerdict(a, deep, SourceKind.Script, ParseGoal.ScriptGoal, tight).Must()
        Assert(IsStackOverflow(&v))
        full := ParseVerdict(a, deep, SourceKind.Script, ParseGoal.ScriptGoal, ParseOptions.Default()).Must()
        Assert(BudgetOnlyAddsRangeError(full, v))
    }
    // Under the full budget these nests parse to the end of the input, so the two budgets do differ.
    for opener in ["{", "!", "x?"] {
        full := ParseVerdict(a, Repeated(a, opener, 4096 / opener.Len()).Must(), SourceKind.Script, ParseGoal.ScriptGoal, ParseOptions.Default()).Must()
        Assert(!IsStackOverflow(&full))
    }
    // A shallow source gives the same verdict under both budgets.
    ok := "function f(a) { return [a, { b: (1) }] }".AsBytes()
    full := ParseVerdict(a, ok, SourceKind.Script, ParseGoal.ScriptGoal, ParseOptions.Default()).Must()
    v := ParseVerdict(a, ok, SourceKind.Script, ParseGoal.ScriptGoal, tight).Must()
    Assert(full.end == ParseFuzzEnd.Clean && v.end == ParseFuzzEnd.Clean)
    // The comparison refuses a tighter budget that succeeds where the full one ran out, or finds another error.
    overflow := ParseFuzzVerdict(end: ParseFuzzEnd.Syntax, lex_kind: LexErrorKind.UnexpectedChar, parse_kind: ParseErrorKind.StackOverflow, pos: 9)
    other := ParseFuzzVerdict(end: ParseFuzzEnd.Syntax, lex_kind: LexErrorKind.UnexpectedChar, parse_kind: ParseErrorKind.UnexpectedToken, pos: 3)
    Assert(!BudgetOnlyAddsRangeError(overflow, full))
    Assert(!BudgetOnlyAddsRangeError(full, other))
}

// 4,096-byte inputs (maximum fuzz input size) of the shapes that stress parser arena memory the
// most memory: dense real code, many tiny statements, nested function bodies, and every lexical error at once.
// Worst-case arena peaks for 4,096-byte inputs: nested arrows ~2.9 MB,
// nested arrow and function bodies 1 to 2.1 MB, 2,048 statements ~1.1 MB.
const HeavyUnits: [7]str = [
    "function f(a, {b, c: [d, ...e]} = {}) { let x = a?.b ?? `t${d}`; for (const k of e) x += k; return x }\n",
    "a;",
    "a=>",
    "()=>{",
    "function f(){",
    "class A{m(){",
    "'\\u{zz}\" `${ /re/ #",
]

test "parse: the fuzzer's worst 4 KiB inputs fit the target's fixed heap" (sys: &System) {
    a := sys.arena
    for unit in HeavyUnits {
        data := Repeated(a, unit, 4096 / unit.Len()).Must()
        ParseOnHeap[ParseHeapBytes](data).Must()
    }
}
