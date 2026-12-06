// Why: Verifies that deeply nested expressions, statements, patterns, and left-deep chains hit `StackOverflow` `RangeError` rather than crashing.
// What: `Repeat`, `ParsesOrRangeError`, `FailsWithRangeError`, `OptionsWithBudget`, and depth-limit unit tests.
// How: Constructs deeply nested inputs and tests both bounded `StackGuard` limits and large left-deep chains across parsing, body analysis, and scope resolution.

import oct_heap.cx
import std.runtime

// `head` + `count` copies of `unit` + `tail`, as source text.
Repeat(a: &Arena, head: str, unit: str, count: int, tail: str): str from a {
    var buf := List[u8].New(a)
    PushStr(mut buf, head) else { return "" }
    for _ in 0..count {
        PushStr(mut buf, unit) else { return "" }
    }
    PushStr(mut buf, tail) else { return "" }
    return str.From(buf.Done()[..]) else { "" }
}

PushStr(buf: mut List[u8], s: str): OutOfMemory!void {
    for c in s.AsBytes() {
        try buf.Push(c)
    }
}

// The source parses, or fails with `StackOverflow` (`RangeError`).
ParsesOrRangeError(a: &Arena, text: str, opts: ParseOptions): bool {
    _ = ParseScript(a, "deep.js", text, opts) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) { return k == ParseErrorKind.StackOverflow }
            _ { return false }
        }
    }
    return true
}

FailsWithRangeError(a: &Arena, text: str, opts: ParseOptions): bool {
    _ = ParseScript(a, "deep.js", text, opts) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) { return k == ParseErrorKind.StackOverflow }
            _ { return false }
        }
    }
    return false
}

// Options whose stack limit leaves `budget` bytes of stack below the caller's
// frame: the test sets `cx.stack_limit` as the agent start does, then hands it
// to the parser.
OptionsWithBudget(budget: uint): ParseOptions {
    var c := cx.NewCx()
    lo := runtime.StackBounds().lo
    rem := runtime.StackRemaining()
    var opts := ParseOptions.Default()
    c.stack_limit = u64(lo + rem - budget) - u64(opts.stack_reserve)
    opts.stack_limit = c.stack_limit
    return opts
}

test "CT1.8: a stack limit set in cx gives a RangeError on deep expression, statement and pattern nesting" (sys: &System) {
    a := sys.arena
    opts := OptionsWithBudget(256 << 10)
    // Shallow sources parse under the same limit.
    ok := ParseScript(a, "ok.js", "function f(a) { return [a, { b: (1) }]; }", opts) else {
        Assert(false)
        return
    }
    Assert(ok.canonical_error.IsNone())
    // Expressions, statements and patterns nested far beyond 256 KiB of frames.
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "(", 100_000, "1"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "", "{ ", 100_000, ""), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "", "if (x) ", 100_000, ";"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "let ", "[", 100_000, "a"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "() => ", 100_000, "1"), opts))
    // Each recursion the parser has is checked: unary chains, `new` chains,
    // right-associative `**`, nested members, `yield` chains, class heritage.
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "!", 100_000, "1"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "new ", 100_000, "X"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "x = 1", " ** 1", 100_000, ""), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "a[", 100_000, "1"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "function* g() { ", "yield ", 100_000, "1 }"), opts))
    Assert(FailsWithRangeError(a, Repeat(a, "x = ", "class extends ", 100_000, "B {}"), opts))
    Assert(ParseErrorKind.StackOverflow.IsRangeError())
}

test "CT1.8: long left-deep chains reach no fatal overflow in parse, body analysis or scope analysis" (sys: &System) {
    a := sys.arena
    opts := ParseOptions.Default()
    Assert(ParsesOrRangeError(a, Repeat(a, "x = 1", " + 1", 200_000, ";"), opts))
    Assert(ParsesOrRangeError(a, Repeat(a, "x = a", ".b", 200_000, ";"), opts))
    Assert(ParsesOrRangeError(a, Repeat(a, "x = a", "(1)", 200_000, ";"), opts))
    Assert(ParsesOrRangeError(a, Repeat(a, "if (a) b();", " else if (a) b();", 100_000, ""), opts))
    // An arrow's parameter defaults are walked when copied into the arrow's body.
    Assert(ParsesOrRangeError(a, Repeat(a, "f = (p = 1", " + 1", 200_000, ") => p;"), opts))
    // A long chain inside a closure: scope analysis walks it.
    Assert(ParsesOrRangeError(a, Repeat(a, "function g(v) { return () => v", " + v", 200_000, "; }"), opts))
}
