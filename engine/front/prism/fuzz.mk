// Why: Provides the `parse` fuzz target verifying lexer SIMD/scalar parity, panic-free parsing, valid error offsets, and bounded-stack behavior.
// What: `FuzzParse` and stack-budgeted parse/lex consistency helpers (`CheckParse`, `SameTokens`, `ParseVerdict`, `BudgetOnlyAddsRangeError`).
// How: Runs each up-to-4 KiB input first on a 1 MiB stack heap and retries on a 4 MiB heap on OOM, asserting SIMD and scalar lexers match and tighter stack budgets only introduce `StackOverflow` `RangeError`.

import std.mem
import std.runtime

// The fixed heap under one input's arena. Mk's fuzzer feeds at most 4,096 bytes an input
// (whose worst shapes peak near 2.9 MB; `tests_fuzz.mk` enforces this bound).
// The array lives on the caller's stack (`mk test` runs on Main's 16 MiB stack,
// so the fuzz driver must invoke it on an equally large stack).
const ParseHeapBytes = 4 << 20

// The heap tried first: 4 KiB of dense code peaks near 0.54 MB, so only nests of function bodies pay for zeroing
// ParseHeapBytes, and for running the input again.
const ParseSmallHeapBytes = 1 << 20

// The native stack the tight parse may use beyond its caller's frame: little enough that a 4,096-byte input of
// nested brackets crosses it to trigger `StackOverflow` `RangeError` on fuzz-sized inputs while allowing ordinary code:
// one level of parentheses costs roughly 10 KB of stack (~1,679 levels fill 16 MiB),
// so 256 KiB holds roughly 25 levels.
const TightStackBudget: uint = 256 << 10

/// Fuzz target body of `parse`. Any bytes are lexed under every lexical goal with
/// the vector layer's scanners and with the scalar-only reference, which must give the same tokens, errors and
/// line table; then parsed as a Script and as a Module, ending in a unit or an error whose offsets lie in
/// the source, never a panic; and parsed again as a Script under a stack budget a 4 KiB nest crosses, which may
/// change the outcome only to `StackOverflow` (`RangeError`), never to another error or to a success.
export FuzzParse(data: []u8) {
    // A full small heap runs the input again on the large one; a full large heap ends it early, and the checks made
    // so far stand (tests_fuzz.mk holds the worst inputs to the large heap).
    ParseOnHeap[ParseSmallHeapBytes](data) else {
        ParseOnHeap[ParseHeapBytes](data) else {}
    }
}

// Runs CheckParse on `data` in an arena over a fixed heap of N bytes in this frame.
ParseOnHeap[const N: int](data: []u8): OutOfMemory!void {
    var scratch: [N]u8 = [0; N]
    fh := mem.FixedHeap.New(mut scratch[0..N])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()
    try CheckParse(&a, data)
}

// Runs every check of FuzzParse on `data` in `a`.
CheckParse(a: &Arena, data: []u8): OutOfMemory!void {
    for goal in FuzzGoals {
        // INVARIANT parse-fuzz-f1: ScanNext16 and ScanNext32 stop where the scalar reference stops, so the tokens agree
        Assert(try SameTokens(a, data, goal, ScanNextScalar, ScanNext16))
        // INVARIANT parse-fuzz-f1: as above, for the 32-lane scanner
        Assert(try SameTokens(a, data, goal, ScanNextScalar, ScanNext32))
    }
    script := try ParseVerdict(a, data, SourceKind.Script, ParseGoal.ScriptGoal, ParseOptions.Default())
    _ = try ParseVerdict(a, data, SourceKind.Module, ParseGoal.ModuleGoal, ParseOptions.Default())
    // TypeScript's grammar and its speculation run over every input too (G1: no input reaches a panic).
    _ = try ParseVerdict(a, data, SourceKind.TypeScript, ParseGoal.ScriptGoal, ParseOptions.Default())
    tight := TightOptions() else {
        return
    }
    deep := try ParseVerdict(a, data, SourceKind.Script, ParseGoal.ScriptGoal, tight)
    // INVARIANT parse-fuzz-budget: a stack budget decides only whether `StackOverflow` (`RangeError`) ends the parse
    Assert(BudgetOnlyAddsRangeError(script, deep))
}

// Every lexical goal: the goal decides which scans run (regular expressions, template continuations, the
// hashbang), and each goal is lexed over the whole input in turn.
const FuzzGoals: [5]LexGoal = [
    LexGoal.Div,
    LexGoal.RegExp,
    LexGoal.TemplateTail,
    LexGoal.RegExpOrTemplateTail,
    LexGoal.HashbangOrRegExp,
]

// What one call of NextToken gave: a token, or a lexical error's kind and offset.
struct FuzzLexStep {
    tok: Token
    failed: bool
    kind: LexErrorKind
    pos: u32
}

// The next step of `lx` under `goal`; fails only for want of memory.
FuzzNextStep(lx: mut Lexer, goal: LexGoal): OutOfMemory!FuzzLexStep {
    tok := lx.NextToken(goal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            LexError(kind: k, pos: p) {
                return FuzzLexStep(tok: Token(kind: TokenKind.Eof, flags: 0, start: 0, len: 0, aux: 0), failed: true, kind: k, pos: p)
            }
        }
    }
    return FuzzLexStep(tok: tok, failed: false, kind: LexErrorKind.UnexpectedChar, pos: 0)
}

// Whether two steps are the same token, or the same lexical error at the same offset.
FuzzSameStep(x: &FuzzLexStep, y: &FuzzLexStep): bool {
    if x.failed || y.failed {
        return x.failed && y.failed && x.kind == y.kind && x.pos == y.pos
    }
    return x.tok.kind == y.tok.kind && x.tok.flags == y.tok.flags && x.tok.start == y.tok.start && x.tok.len == y.tok.len && x.tok.aux == y.tok.aux
}

/// Differential lex comparison: lexes `bytes` as a sloppy script under `goal` with one lexer scanning by `want`
/// and one by `got`, step by step to the end, and says whether every token, every lexical error and its offset,
/// every position and the line table agree. After an error both resume one byte past it, so a malformed input
/// still covers every byte. Fails only for want of memory, which its own sub-arena gives back.
SameTokens(a: &Arena, bytes: []u8, goal: LexGoal, want: ScanNextFn, got: ScanNextFn): OutOfMemory!bool {
    var s := try a.Sub()
    defer s.Free()
    var x := try Lexer.NewBytes(&s, bytes, false, false)
    x.scan_fn = want
    var y := try Lexer.NewBytes(&s, bytes, false, false)
    y.scan_fn = got
    for {
        before := x.pos
        sx := try FuzzNextStep(mut x, goal)
        sy := try FuzzNextStep(mut y, goal)
        if !FuzzSameStep(&sx, &sy) || x.pos != y.pos {
            return false
        }
        if sx.failed {
            // The error lies at or after the token's start, so resuming past it always moves on.
            past := int(sx.pos) + 1
            resume := if past > bytes.Len() { bytes.Len() } else if past < x.pos { x.pos } else { past }
            x.pos = resume
            y.pos = resume
        } else if sx.tok.kind == TokenKind.Eof {
            break
        }
        // INVARIANT parse-fuzz-progress: every step but Eof consumes at least one byte, so the parser cannot loop
        Assert(x.pos > before)
    }
    return FuzzSameLines(x.line_builder.entries.Items(), y.line_builder.entries.Items())
}

// Whether two line tables record the same line starts with the same ASCII marks.
FuzzSameLines(x: []LineEntry, y: []LineEntry): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i in 0..x.Len() {
        if x[i].start != y[i].start || x[i].is_ascii != y[i].is_ascii {
            return false
        }
    }
    return true
}

// How a parse ended.
enum ParseFuzzEnd {
    // A unit with no early error.
    Clean
    // A unit whose canonical early error is `parse_kind` at `pos`.
    EarlyError
    // A lexical error `lex_kind` at `pos`.
    Lexical
    // A syntax error, or `StackOverflow`, `parse_kind` at `pos`.
    Syntax
}

// How a parse ended, and the error's kind and offset where one ended it.
struct ParseFuzzVerdict {
    end: ParseFuzzEnd
    lex_kind: LexErrorKind
    parse_kind: ParseErrorKind
    pos: u32
}

// Parses `data` as `kind` with `opts` in a sub-arena of `a` and gives its verdict. Every offset the parse reports
// lies inside the source, and a unit's canonical error is present exactly when it has diagnostics.
ParseVerdict(a: &Arena, data: []u8, kind: SourceKind, goal: ParseGoal, opts: ParseOptions): OutOfMemory!ParseFuzzVerdict {
    var s := try a.Sub()
    defer s.Free()
    src := Source.New(&s, "fuzz.js", data, kind, goal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            // INVARIANT parse-fuzz-len: a fuzz input is at most 4,096 bytes, far below the 4 GiB limit
            SourceTooLarge { Panic("parse fuzz: a fuzz input exceeded the source size limit") }
        }
    }
    n := src.Len()
    unit := ParseSource(&s, src, opts) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            LexError(kind: k, pos: p) {
                // INVARIANT parse-fuzz-pos: a lexical error names an offset inside the source
                Assert(p <= n)
                return ParseFuzzVerdict(end: ParseFuzzEnd.Lexical, lex_kind: k, parse_kind: ParseErrorKind.UnexpectedToken, pos: p)
            }
            ParseError(kind: k, pos: p, phase: _) {
                // INVARIANT parse-fuzz-pos: a syntax error names an offset inside the source
                Assert(p <= n)
                return ParseFuzzVerdict(end: ParseFuzzEnd.Syntax, lex_kind: LexErrorKind.UnexpectedChar, parse_kind: k, pos: p)
            }
        }
    }
    for d in unit.diagnostics {
        // INVARIANT parse-fuzz-pos: every early error's span lies inside the source
        Assert(u64(d.pos) + u64(d.len) <= u64(n))
    }
    early := unit.canonical_error else {
        // INVARIANT parse-fuzz-f8: a unit with diagnostics has a canonical error
        Assert(unit.diagnostics.Len() == 0)
        return ParseFuzzVerdict(end: ParseFuzzEnd.Clean, lex_kind: LexErrorKind.UnexpectedChar, parse_kind: ParseErrorKind.UnexpectedToken, pos: 0)
    }
    return ParseFuzzVerdict(end: ParseFuzzEnd.EarlyError, lex_kind: LexErrorKind.UnexpectedChar, parse_kind: early.kind, pos: early.pos)
}

// Whether `deep`, a parse under a smaller stack budget than `full`'s, differs from it at most by ending in
// RangeError: a tighter budget never succeeds where the full one ran out, and never finds another error.
BudgetOnlyAddsRangeError(full: ParseFuzzVerdict, deep: ParseFuzzVerdict): bool {
    if IsStackOverflow(&deep) {
        return true
    }
    return !IsStackOverflow(&full) && full.end == deep.end && full.lex_kind == deep.lex_kind && full.parse_kind == deep.parse_kind && full.pos == deep.pos
}

IsStackOverflow(v: &ParseFuzzVerdict): bool {
    return v.end == ParseFuzzEnd.Syntax && v.parse_kind == ParseErrorKind.StackOverflow
}

// Options whose stack limit leaves `TightStackBudget` bytes of stack below this frame, matching how tasks set
// `cx.stack_limit`; none where the task's stack bounds are unknown or too small for the budget.
TightOptions(): ?ParseOptions {
    var opts := ParseOptions.Default()
    lo := runtime.StackBounds().lo
    rem := runtime.StackRemaining()
    if lo == 0 || rem < TightStackBudget + opts.stack_reserve {
        return none
    }
    opts.stack_limit = u64(lo + rem - TightStackBudget) - u64(opts.stack_reserve)
    return some(opts)
}
