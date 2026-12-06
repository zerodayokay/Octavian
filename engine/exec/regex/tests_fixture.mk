// Why: Provides shared test helpers for parsing, compiling, and comparing capture results of both regex engines.
// What: Internal fixture helpers (`ParseText`, `CompileParsed`, `CompileText`, `EngineOf`, `Gives`, `Both`, `Matches`, `Finds`, `Bt`, `Repeated`, `SameBytes`).
// How: Wraps `regexp.Parse` and `Runner.Exec` with a simple `TestHost` and checks that both engines agree whenever the automaton accepts a pattern.

import oct_front.prism.regexp
import oct_object.string
import std.simd

/// "Undefined" in an expected capture list.
const U: int = -1

/// The expected captures of no match.
const Miss: [0]int = []

/// What the helpers can fail with: a compile's or a match's errors.
type TestError = OutOfMemory | TooLarge | Interrupted | StepLimit

/// Parses `pattern` with `flags`; the pattern must be valid.
ParseText(a: &Arena, pattern: str, flags: str): OutOfMemory!regexp.ParsedPattern from a {
    return regexp.Parse(a, pattern, flags) else e {
        match e {
            OutOfMemory {
                fail OutOfMemory
            }
            _ {
                // INVARIANT TEST-REGEX-VALID: the tests compile only patterns Prism accepts; a parse error fails it.
                Assert(false)
                fail OutOfMemory
            }
        }
    }
}

/// Compiles parsed `p` for the engine analysis picks, or with `bt` for the backtracker.
CompileParsed(a: &Arena, p: &regexp.ParsedPattern, bt: bool): CompileError!Program from a {
    if bt {
        return try CompileBacktrack(a, p)
    }
    return try Compile(a, p)
}

/// Compiles `pattern` with `flags` for the engine analysis picks.
CompileText(a: &Arena, pattern: str, flags: str): CompileError!Program from a {
    parsed := try ParseText(a, pattern, flags)
    return try CompileParsed(a, &parsed, false)
}

/// The engine analysis picks for `pattern` with `flags`.
EngineOf(a: &Arena, pattern: str, flags: str): CompileError!Engine {
    p := try CompileText(a, pattern, flags)
    return p.engine
}

/// A test host: the subject's bytes, alternating with a second copy after each poll (a moved string), and a count
/// of the polls.
view struct TestHost {
    first: []u8
    second: []u8
    polls: u64
}

impl Host for TestHost {
    Subject(&self): []u8 {
        return if self.polls % 2 == 0 { self.first } else { self.second }
    }

    Poll(mut self): Interrupted!void {
        self.polls += 1
    }
}

/// A host over `b` and a copy of it in `a`.
HostOf(a: &Arena, b: []u8): OutOfMemory!TestHost from a, b {
    copy := try a.Slice[u8](b.Len())
    copy.CopyFrom(b)
    return TestHost(first: b, second: copy[..], polls: 0)
}

/// Runs automaton program `p` over `b` from UTF-16 index `from` to the end of the search, answering every poll.
RunAll(m: mut Matcher, p: &Program, b: []u8, from: u64, sticky: bool): Status {
    m.Begin(p, b, string.Advance(b, string.Pos(byte: 0, odd: false), from), from, sticky)
    for {
        s := m.Run(p, b)
        if s != Status.Poll {
            return s
        }
    }
}

/// True when program `p` searched in `subject` from unit `from` gives the capture slots `want` (pairs of UTF-16
/// indices, `U` for undefined), or no match when `want` is empty.
Gives(a: &Arena, p: &Program, subject: str, from: u64, want: []int): ExecError!bool {
    b := subject.AsBytes()
    var h := try HostOf(a, b)
    var r := try Runner.New(a, p)
    pos := string.Advance(b, string.Pos(byte: 0, odd: false), from)
    if !try r.Exec(p, mut h, pos, from, p.flags.sticky, 0) {
        return want.Len() == 0
    }
    got := r.Captures()
    if got.Len() != want.Len() {
        return false
    }
    for i in 0..got.Len() {
        g: int = if got[i] == NoPos { U } else { Cast[int](got[i]) }
        if g != want[i] {
            return false
        }
    }
    return true
}

/// `Gives` for both engines where both take `pattern`: the backtracker always, the automaton when analysis
/// picks it; with `auto` the automaton must take it.
Both(a: &Arena, pattern: str, flags: str, subject: str, from: u64, want: []int, auto: bool): TestError!bool {
    parsed := try ParseText(a, pattern, flags)
    p := try CompileParsed(a, &parsed, false)
    if auto {
        // INVARIANT TEST-REGEX-AUTOMATON: these tests match patterns the automaton takes; another fails the test.
        Assert(p.engine == Engine.Automaton)
    }
    bt := try CompileParsed(a, &parsed, true)
    if !try Gives(a, &bt, subject, from, want) {
        return false
    }
    return p.engine != Engine.Automaton || try Gives(a, &p, subject, from, want)
}

/// An automaton pattern searched from unit `from`, the backtracker agreeing.
Matches(a: &Arena, pattern: str, flags: str, subject: str, from: u64, want: []int): TestError!bool {
    return try Both(a, pattern, flags, subject, from, want, true)
}

/// `Matches` from the start of the subject.
Finds(a: &Arena, pattern: str, flags: str, subject: str, want: []int): TestError!bool {
    return try Both(a, pattern, flags, subject, 0, want, true)
}

/// Any pattern from the start of the subject: the backtracker, and the automaton too when it takes the pattern.
Bt(a: &Arena, pattern: str, flags: str, subject: str, want: []int): TestError!bool {
    return try Both(a, pattern, flags, subject, 0, want, false)
}

/// `open` `n` times, then `mid`, then `close` `n` times.
Repeated(a: &Arena, open: str, n: int, mid: str, close: str): OutOfMemory!str from a {
    var t := Text.New(a)
    for _ in 0..n {
        try t.Push(open)
    }
    try t.Push(mid)
    for _ in 0..n {
        try t.Push(close)
    }
    return t.Done()
}

/// True when `b` holds the bytes of `s`.
SameBytes(b: []u8, s: str): bool {
    return simd.Equal(b, s.AsBytes())
}
