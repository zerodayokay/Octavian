// Why: Verifies linear-time automaton execution on pathological backtracking patterns and poll/resume over moved bytes.
// What: Four `test` blocks checking linear step growth on `testdata/regex/pathological.txt`, poll cadence, and empty-thread polling.
// How: Compares step counts at two input sizes (`n` and `4n`) within a 2x linearity band and checks mid-search buffer moves.

import oct_object.string
import std.build

/// The table of known pathological backtracking cases with their sources (`oct_exec`'s testdata/regex/).
const Table: []u8 = build.File("testdata/regex/pathological.txt")

/// One row of the table.
struct Case {
    pattern: []u8
    flags: []u8
    head: []u8
    unit: []u8
    tail: []u8
}

/// Field `k` of tab-separated line `line`, or empty.
Field(line: []u8, k: int): []u8 from line {
    var start := 0
    var n := 0
    for i in 0..line.Len() + 1 {
        if i == line.Len() || line[i] == 0x09 {
            if n == k {
                return line[start..i]
            }
            n += 1
            start = i + 1
        }
    }
    return line[0..0]
}

CaseOf(line: []u8): Case from line {
    return Case(pattern: Field(line, 0), flags: Field(line, 1), head: Field(line, 2), unit: Field(line, 3), tail: Field(line, 4))
}

/// A subject of about `n` bytes: the head, the unit repeated, the tail.
Subject(a: &Arena, c: &Case, n: int): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    for b in c.head {
        try out.Push(b)
    }
    reps := (n - c.head.Len() - c.tail.Len()) / c.unit.Len()
    for _ in 0..reps {
        for b in c.unit {
            try out.Push(b)
        }
    }
    for b in c.tail {
        try out.Push(b)
    }
    return out.Done()[..]
}

/// The automaton's steps for case `c` on a subject of `n` bytes, searched from the start.
StepsOn(a: &Arena, p: &Program, c: &Case, n: int): OutOfMemory!u64 {
    var f := try a.Sub()
    defer f.Free()
    b := try Subject(&f, c, n)
    var m := try Matcher.New(&f, p)
    _ = RunAll(mut m, p, b, 0, false)
    return m.StepCount()
}

/// Runs linearity check on the table's cases `first .. last` (in file order); returns how many it ran.
CheckRows(a: &Arena, first: int, last: int): CompileError!int {
    var row := 0
    var ran := 0
    var start := 0
    for i in 0..Table.Len() {
        if Table[i] != 0x0A {
            continue
        }
        line := Table[start..i]
        start = i + 1
        if line.Len() == 0 || line[0] == 0x23 {
            continue
        }
        row += 1
        if row - 1 < first || row - 1 >= last {
            continue
        }
        c := CaseOf(line)
        pattern := str.From(c.pattern) else {
            // INVARIANT TEST-REGEX-TABLE: the table is ASCII text; a row that is not fails the test.
            Assert(false)
            continue
        }
        flags := str.From(c.flags) else {
            // INVARIANT TEST-REGEX-TABLE: as above, for the flags column.
            Assert(false)
            continue
        }
        p := try CompileText(a, pattern, flags)
        // INVARIANT TEST-REGEX-LINEAR: every row of the table is an automaton pattern; another fails the test.
        Assert(p.engine == Engine.Automaton)
        small := try StepsOn(a, &p, &c, 1000)
        large := try StepsOn(a, &p, &c, 1000000)
        // At least a step per character (the VM walked the subject), and 1,000 times the input costs between 500
        // and 2,000 times the steps.
        // INVARIANT TEST-REGEX-LINEAR: the VM walked the subject; fewer steps fail the test.
        Assert(small >= 1000)
        // INVARIANT TEST-REGEX-LINEAR: linear growth within a factor of 2 (upper bound); else the test fails.
        Assert(large <= 2000 * small)
        // INVARIANT TEST-REGEX-LINEAR: linear growth within a factor of 2 (lower bound); else the test fails.
        Assert(large >= 500 * small)
        ran += 1
    }
    return ran
}

// The table runs in two test processes, so that neither nears the per-test timeout on a loaded machine.
test "BI11: automaton steps grow linearly on the pathological table, first half (13 9.2)" (sys: &System) {
    Assert(try CheckRows(sys.arena, 0, 7) == 7)
}

test "BI11: automaton steps grow linearly on the pathological table, second half (13 9.2)" (sys: &System) {
    // Exactly the table's other seven rows (14 in all): a row the reader skipped fails here.
    Assert(try CheckRows(sys.arena, 7, 1000) == 7)
}

test "automaton polls every 4,096 steps and resumes over moved bytes (13 9.5)" (sys: &System) {
    a := sys.arena
    p := try CompileText(a, "(?:a|a|a|a|a|a|a|a)*b", "")
    // Every position starts a thread that walks the `a`s; the one starting at the final `b` matches.
    var bytes := List[u8].New(a)
    for _ in 0..20000 {
        try bytes.Push(0x61)
    }
    try bytes.Push(0x21)
    try bytes.Push(0x62)
    first := bytes.Done()
    // A second copy stands for the string after a moving collection: each resume reads the other one.
    second := try a.Slice[u8](first.Len())
    second.CopyFrom(first[..])
    var m := try Matcher.New(a, &p)
    m.Begin(&p, first[..], string.Pos(byte: 0, odd: false), 0, false)
    var polls: u64 = 0
    for {
        b := if polls % 2 == 0 { first[..] } else { second[..] }
        s := m.Run(&p, b)
        if s != Status.Poll {
            Assert(s == Status.Match)
            break
        }
        polls += 1
        // Exactly 4,096 steps between two polls.
        Assert(m.StepCount() == polls * PollSteps)
    }
    Assert(polls > 10)
    Assert(polls == m.StepCount() / PollSteps)
}

test "automaton polls where no thread lives (BI3)" (sys: &System) {
    a := sys.arena
    // `^` with `m` on one long line ending in the required `x`: every position's search thread dies at its
    // assertion.
    p := try CompileText(a, "^x", "m")
    var bytes := List[u8].New(a)
    for _ in 0..20000 {
        try bytes.Push(0x61)
    }
    try bytes.Push(0x78)
    b := bytes.Done()
    var m := try Matcher.New(a, &p)
    m.Begin(&p, b[..], string.Pos(byte: 0, odd: false), 0, false)
    var polls: u64 = 0
    for m.Run(&p, b[..]) == Status.Poll {
        polls += 1
    }
    Assert(polls >= 4)
}
