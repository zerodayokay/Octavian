// Why: Verifies deterministic count-file parsing, 1% threshold boundary arithmetic, missing/new key handling, and `tests/bench/counts.txt` schema validity.
// What: Five `test` blocks covering `CountVerdictOf`, `ParseCounts`, `CompareCounts`, `CountsFail`, and `tests/bench/counts.txt` cross-checks against `tools/bench/suites.txt`.
// How: Exercises boundary ratios past 2^32, planted hot-loop regressions, and malformed row rejection.

import std.fs

test "PF5's rule: over and under by more than 1%, within at the boundary" {
    Assert(CountVerdictOf(1000, 1000) == CountVerdict.Within)
    Assert(CountVerdictOf(1000, 1010) == CountVerdict.Within)
    Assert(CountVerdictOf(1000, 1011) == CountVerdict.Over)
    Assert(CountVerdictOf(1000, 991) == CountVerdict.Within)
    Assert(CountVerdictOf(1000, 990) == CountVerdict.Under)
    // A count that was zero rises past the rule with its first event.
    Assert(CountVerdictOf(0, 0) == CountVerdict.Within)
    Assert(CountVerdictOf(0, 1) == CountVerdict.Over)
    // Hot-loop counts past 2^32 keep the integer rule exact.
    Assert(CountVerdictOf(3_000_000_000, 3_030_000_000) == CountVerdict.Within)
    Assert(CountVerdictOf(3_000_000_000, 3_030_000_001) == CountVerdict.Over)
}

test "a count file's three row forms parse; other lines are skipped; a malformed count line is reported" (sys: &System) {
    a := sys.arena
    text := "# budgets\nbudget | arith-int | bytecodes | 1000 | L1-91 baseline\ncount | call | bytecodes | 42\nprint output\ncount | op Add | 7\n\n"
    f := ParseCounts(a, text).Must()
    Assert(f.bad.Len() == 0 && f.rows.Len() == 3)
    Assert(f.rows[0].key == "arith-int | bytecodes" && f.rows[0].n == 1000)
    Assert(f.rows[1].key == "call | bytecodes" && f.rows[1].n == 42)
    Assert(f.rows[2].key == "op Add" && f.rows[2].n == 7)
    for bad in ["count | bytecodes | x", "count | bytecodes | -1", "count | a | b | c | d", "budget | p | c | 5", "count | | 3"] {
        g := ParseCounts(a, bad).Must()
        Assert(g.bad == bad && g.rows.Len() == 0)
    }
}

// The counts of a hot loop of 10^6 iterations, 7 bytecodes per iteration plus 2 outside, as `octavian_check --count`
// prints them, and the same loop with one planted bytecode (an extra Mov) per iteration.
const HotLoopBase: str = "count | bytecodes | 7000002\ncount | op Add | 1000000\ncount | op Mov | 1000000\ncount | op Loop | 1000000\n"
const HotLoopPlanted: str = "count | bytecodes | 8000002\ncount | op Add | 1000000\ncount | op Mov | 2000000\ncount | op Loop | 1000000\n"

// The verdict of `key` in `diffs`; Missing when the key is absent.
VerdictOfKey(diffs: []CountDiff, key: str): CountVerdict {
    for d in diffs {
        if d.key == key {
            return d.verdict
        }
    }
    return CountVerdict.Missing
}

test "a planted extra bytecode in a hot loop raises its counts past the 1% rule, and the comparison fails" (sys: &System) {
    a := sys.arena
    base := ParseCounts(a, HotLoopBase).Must()
    head := ParseCounts(a, HotLoopPlanted).Must()
    diffs := CompareCounts(a, &base, &head).Must()
    Assert(diffs.Len() == 4)
    Assert(VerdictOfKey(diffs.Items(), "bytecodes") == CountVerdict.Over)
    Assert(VerdictOfKey(diffs.Items(), "op Mov") == CountVerdict.Over)
    Assert(VerdictOfKey(diffs.Items(), "op Add") == CountVerdict.Within)
    Assert(CountsFail(diffs.Items()))
    // Two runs that agree (the counting build is deterministic) pass, every key within.
    again := ParseCounts(a, HotLoopBase).Must()
    same := CompareCounts(a, &base, &again).Must()
    Assert(!CountsFail(same.Items()))
    for d in same.Items() {
        Assert(d.verdict == CountVerdict.Within && d.base == d.head)
    }
    // Removing the planted bytecode again is an improvement, which passes.
    back := CompareCounts(a, &head, &base).Must()
    Assert(VerdictOfKey(back.Items(), "bytecodes") == CountVerdict.Under && !CountsFail(back.Items()))
}

test "a tracked count the head does not report fails; a new count is listed and passes" (sys: &System) {
    a := sys.arena
    base := ParseCounts(a, "budget | arith-int | bytecodes | 1000 | baseline\n").Must()
    head := ParseCounts(a, "count | arith-int | allocations | 3\n").Must()
    diffs := CompareCounts(a, &base, &head).Must()
    Assert(diffs.Len() == 2)
    Assert(diffs[0].key == "arith-int | bytecodes" && diffs[0].verdict == CountVerdict.Missing && diffs[0].head == -1)
    Assert(diffs[1].key == "arith-int | allocations" && diffs[1].verdict == CountVerdict.New && diffs[1].base == -1)
    Assert(CountsFail(diffs.Items()))
    // Budgets compare against oct_ci's gathered lines, keyed by program and counter.
    run := ParseCounts(a, "count | arith-int | bytecodes | 1005\n").Must()
    Assert(!CountsFail(CompareCounts(a, &base, &run).Must().Items()))
}

test "tests/bench/counts.txt parses, and each budget names a program of L1's suite" (sys: &System) {
    a := sys.arena
    root := Root(sys)
    text := fs.ReadText(a, sys.io, a.Fmt("{r}/tests/bench/counts.txt", (r: root)).Must()).Must()
    f := ParseCounts(a, text).Must()
    Assert(f.bad.Len() == 0)
    suites := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/suites.txt", (r: root)).Must()).Must()
    for r in f.rows.Items() {
        var program := ""
        for part in r.key.Split("|") {
            program = part.Trim()
            break
        }
        Assert(suites.Has(a.Fmt("l1 | {p} |", (p: program)).Must()))
    }
}
