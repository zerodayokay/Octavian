// Why: Compares deterministic execution count files (`count` and `budget` rows) under the 1% regression rule.
// What: `CountRow`, `CountFile`, `CountVerdict`, `CountDiff`, `ParseCounts`, `CountVerdictOf`, `CompareCounts`, `CountsFail`, `CountVerdictName`, and `CountsCmd`.
// How: Parses `count | ...` and `budget | ...` lines keyed by program and counter, then uses overflow-safe 100/101 integer scaling to flag >1% increases or missing keys.

import std.fs

/// One row of a count file: its key (`<program> | <counter>`, or `<counter>` alone) and its count.
export struct CountRow {
    export key: str
    export n: i64
}

/// A parsed count file: its rows in file order, and the first malformed `count` or `budget` line, empty for none.
export struct CountFile {
    export rows: List[CountRow]
    export bad: str
}

/// Verdict on one key: over the base by more than 1% (a regression), under it by more than 1%, within 1%,
/// missing from the head (a tracked count the run did not report, a regression too), or new in the head.
export enum CountVerdict {
    Within
    Over
    Under
    Missing
    New
}

/// One compared key: its base and head counts (-1 for the side that lacks it) and its verdict.
export struct CountDiff {
    export key: str
    export base: i64
    export head: i64
    export verdict: CountVerdict
}

/// Parses a count file's rows (the forms in the file comment). O(text); allocates in a.
export ParseCounts(a: &Arena, text: str into a): OutOfMemory!CountFile from a, text {
    var f := CountFile(rows: List[CountRow].New(a), bad: "")
    for raw in text.Lines() {
        line := raw.Trim()
        if !line.StartsWith("count |") && !line.StartsWith("budget |") {
            continue
        }
        row := try RowOf(a, line) else {
            if f.bad.Len() == 0 {
                f.bad = line
            }
            continue
        }
        try f.rows.Push(row)
    }
    return f
}

// The row of a `count` or `budget` line; none when its column count or its count is wrong.
RowOf(a: &Arena, line: str into a): OutOfMemory!?CountRow from a, line {
    var cols: [5]str = [""; 5]
    var k := 0
    for part in line.Split("|") {
        if k < 5 {
            cols[k] = part.Trim()
        }
        k += 1
    }
    // The count's column and the key's columns by form.
    var at := 0
    var key := ""
    if cols[0] == "budget" && k == 5 {
        at = 3
        key = try a.Fmt("{p} | {c}", (p: cols[1], c: cols[2]))
    } else if cols[0] == "count" && k == 4 {
        at = 3
        key = try a.Fmt("{p} | {c}", (p: cols[1], c: cols[2]))
    } else if cols[0] == "count" && k == 3 {
        at = 2
        key = cols[1]
    } else {
        return none
    }
    n := cols[at].ParseInt() else { return none }
    if n < 0 || key.Len() == 0 {
        return none
    }
    return some(CountRow(key: key, n: n))
}

/// 1% comparison rule on one count: over when `head` exceeds `base` by more than 1%, under when it is below by more than 1%.
/// Integer arithmetic, matching `oct_ci`'s CheckCounts: counts stay far below 2^63 / 101.
export CountVerdictOf(base: i64, head: i64): CountVerdict {
    if head *% 100 > base *% 101 {
        return CountVerdict.Over
    }
    if head *% 101 < base *% 100 {
        return CountVerdict.Under
    }
    return CountVerdict.Within
}

/// Compares the head's counts with the base's by the 1% rule: every base key in base order, then the head's new keys
/// in head order. O(base + head) with one map per side; allocates in a.
export CompareCounts(a: &Arena, base: &CountFile, head: &CountFile): OutOfMemory!List[CountDiff] from a, base, head *base into a, *head into a {
    var head_n := Map[str, i64].New(a)
    for r in head.rows.Items() {
        try head_n.Set(r.key, r.n)
    }
    var base_has := Map[str, bool].New(a)
    var out := List[CountDiff].New(a)
    for r in base.rows.Items() {
        try base_has.Set(r.key, true)
        if h := head_n.Get(&r.key) {
            try out.Push(CountDiff(key: r.key, base: r.n, head: *h, verdict: CountVerdictOf(r.n, *h)))
        } else {
            try out.Push(CountDiff(key: r.key, base: r.n, head: -1, verdict: CountVerdict.Missing))
        }
    }
    for r in head.rows.Items() {
        if !base_has.Has(&r.key) {
            try out.Push(CountDiff(key: r.key, base: -1, head: r.n, verdict: CountVerdict.New))
        }
    }
    return out
}

/// Whether a comparison fails: a count over its base by more than 1%, or a tracked count missing from the head.
export CountsFail(diffs: []CountDiff): bool {
    for d in diffs {
        if d.verdict == CountVerdict.Over || d.verdict == CountVerdict.Missing {
            return true
        }
    }
    return false
}

/// The name a verdict prints as.
export CountVerdictName(v: CountVerdict): str {
    return match v {
        .Within { "within" }
        .Over { "over" }
        .Under { "under" }
        .Missing { "missing" }
        .New { "new" }
    }
}

// CountsCmd is `oct_bench counts --base <file> --head <file>`: one line per key, `<verdict> | <key> | <base> |
// <head>`; status 1 when a regression is detected or a file is unreadable or malformed.
CountsCmd(sys: &System, f: &Flags): int {
    a := sys.arena
    base_path := f.Get("base", "")
    head_path := f.Get("head", "")
    if !f.Only(["base", "head"][..]) || base_path.Len() == 0 || head_path.Len() == 0 || f.rest.Len() > 0 {
        return -1
    }
    base := ReadCountFile(sys, base_path) else {
        return 1
    }
    head := ReadCountFile(sys, head_path) else {
        return 1
    }
    diffs := CompareCounts(a, &base, &head) else {
        sys.PrintErr("oct_bench: out of memory\n") else {}
        return 1
    }
    for d in diffs.Items() {
        sys.Print("{v} | {k} | {b} | {h}\n", (v: CountVerdictName(d.verdict), k: d.key, b: d.base, h: d.head)) else {}
    }
    return if CountsFail(diffs.Items()) { 1 } else { 0 }
}

// A count file read and parsed; none, with the reason printed, when it is unreadable or holds a malformed row.
ReadCountFile(sys: &System, path: str): ?CountFile from sys {
    a := sys.arena
    text := fs.ReadText(a, sys.io, path) else e {
        sys.PrintErr("oct_bench: {p}: {e}\n", (p: path, e)) else {}
        return none
    }
    f := ParseCounts(a, text) else {
        sys.PrintErr("oct_bench: out of memory\n") else {}
        return none
    }
    if f.bad.Len() > 0 {
        sys.PrintErr("oct_bench: {p}: malformed count line: {l}\n", (p: path, l: f.bad)) else {}
        return none
    }
    return some(f)
}
