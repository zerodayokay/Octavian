// Why: Parses per-program shape-table census reports and decides whether function root shapes stay within the 10% threshold.
// What: `RootShareLimit`, `Census`, `ParseCensus`, `RootShapeVerdict`, and `RunB9`.
// How: Sums `shapes | <program> | <all shapes> | <function root shapes>` rows and compares `function_roots / shapes` against `RootShareLimit`.

import std.fs

/// Threshold above which function root shapes exceed 10% of all shapes.
export const RootShareLimit: f64 = 0.10

/// The census's totals over every program.
export struct Census {
    export programs: int
    export shapes: i64
    export function_roots: i64
}

/// Sums a census; none when a line is malformed or a program counts more roots than shapes.
export ParseCensus(text: str): ?Census {
    var c := Census(programs: 0, shapes: 0, function_roots: 0)
    for raw in text.Lines() {
        line := raw.Trim()
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        var cols: [4]str = [""; 4]
        var k := 0
        for part in line.Split("|") {
            if k < 4 {
                cols[k] = part.Trim()
            }
            k += 1
        }
        all := cols[2].ParseInt() else { return none }
        roots := cols[3].ParseInt() else { return none }
        if k != 4 || cols[0] != "shapes" || all < 0 || roots < 0 || roots > all {
            return none
        }
        c.programs += 1
        c.shapes += all
        c.function_roots += roots
    }
    return some(c)
}

/// Verdict over a shape-table census.
export RootShapeVerdict(a: &Arena, c: &Census): OutOfMemory!str from a {
    if c.shapes == 0 {
        return "no shapes counted: B9 is owed"
    }
    share := Cast[f64](c.function_roots) / Cast[f64](c.shapes)
    pct := Fixed(a, share * 100.0, 2) else { "?" }
    if share > RootShareLimit {
        return try a.Fmt("function root shapes are {p}% of {s} shapes over {n} programs, over 10%: functions with k > 8 use CL7's capture block", (p: pct, s: c.shapes, n: c.programs))
    }
    return try a.Fmt("function root shapes are {p}% of {s} shapes over {n} programs, within 10%: S9 stays as written", (p: pct, s: c.shapes, n: c.programs))
}

/// `oct_bench b9 <census file>`: prints the shape-root share verdict.
RunB9(sys: &System, path: str): int {
    a := sys.arena
    text := fs.ReadText(a, sys.io, path) else e {
        return Failed(sys, "b9", a.Fmt("cannot read {p}: {e}", (p: path, e)) else { path })
    }
    c := ParseCensus(text) else {
        return Failed(sys, "b9", "malformed census line")
    }
    sys.Print("{v}\n", (v: RootShapeVerdict(a, &c) else { return 1 })) else {}
    return 0
}
