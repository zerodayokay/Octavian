// Why: Parses, formats, and evaluates cap triggers over the `tools/spectrum/scale.txt` measurement series.
// What: `FuelTrigger`, `CheckTriggerMs`, `FuelRow`, `PointRow`, `Series`, `Triggers`, `GenLine`, `ParseSeries`, `FormatPoint`, `EvalTriggers`, `GenLinesIn`, `WithFuel`, and `CountDefs`.
// How: Defines the pipe-delimited `point`/`fuel` row schema and flags when any `gen` line exceeds 100M steps or warm check exceeds 10 seconds.

// Per-line fuel cap (100M steps) triggering fallback review.
const FuelTrigger: i64 = 100_000_000

// Warm no-op `mk check ./...` time cap in milliseconds.
const CheckTriggerMs: i64 = 10_000

// One gen line's measurement.
struct FuelRow {
    // The definition count the point was taken at.
    defs: int
    // `<file>:<line>` of the gen line, relative to the workspace root.
    site: str
    // The least fuel the line compiles with (the top of the bisection's bracket).
    min_fuel: i64
    // The fuel its source states.
    cap: i64
}

// One point of the series: its header facts and the warm check time.
struct PointRow {
    defs: int
    date: str
    commit: str
    machine: str
    warm_check_ms: i64
}

// The series file's text.
struct Series {
    points: List[PointRow]
    fuels: List[FuelRow]
}

// Parses the series: `point | <defs> | <date> | <commit> | <warm check ms> | <machine>` and
// `fuel | <defs> | <site> | <min fuel> | <stated fuel>` lines, `#` and blank lines skipped. Fails on any other line.
ParseSeries(a: &Arena, text: str): ScaleError!Series from a {
    var s := Series(points: List[PointRow].New(a), fuels: List[FuelRow].New(a))
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := Trim(raw)
        if line.Len() == 0 || line.AsBytes()[0] == 35 {
            continue
        }
        c := try SplitPipe(a, line)
        if c[0] == "point" && c.Len() == 6 {
            defs := ParseCount(c[1]) else { fail BadSeries }
            ms := ParseCount(c[4]) else { fail BadSeries }
            try s.points.Push(PointRow(defs: int(defs), date: c[2], commit: c[3], machine: c[5], warm_check_ms: ms))
        } else if c[0] == "fuel" && c.Len() == 5 {
            defs := ParseCount(c[1]) else { fail BadSeries }
            minf := ParseCount(c[3]) else { fail BadSeries }
            cap := ParseCount(c[4]) else { fail BadSeries }
            try s.fuels.Push(FuelRow(defs: int(defs), site: c[2], min_fuel: minf, cap: cap))
        } else {
            fail BadSeries
        }
    }
    return s
}

// The lines of one point, in the series format.
FormatPoint(a: &Arena, p: &PointRow, fuels: []FuelRow): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push(try a.Fmt("point | {d} | {dt} | {c} | {ms} | {m}\n", (d: p.defs, dt: p.date, c: p.commit, ms: p.warm_check_ms, m: p.machine)))
    for i in 0..fuels.Len() {
        f := &fuels[i]
        try t.Push(try a.Fmt("fuel | {d} | {s} | {mf} | {cap}\n", (d: f.defs, s: f.site, mf: f.min_fuel, cap: f.cap)))
    }
    return try a.Fmt("{t}", (t: t.Str()))
}

// E14's verdict at one definition count.
struct Triggers {
    // A gen line above FuelTrigger: its site, else empty.
    fuel_site: str
    // The largest least fuel of a line at the count.
    max_fuel: i64
    // The warm check time at the count (-1 when no point).
    warm_check_ms: i64
    // Either trigger fired.
    fired: bool
}

// Evaluates E14's two triggers at definition count `defs` of `s`.
EvalTriggers(s: &Series, defs: int): Triggers from s {
    var t := Triggers(fuel_site: "", max_fuel: 0, warm_check_ms: -1, fired: false)
    for i in 0..s.fuels.Len() {
        f := &s.fuels[i]
        if f.defs != defs {
            continue
        }
        if f.min_fuel > t.max_fuel {
            t.max_fuel = f.min_fuel
        }
        if f.min_fuel > FuelTrigger && t.fuel_site.Len() == 0 {
            t.fuel_site = f.site
            t.fired = true
        }
    }
    for i in 0..s.points.Len() {
        if s.points[i].defs == defs {
            t.warm_check_ms = s.points[i].warm_check_ms
        }
    }
    if t.warm_check_ms > CheckTriggerMs {
        t.fired = true
    }
    return t
}

// A gen line of the workspace: its site and its text.
struct GenLine {
    // `<file>:<line>`, the file relative to the workspace root, with `/`.
    site: str
    // The file, relative to the root.
    file: str
    // The 1-based line number.
    line: int
    // The member directory whose `mk check` compiles the line (`engine/<member>`).
    member: str
}

// The gen lines with a `fuel` clause in `text`, the module file `file` of member `member`.
GenLinesIn(a: &Arena into out, file: str, member: str, text: str, out: mut List[GenLine]): OutOfMemory!void {
    lines := try SplitLines(a, text)
    for i in 0..lines.Len() {
        l := lines[i]
        if StartsWith(l, "gen ") && Find(l, " fuel ") >= 0 {
            try out.Push(GenLine(site: try a.Fmt("{f}:{n}", (f: file, n: i + 1)), file: try a.Fmt("{f}", (f: file)), line: i + 1, member: try a.Fmt("{m}", (m: member))))
        }
    }
}

// `text` with the `fuel` clause of its line `line` (1-based) replaced by the literal `fuel`; none when that line
// has no `fuel` clause.
WithFuel(a: &Arena, text: str, line: int, fuel: i64): OutOfMemory!?str from a {
    var t := Text.New(a)
    var n := 0
    var pos := 0
    bs := text.AsBytes()
    var done := false
    for pos <= bs.Len() && !done {
        var end := pos
        for end < bs.Len() && bs[end] != 10 {
            end += 1
        }
        n += 1
        l := text[pos..end]
        if n == line {
            at := Find(l, " fuel ")
            if at < 0 {
                return none
            }
            try t.Push(try a.Fmt("{h} fuel {f}", (h: l[0..at], f: fuel)))
        } else {
            try t.Push(l)
        }
        if end < bs.Len() {
            try t.Push("\n")
            pos = end + 1
        } else {
            done = true
        }
    }
    return some(try a.Fmt("{t}", (t: t.Str())))
}

// Counts Spectrum's definitions in the text of one defs module: each `export <Op>(s: mut sem.Sem)`.
CountDefs(text: str): int {
    var n := 0
    var pos := 0
    for {
        at := FindFrom(text, "(s: mut sem.Sem)", pos)
        if at < 0 {
            return n
        }
        n += 1
        pos = at + 1
    }
}
