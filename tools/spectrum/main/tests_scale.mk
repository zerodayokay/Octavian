// Why: Tests `oct_spectrum` series parsing, formatting, trigger thresholds, `gen` fuel rewriting, and live workspace scanning.
// What: `SampleSeries`, `FindRoot`, and four `test` blocks.
// How: Exercises round-trip serialization, malformed-line rejection, boundary trigger evaluation, and `gen` discovery on the repository.

import std.fs

const SampleSeries: str = "# series\npoint | 50 | 2026-11-25 | abc123 | 1650 | dev PC\nfuel | 50 | engine/exec/ray_gen/ray_gen.mk:5 | 634133 | 40000000\nfuel | 50 | engine/exec/ray_gen/ray_gen.mk:14 | 3861133 | 40_000_000\n"

FindRoot(io: Io): ?str {
    for c in [".", "..", "../.."] {
        probe := if c == "." { "tools/spectrum/pkg.mk" } else if c == ".." { "../tools/spectrum/pkg.mk" } else { "../../tools/spectrum/pkg.mk" }
        match fs.Stat(io, probe) {
            ok(_) { return some(c) }
            err(_) {}
        }
    }
    return none
}

test "the series parses, formats back, and refuses a malformed line" (sys: &System) {
    s := ParseSeries(sys.arena, SampleSeries).Must()
    Assert(s.points.Len() == 1 && s.fuels.Len() == 2)
    Assert(s.points[0].defs == 50 && s.points[0].warm_check_ms == 1650 && s.fuels[1].cap == 40_000_000)
    text := FormatPoint(sys.arena, &s.points[0], s.fuels.Items()).Must()
    again := ParseSeries(sys.arena, text).Must()
    Assert(again.points.Len() == 1 && again.fuels.Len() == 2 && again.fuels[0].min_fuel == 634133 && again.fuels[1].site == "engine/exec/ray_gen/ray_gen.mk:14")
    var bad := false
    _ = ParseSeries(sys.arena, "fuel | 50 | x | many | 1\n") else { bad = true }
    Assert(bad)
    var other := false
    _ = ParseSeries(sys.arena, "points | 1 | d | c | 2 | m\n") else { other = true }
    Assert(other)
}

test "E14's triggers fire on a gen line above 100,000,000 steps or a warm check above 10 s, and only then" (sys: &System) {
    ok := ParseSeries(sys.arena, SampleSeries).Must()
    t := EvalTriggers(&ok, 50)
    Assert(!t.fired && t.max_fuel == 3861133 && t.warm_check_ms == 1650)
    at_cap := ParseSeries(sys.arena, "point | 100 | d | c | 10000 | m\nfuel | 100 | f.mk:1 | 100000000 | 1\n").Must()
    Assert(!EvalTriggers(&at_cap, 100).fired)
    fuel := ParseSeries(sys.arena, "point | 100 | d | c | 1000 | m\nfuel | 100 | f.mk:1 | 100000001 | 1\n").Must()
    tf := EvalTriggers(&fuel, 100)
    Assert(tf.fired && tf.fuel_site == "f.mk:1")
    slow := ParseSeries(sys.arena, "point | 100 | d | c | 10001 | m\n").Must()
    ts := EvalTriggers(&slow, 100)
    Assert(ts.fired && ts.fuel_site.Len() == 0)
    // A point at another count does not count.
    Assert(!EvalTriggers(&slow, 200).fired)
}

test "a gen line's fuel clause is found and rewritten to a literal" (sys: &System) {
    src := "import x\n\ngen gens.Ray(rt.Rt, 1) fuel gens.RayFuel\ngen gens.Rows()\nconst A = 1\n"
    var lines := List[GenLine].New(sys.arena)
    GenLinesIn(sys.arena, "engine/exec/ray_gen/ray_gen.mk", "engine/exec", src, mut lines).Must()
    Assert(lines.Len() == 1 && lines[0].line == 3 && lines[0].site == "engine/exec/ray_gen/ray_gen.mk:3" && lines[0].member == "engine/exec")
    out := WithFuel(sys.arena, src, 3, 1234).Must().Must()
    Assert(out == "import x\n\ngen gens.Ray(rt.Rt, 1) fuel 1234\ngen gens.Rows()\nconst A = 1\n")
    Assert(WithFuel(sys.arena, src, 4, 1).Must().IsNone())
    Assert(CountDefs("export Add(s: mut sem.Sem) {\n}\nHelper(s: mut sem.Sem, op: int) {}\nexport Sub(s: mut sem.Sem) {}\n") == 2)
}

test "the workspace's gen lines, stated fuels and definitions are found" (sys: &System) {
    root := FindRoot(sys.io).Must()
    lines := FindGenLines(sys.arena, sys.io, root).Must()
    // ray_gen's ten lines, dispatch's, rows' and the installer's.
    Assert(lines.Len() >= 13)
    var stated := 0
    for i in 0..lines.Len() {
        if v := StatedFuel(sys.arena, sys.io, root, &lines[i]).Must() {
            Assert(v > 0)
            stated += 1
        }
    }
    // Every line's fuel resolves, the installer's through oct_exec's builtins.gens.
    Assert(stated == lines.Len())
    Assert(DefsCount(sys.arena, sys.io, root).Must() >= 50)
}
