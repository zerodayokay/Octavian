// Why: CLI entry point for `oct_spectrum` (`scale` measurement append and `triggers` budget check).
// What: `SeriesPath`, `DevMachine`, `PrintUsage`, `ArgOf`, and `Main`.
// How: Appends bisected generator fuel and warm check timing points to `tools/spectrum/scale.txt` or evaluates cap triggers.

import oct_front.spectrum.gens
import std.fs
import std.proc
import std.time

/// The series file, relative to the workspace root.
const SeriesPath: str = "tools/spectrum/scale.txt"

/// Default machine label recorded for provisional development measurements.
const DevMachine: str = "development PC (Windows 11 x64), non-idle, provisional"

PrintUsage(sys: &System) {
    sys.Print("usage: oct_spectrum scale --mk <pinned mk> --root <dir> --scratch <dir>\n       oct_spectrum triggers --root <dir> [--defs <n>]\nRun scale with MK_CACHE, TEMP and TMP set to a scratch directory.\n") else {}
}

/// The value after `flag` in `args`, or `dflt`.
ArgOf(args: []str, flag: str, dflt: str): str from args, dflt {
    for i in 0..args.Len() - 1 {
        if args[i] == flag {
            return args[i + 1]
        }
    }
    return dflt
}

/// Measures one point and appends it to the series; false on any failure.
RunScale(sys: &System, args: []str): OutOfMemory!bool {
    a := sys.arena
    io := sys.io
    root := fs.Absolute(a, io, ArgOf(args, "--root", ".")) else { return false }
    scratch := fs.Absolute(a, io, ArgOf(args, "--scratch", "")) else { return false }
    m := Measure(mk: ArgOf(args, "--mk", ""), root: root, scratch: scratch)
    if m.mk.Len() == 0 || ArgOf(args, "--scratch", "").Len() == 0 {
        PrintUsage(sys)
        return false
    }
    commit := (try CopyHead(a, io, &m)) else {
        sys.PrintErr("oct_spectrum scale: cannot copy HEAD of {r} into {s}\n", (r: root, s: scratch)) else {}
        return false
    }
    defs := try DefsCount(a, io, m.scratch)
    lines := try FindGenLines(a, io, m.scratch)
    var fuels := List[FuelRow].New(a)
    for i in 0..lines.Len() {
        gl := &lines[i]
        cap := (try StatedFuel(a, io, m.scratch, gl)) else { FuelTrigger }
        least := (try LeastFuel(a, io, &m, gl, cap)) else {
            sys.PrintErr("oct_spectrum scale: {s} does not compile at its stated fuel {c}\n", (s: gl.site, c: cap)) else {}
            return false
        }
        sys.Print("  {s}: least fuel {f} (stated {c})\n", (s: gl.site, f: least, c: cap)) else {}
        try fuels.Push(FuelRow(defs: defs, site: gl.site, min_fuel: least, cap: cap))
    }
    warm := (try WarmCheckMs(a, io, &m)) else {
        sys.PrintErr("oct_spectrum scale: mk check ./... failed\n") else {}
        return false
    }
    date := try a.Fmt("{t}", (t: time.Wall(io)))
    p := PointRow(defs: defs, date: date[0..10], commit: commit, machine: DevMachine, warm_check_ms: warm)
    text := try FormatPoint(a, &p, fuels.Items())
    path := try a.Fmt("{r}/{p}", (r: root, p: SeriesPath))
    old := fs.ReadText(a, io, path) else { "" }
    fs.WriteAll(io, path, (try a.Fmt("{o}{t}", (o: old, t: text))).AsBytes()) else { return false }
    sys.Print("{t}", (t: text)) else {}
    return true
}

/// Evaluates E14's triggers at `--defs` (default: the series' last point); false when one fired.
RunTriggers(sys: &System, args: []str): OutOfMemory!bool {
    a := sys.arena
    path := try a.Fmt("{r}/{p}", (r: ArgOf(args, "--root", "."), p: SeriesPath))
    text := fs.ReadText(a, sys.io, path) else {
        sys.PrintErr("oct_spectrum triggers: cannot read {p}\n", (p: path)) else {}
        return false
    }
    s := ParseSeries(a, text) else {
        sys.PrintErr("oct_spectrum triggers: malformed {p}\n", (p: path)) else {}
        return false
    }
    if s.points.Len() == 0 {
        sys.PrintErr("oct_spectrum triggers: no point in {p}\n", (p: path)) else {}
        return false
    }
    last := s.points[s.points.Len() - 1].defs
    defs := int(ParseCount(ArgOf(args, "--defs", "")) else { i64(last) })
    t := EvalTriggers(&s, defs)
    sys.Print("defs {d}: largest gen line {f} steps (trigger {ft}), warm check {w} ms (trigger {ct}): {v}\n", (d: defs, f: t.max_fuel, ft: FuelTrigger, w: t.warm_check_ms, ct: CheckTriggerMs, v: if t.fired { "R2 FALLBACK TRIGGERED" } else { "within E14" })) else {}
    return !t.fired
}

/// Entry point for the `oct_spectrum` tool.
export Main(sys: &System) {
    _ = gens.Layer()
    if sys.args.Len() < 2 {
        PrintUsage(sys)
        proc.Exit(2)
    }
    rest := sys.args[2..]
    ok := match sys.args[1] {
        "scale" { RunScale(sys, rest) else { false } }
        "triggers" { RunTriggers(sys, rest) else { false } }
        _ {
            PrintUsage(sys)
            proc.Exit(2)
        }
    }
    if !ok {
        proc.Exit(1)
    }
}
