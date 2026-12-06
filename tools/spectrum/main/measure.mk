// Why: Measures minimum compile-time `gen` fuel by bisection and warm `mk check` latency on a clean HEAD copy.
// What: `Measure`, `FuelPrecisionDiv`, `FuelPrecisionMin`, `CopyHead`, `CompilesAt`, `LeastFuel`, `WarmCheckMs`, `FindGenLines`, `DefsCount`, and `StatedFuel`.
// How: Exports `HEAD` via `git archive` into a scratch directory, rewrites each `gen` line's `fuel` clause to bisect `E0902` vs success, and times the second warm `mk check ./...`.

import std.fs
import std.proc
import std.time

// Where one point is measured.
struct Measure {
    // The pinned mk executable.
    mk: str
    // The workspace root (absolute).
    root: str
    // The scratch directory holding HEAD's copy (absolute).
    scratch: str
}

// The bisection stops when the bracket is within 1% of its top, or 10,000 steps.
const FuelPrecisionDiv: i64 = 100
const FuelPrecisionMin: i64 = 10_000

// The output kept from one mk run.
const MkOutputLimit: int = 4 << 20

// Runs `argv` and gives its exit code and output, or none when it cannot start.
RunCapture(a: &Arena, io: Io, argv: []str): ?proc.Output from a {
    out := proc.Run(a, io, argv, b"", MkOutputLimit) else {
        return none
    }
    return some(out)
}

// Whether `out` says the fuel was too low: E0902, or E0901's stack limit, since an evaluation's frame budget is a
// quarter of its fuel.
FuelExhausted(out: &proc.Output): bool {
    so := str.From(out.stdout) else { "" }
    se := str.From(out.stderr) else { "" }
    return Find(so, "E0902") >= 0 || Find(se, "E0902") >= 0 || Find(so, "E0901") >= 0 || Find(se, "E0901") >= 0
}

// Copies HEAD of `m.root` into `m.scratch` and gives HEAD's commit; none when git or tar fails.
CopyHead(a: &Arena, io: Io, m: &Measure): OutOfMemory!?str from a {
    fs.RemoveAll(io, m.scratch) else {}
    fs.MakeDirAll(io, m.scratch) else { return none }
    tar := try a.Fmt("{s}/head.tar", (s: m.scratch))
    arch := ["git", "-C", m.root, "archive", "-o", tar, "HEAD"]
    a1 := RunCapture(a, io, arch[..]) else { return none }
    if a1.code != 0 {
        return none
    }
    untar := ["tar", "-xf", tar, "-C", m.scratch]
    a2 := RunCapture(a, io, untar[..]) else { return none }
    if a2.code != 0 {
        return none
    }
    rev := ["git", "-C", m.root, "rev-parse", "HEAD"]
    r := RunCapture(a, io, rev[..]) else { return none }
    if r.code != 0 {
        return none
    }
    return some(try a.Fmt("{c}", (c: Trim(str.From(r.stdout) else { "" }))))
}

// Whether `gl` compiles at `fuel` in the scratch copy, whose file text is `text`; none when the check fails for
// another reason than fuel.
CompilesAt(a: &Arena, io: Io, m: &Measure, gl: &GenLine, text: str, fuel: i64): OutOfMemory!?bool {
    var s := try a.Sub()
    defer s.Free()
    rewritten := (try WithFuel(&s, text, gl.line, fuel)) else { return none }
    path := try s.Fmt("{r}/{f}", (r: m.scratch, f: gl.file))
    fs.WriteAll(io, path, rewritten.AsBytes()) else { return none }
    member := try s.Fmt("{r}/{d}", (r: m.scratch, d: gl.member))
    argv := [m.mk, "check", member]
    out := RunCapture(&s, io, argv[..]) else { return none }
    if out.code == 0 {
        return some(true)
    }
    return if FuelExhausted(&out) { some(false) } else { none }
}

// The least fuel of `gl` (the top of a bracket within 1%), below `cap`; none when it does not compile at `cap` or
// a check fails for another reason. The scratch file is left at its original text.
LeastFuel(a: &Arena, io: Io, m: &Measure, gl: &GenLine, cap: i64): OutOfMemory!?i64 {
    path := try a.Fmt("{r}/{f}", (r: m.scratch, f: gl.file))
    text := fs.ReadText(a, io, path) else { return none }
    defer {
        fs.WriteAll(io, path, text.AsBytes()) else {}
    }
    top := (try CompilesAt(a, io, m, gl, text, cap)) else { return none }
    if !top {
        return none
    }
    var lo: i64 = 0
    var hi := cap
    for hi - lo > Max(hi / FuelPrecisionDiv, FuelPrecisionMin) {
        mid := lo + (hi - lo) / 2
        ok := (try CompilesAt(a, io, m, gl, text, mid)) else { return none }
        if ok {
            hi = mid
        } else {
            lo = mid
        }
    }
    return some(hi)
}

Max(x: i64, y: i64): i64 {
    return if x > y { x } else { y }
}

// The warm no-op `mk check ./...` of the workspace in milliseconds: the second of two runs; none when it fails.
WarmCheckMs(a: &Arena, io: Io, m: &Measure): OutOfMemory!?i64 {
    all := try a.Fmt("{r}/...", (r: m.root))
    argv := [m.mk, "check", all]
    first := RunCapture(a, io, argv[..]) else { return none }
    if first.code != 0 {
        return none
    }
    start := time.Now(io)
    second := RunCapture(a, io, argv[..]) else { return none }
    took := time.Now(io).Since(start)
    if second.code != 0 {
        return none
    }
    return some(took.Nanos() / 1_000_000)
}

// The gen lines with a `fuel` clause under `<root>/engine`, each with its member.
FindGenLines(a: &Arena, io: Io, root: str): OutOfMemory!List[GenLine] from a {
    var out := List[GenLine].New(a)
    engine := try a.Fmt("{r}/engine", (r: root))
    var d := fs.Dir.Open(io, engine) else { return out }
    defer d.Close()
    for {
        ent := (d.Next(a, io) else { break }) else { break }
        name := ent.name.Str() else { continue }
        if ent.is_dir {
            member := try a.Fmt("engine/{n}", (n: name))
            try WalkGenLines(a, io, root, member, member, mut out)
        }
    }
    return out
}

// Adds the gen lines of every `.mk` file under `<root>/<rel>` to `out`.
WalkGenLines(a: &Arena into out, io: Io, root: str, rel: str, member: str, out: mut List[GenLine]): OutOfMemory!void {
    dir := try a.Fmt("{r}/{d}", (r: root, d: rel))
    var d := fs.Dir.Open(io, dir) else { return }
    defer d.Close()
    for {
        ent := (d.Next(a, io) else { break }) else { break }
        name := ent.name.Str() else { continue }
        child := try a.Fmt("{d}/{n}", (d: rel, n: name))
        if ent.is_dir {
            try WalkGenLines(a, io, root, child, member, out)
        } else if name.Len() > 3 && name[name.Len() - 3..] == ".mk" {
            text := fs.ReadText(a, io, try a.Fmt("{r}/{c}", (r: root, c: child))) else { continue }
            try GenLinesIn(a, child, member, text, out)
        }
    }
}

// Spectrum's definition count: the definitions in `<root>/engine/front/spectrum/defs`'s group modules.
DefsCount(a: &Arena, io: Io, root: str): OutOfMemory!int {
    defs := try a.Fmt("{r}/engine/front/spectrum/defs", (r: root))
    var d := fs.Dir.Open(io, defs) else { return 0 }
    defer d.Close()
    var n := 0
    for {
        ent := (d.Next(a, io) else { break }) else { break }
        name := ent.name.Str() else { continue }
        if !ent.is_dir {
            continue
        }
        group := try a.Fmt("{d}/{g}/{g}.mk", (d: defs, g: name))
        text := fs.ReadText(a, io, group) else { continue }
        n += CountDefs(text)
    }
    return n
}

// The fuel the gen line `gl` states: a literal, or a named constant of the module its file imports under the
// clause's prefix (`gens.RayFuel` in oct_front.spectrum.gens, `gens.InstallerFuel` in oct_exec's builtins.gens);
// none when neither is found.
StatedFuel(a: &Arena, io: Io, root: str, gl: &GenLine): OutOfMemory!?i64 {
    text := fs.ReadText(a, io, try a.Fmt("{r}/{f}", (r: root, f: gl.file))) else { return none }
    lines := try SplitLines(a, text)
    l := lines[gl.line - 1]
    clause := Trim(l[Find(l, " fuel ") + 6..])
    if v := ParseCount(clause) {
        return some(v)
    }
    dot := Find(clause, ".")
    if dot <= 0 {
        return none
    }
    dir := (try ImportDir(a, lines.Items(), clause[0..dot], gl.member)) else { return none }
    decl := try a.Fmt("const {n}: int = ", (n: clause[dot + 1..]))
    var d := fs.Dir.Open(io, try a.Fmt("{r}/{d}", (r: root, d: dir))) else { return none }
    defer d.Close()
    for {
        ent := (d.Next(a, io) else { break }) else { break }
        name := ent.name.Str() else { continue }
        if ent.is_dir {
            continue
        }
        src := fs.ReadText(a, io, try a.Fmt("{r}/{d}/{n}", (r: root, d: dir, n: name))) else { continue }
        at := Find(src, decl)
        if at >= 0 {
            rest := src[at + decl.Len()..]
            end := Find(rest, "\n")
            return ParseCount(Trim(if end < 0 { rest } else { rest[0..end] }))
        }
    }
    return none
}

// The directory, relative to the root, of the module a file of `member` imports as `alias`: `oct_<m>.a.b` is
// `engine/<m>/a/b`, a module of the same member `<member>/a/b`.
ImportDir(a: &Arena, lines: []str, alias: str, member: str): OutOfMemory!?str from a {
    for l in lines {
        if !StartsWith(l, "import ") {
            continue
        }
        path := Trim(l[7..])
        last := LastDot(path)
        if path[last + 1..] != alias {
            continue
        }
        dir := if StartsWith(path, "oct_") {
            first := Find(path, ".")
            if first < 0 {
                return none
            }
            try a.Fmt("engine/{m}/{p}", (m: path[4..first], p: path[first + 1..]))
        } else {
            try a.Fmt("{m}/{p}", (m: member, p: path))
        }
        return some(try dir.Replace(a, ".", "/"))
    }
    return none
}

// The index of the last `.` of `s`, or -1.
LastDot(s: str): int {
    bs := s.AsBytes()
    var i := bs.Len() - 1
    for i >= 0 && bs[i] != 46 {
        i -= 1
    }
    return i
}
