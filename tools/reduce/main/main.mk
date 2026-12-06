// Why: CLI entry point for `oct_reduce` to minimize failing JS programs against an external oracle command.
// What: `Passed`, `Broken`, `Usage`, `Options`, `Main`, `Refusal`, `ParseArgs`, `WorkDir`, `ScratchDir`, `Land`, and `Lines`.
// How: Verifies the original input reproduces a failure with `CommandOracle`, runs delta-reduction passes up to `--max-runs`, and writes the minimized file to the output directory.

//
// oct_reduce [options] <program.js> -- <oracle command...>
//
// The oracle command is run with a candidate's path appended, typically
// `oct_diff run --configs ray-fallback,ray`; a candidate is kept while the
// command's exit status and output stay the original's, so the outcome
// class, the configuration and the differing fields stay too. Options:
// --out <dir> (tests/corpus/diff-tests), --name <file> (the program's own
// name), --max-runs <n> (5000), --budget-ms <n> per oracle run (60000),
// --work <dir> (a fresh directory under the temp directory).
//
// Exit status: 0 when the reduced program is written, 1 when the oracle
// says the original does not fail (its status is 0), 2 for a usage error,
// an oracle that cannot run, fails itself (its status is 2) or gives the
// original no verdict within its budget, or a corpus file that already
// exists.

import std.fs
import std.simd
import std.time

// The verdict of a command that found no failure begins so.
const Passed = "exit 0\n"

// The verdict of a command that failed itself begins so: status 2 is the
// usage or runner error of oct_diff and of every Octavian bin (CLI exit status
// 1.5), never a failure of the program: every candidate keeps it, so any
// program would shrink to nothing.
const Broken = "exit 2\n"

const Usage = "usage: oct_reduce [--out <dir>] [--name <file>] [--max-runs <n>] [--budget-ms <n>] [--work <dir>] <program.js> -- <oracle command...>\n"

/// The parsed command line.
struct Options {
    input: str
    out: str
    name: str
    max_runs: int
    budget_ms: int
    work: str
    oracle: []str
}

/// Main reduces one program and returns its exit status.
export Main(sys: &System): int {
    opts := ParseArgs(sys.args) else {
        sys.PrintErr(Usage) else {}
        return 2
    }
    a := sys.arena
    program := fs.ReadBytes(a, sys.io, opts.input) else e {
        sys.PrintErr("oct_reduce: cannot read {p}: {e}\n", (p: opts.input, e)) else {}
        return 2
    }
    work := WorkDir(sys, &opts) else {
        return 2
    }
    defer {
        if opts.work.Len() == 0 {
            fs.RemoveAll(sys.io, work) else {}
        }
    }
    var o := CommandOracle(argv: opts.oracle, path: a.Fmt("{w}/candidate.js", (w: work)) else { return 2 }, budget: time.Millis(Cast[i64](opts.budget_ms)))
    first := o.Verdict(a, sys.io, program) else e {
        sys.PrintErr("oct_reduce: the oracle cannot run: {e}\n", (e)) else {}
        return 2
    }
    match Refusal(first) {
        1 {
            sys.PrintErr("oct_reduce: the oracle finds no failure in {p}\n", (p: opts.input)) else {}
            return 1
        }
        2 {
            sys.PrintErr("oct_reduce: the oracle gives {p} no verdict (past --budget-ms {b}, too much output, or its own status 2)\n", (p: opts.input, b: opts.budget_ms)) else {}
            return 2
        }
        _ {}
    }
    r := Reduce(a, sys.heap, sys.io, mut o, program, first, opts.max_runs) else e {
        sys.PrintErr("oct_reduce: the oracle failed: {e}\n", (e)) else {}
        return 2
    }
    path := Land(a, sys.io, opts.out, opts.name, opts.input, r.program) else e {
        sys.PrintErr("oct_reduce: cannot write into {d}: {e}\n", (d: opts.out, e)) else {}
        return 2
    }
    sys.Print("{p}: {n} bytes from {m}, {l} lines, {k} oracle runs\n", (p: path, n: r.program.Len(), m: program.Len(), l: Lines(r.program), k: r.runs)) else {}
    return 0
}

// Refusal is the status oct_reduce stops with, before reducing, for an
// original whose verdict is v: 1 when the oracle finds no failure; 2 when
// it gives no verdict, since each candidate that kept a timeout would
// cost the whole budget, or fails itself; 0 when the original is reduced.
Refusal(v: []u8): int {
    if HasPrefix(v, Passed) {
        return 1
    }
    if NoVerdict(v) || HasPrefix(v, Broken) {
        return 2
    }
    return 0
}

// HasPrefix reports whether bs begins with p.
HasPrefix(bs: []u8, p: str): bool {
    return bs.Len() >= p.Len() && simd.Equal(bs[..p.Len()], p.AsBytes())
}

// ParseArgs reads the command line; none on a usage error.
ParseArgs(args: []str): ?Options from args {
    var o := Options(input: "", out: "tests/corpus/diff-tests", name: "", max_runs: 5000, budget_ms: 60000, work: "", oracle: args[..0])
    var i := 1
    for i < args.Len() {
        arg := args[i]
        if arg == "--" {
            o.oracle = args[i + 1..]
            break
        }
        if !arg.StartsWith("--") {
            if o.input.Len() > 0 {
                return none
            }
            o.input = arg
            i += 1
            continue
        }
        if i + 1 >= args.Len() {
            return none
        }
        v := args[i + 1]
        i += 2
        match arg {
            "--out" { o.out = v }
            "--name" { o.name = v }
            "--work" { o.work = v }
            "--max-runs" { o.max_runs = Count(v) else { return none } }
            "--budget-ms" { o.budget_ms = Count(v) else { return none } }
            _ { return none }
        }
    }
    if o.input.Len() == 0 || o.oracle.Len() == 0 {
        return none
    }
    return some(o)
}

// Count parses a positive decimal number.
Count(s: str): ?int {
    v := s.ParseInt() else {
        return none
    }
    if v < 1 || v > 1_000_000_000 {
        return none
    }
    return some(int(v))
}

// WorkDir is --work, made if missing, or a fresh scratch directory.
WorkDir(sys: &System, opts: &Options): ?str from sys, opts {
    if opts.work.Len() > 0 {
        fs.MakeDirAll(sys.io, opts.work) else {
            return none
        }
        return some(opts.work)
    }
    dir := ScratchDir(sys.arena, sys.io, "oct_reduce") else {
        return none
    }
    return some(dir)
}

// ScratchDir makes a new directory under the temp directory,
// `<prefix>_<64 random bits in hex>`, so two runs at once never share one;
// none when it cannot.
ScratchDir(a: &Arena, io: Io, prefix: str): ?str from a {
    var tag: [8]u8 = [0; 8]
    io.Random(mut tag[..]) else {
        return none
    }
    tmp := fs.TempDir(a, io) else {
        return none
    }
    dir := a.Fmt("{t}/{p}_{x:016x}", (t: tmp, p: prefix, x: Hash(tag[..]))) else {
        return none
    }
    fs.MakeDirAll(io, dir) else {
        return none
    }
    return some(dir)
}

/// Land writes the reduced program into the corpus directory as name, or
/// as the input's own file name, after a line that says where it came
/// from. It never replaces a file already there (VT8: a corpus file is a
/// recorded case): the file is created with fs.CreateNew, which fails with
/// Exists. Returns the path written. O(program).
Land(a: &Arena, io: Io, dir: str, name: str, input: str, program: []u8): fs.Error|OutOfMemory!str from a {
    base := if name.Len() > 0 { name } else { BaseName(input) }
    path := try a.Fmt("{d}/{b}", (d: dir, b: base))
    header := try a.Fmt("// Reduced by oct_reduce from {b}.\n", (b: BaseName(input)))
    try fs.MakeDirAll(io, dir)
    var f := try fs.OpenWith(io, path, fs.CreateNew)
    onerr f.Abandon()
    try f.WriteAll(io, header.AsBytes())
    try f.WriteAll(io, program)
    try f.Close(io)
    return path
}

// BaseName is a path's last element.
BaseName(p: str): str from p {
    bs := p.AsBytes()
    var i := bs.Len()
    for i > 0 && bs[i - 1] != 0x2F && bs[i - 1] != 0x5C {
        i -= 1
    }
    return p[i..]
}

/// Lines counts a program's lines, a last line without `\n` included.
Lines(text: []u8): int {
    var n := 0
    for b in text {
        if b == 0xA {
            n += 1
        }
    }
    return if text.Len() > 0 && text[text.Len() - 1] != 0xA { n + 1 } else { n }
}
