// Why: Implements `oct_fuzzdrive run` for bounded coverage-guided fuzzing of a single target.
// What: `RunArgs`, `ParseRunArgs`, `ParsePositive`, `CorpusDirOf`, `DictOf`, `RunCommand`, and `WriteResults`.
// How: Loads target seeds and optional dictionary tokens, drives `octavian_fuzz` via `RunChild`, persists new corpus inputs and `.report` findings, and logs coverage to `runs.txt`.

import drive
import std.fs
import std.time

/// The options of `run`.
struct RunArgs {
    target: str
    exe: str
    root: str
    corpus: str
    out: str
    execs: int
    seed: u64
    timeout_ms: int
    guided: bool
}

// Parses `run`'s arguments; `--target` and `--exe` are required.
ParseRunArgs(args: []str): BadCliArgs!RunArgs from args {
    var o := RunArgs(target: "", exe: "", root: ".", corpus: "", out: "fuzz-out", execs: 100_000, seed: 1, timeout_ms: 5000, guided: true)
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--unguided" {
            o.guided = false
            i += 1
            continue
        }
        if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
            fail BadCliArgs
        }
        val := args[i + 1]
        if arg == "--target" {
            o.target = val
        } else if arg == "--exe" {
            o.exe = val
        } else if arg == "--root" {
            o.root = val
        } else if arg == "--corpus" {
            o.corpus = val
        } else if arg == "--out" {
            o.out = val
        } else if arg == "--execs" {
            o.execs = ParsePositive(val) else { fail BadCliArgs }
        } else if arg == "--seed" {
            o.seed = Trunc[u64](ParsePositive(val) else { fail BadCliArgs })
        } else if arg == "--timeout-ms" {
            o.timeout_ms = ParsePositive(val) else { fail BadCliArgs }
        } else {
            fail BadCliArgs
        }
        i += 2
    }
    if o.target.Len() == 0 || o.exe.Len() == 0 {
        fail BadCliArgs
    }
    return o
}

// A positive decimal of at most 18 digits.
ParsePositive(s: str): ?int {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 18 {
        return none
    }
    var v := 0
    for b in bs {
        if b < 48 || b > 57 {
            return none
        }
        v = v * 10 + int(b - 48)
    }
    return if v > 0 { some(v) } else { none }
}

// The corpus directory of `o.target`: `--corpus`, else its row of tools/fuzz/targets.txt, else none (a test target
// such as `magic` starts from the empty corpus).
CorpusDirOf(a: &Arena, io: Io, o: &RunArgs): OutOfMemory!?str from a {
    if o.corpus.Len() > 0 {
        return some(try a.Fmt("{c}", (c: o.corpus)))
    }
    t_text := fs.ReadText(a, io, try JoinRoot(a, o.root, "tools/fuzz/targets.txt")) else {
        return none
    }
    rows := drive.ParseTargetsTxt(a, t_text) else {
        return none
    }
    row := drive.FindTarget(rows.Items(), o.target) else {
        return none
    }
    return some(try JoinRoot(a, o.root, row.corpus_dir))
}

// The target's dictionary, empty when it has none.
DictOf(a: &Arena, io: Io, o: &RunArgs): drive.FuzzError!List[List[u8]] from a {
    path := try a.Fmt("tools/fuzz/dict/{t}.dict", (t: o.target))
    text := fs.ReadText(a, io, try JoinRoot(a, o.root, path)) else {
        return List[List[u8]].New(a)
    }
    return try drive.ParseDict(a, text)
}

/// Runs `oct_fuzzdrive run`; false when the run could not start or found something.
RunCommand(sys: &System, args: []str): bool {
    o := ParseRunArgs(args) else {
        sys.PrintErr("oct_fuzzdrive run: --target <name> --exe <octavian_fuzz> [--root d] [--corpus d] [--out d] [--execs n] [--seed n] [--timeout-ms n] [--unguided]\n") else {}
        return false
    }
    a := sys.arena
    corpus_dir := CorpusDirOf(a, sys.io, &o) else { return false }
    var no_seeds := List[drive.CorpusSeed].New(a)
    seeds := if d := corpus_dir { drive.LoadCorpusSeeds(a, sys.io, d) else { no_seeds } } else { no_seeds }
    dict := DictOf(a, sys.io, &o) else {
        sys.PrintErr("oct_fuzzdrive run: bad dictionary for {t}\n", (t: o.target)) else {}
        return false
    }
    cfg := drive.GuideConfig(seed: o.seed, max_len: drive.DriverMaxLen, guided: o.guided)
    var g := drive.Guide.New(a, cfg, seeds.Items(), dict.Items()) else { return false }
    flag := a.Fmt("--fuzz-target={t}", (t: o.target)) else { return false }
    argv := [o.exe, flag]
    drive.RunChild(a, sys.io, argv[..], mut g, o.execs, time.Millis(i64(o.timeout_ms))) else {
        sys.PrintErr("oct_fuzzdrive run: cannot start {e}\n", (e: o.exe)) else {}
        return false
    }
    WriteResults(sys, &o, corpus_dir, &g, seeds.Len()) else {
        sys.PrintErr("oct_fuzzdrive run: cannot write results under {d}\n", (d: o.out)) else {}
        return false
    }
    mode := if o.guided { "guided" } else { "unguided" }
    sys.Print("{t}\t{m}\tseed={s}\texecs={e}\tcoverage={c}\tkept={k}\tfindings={f}\n", (t: o.target, m: mode, s: o.seed, e: g.execs, c: g.coverage, k: g.Kept(), f: g.findings.Len())) else {}
    return g.findings.Len() == 0
}

// Writes the kept inputs past the seeds into the corpus directory, each finding and its `.report` into `o.out`, and
// the run's line into `<out>/runs.txt`.
WriteResults(sys: &System, o: &RunArgs, corpus_dir: ?str, g: &drive.Guide, seeds: int): drive.FuzzError!void {
    a := sys.arena
    io := sys.io
    fs.MakeDirAll(io, o.out) else { fail drive.CorpusIoError }
    if d := corpus_dir {
        fs.MakeDirAll(io, d) else { fail drive.CorpusIoError }
        for i in seeds..g.Kept() {
            input := g.KeptInput(i)
            name := try a.Fmt("{d}/guided-{h}", (d: d, h: drive.HashHex(a, input) else { fail OutOfMemory }))
            fs.WriteAll(io, name, input) else { fail drive.CorpusIoError }
        }
    }
    for i in 0..g.findings.Len() {
        f := &g.findings[i]
        // Named by the signature's hash, so a later run's finding of the same bug lands on the same file.
        sig := drive.HashHex(a, f.signature.AsBytes()) else { fail OutOfMemory }
        base := try a.Fmt("{o}/{t}-{h}", (o: o.out, t: o.target, h: sig))
        fs.WriteAll(io, base, f.input.Items()) else { fail drive.CorpusIoError }
        kind := if f.kind == drive.ExecKind.Hang { "hang" } else { "crash" }
        report := try a.Fmt(
            "target: {t}\nkind: {k}\nsignature: {s}\nhits: {h}\ninput_bytes: {n}\nseed: {sd}\n",
            (t: o.target, k: kind, s: f.signature, h: f.hits, n: f.input.Len(), sd: o.seed),
        )
        fs.WriteAll(io, try a.Fmt("{b}.report", (b: base)), report.AsBytes()) else { fail drive.CorpusIoError }
    }
    runs := try a.Fmt("{o}/runs.txt", (o: o.out))
    old := fs.ReadText(a, io, runs) else { "" }
    line := try a.Fmt("{p}{t} seed={s} execs={e} coverage={c} findings={f}\n", (p: old, t: o.target, s: o.seed, e: g.execs, c: g.coverage, f: g.findings.Len()))
    fs.WriteAll(io, runs, line.AsBytes()) else { fail drive.CorpusIoError }
}
