// Why: Implements `oct_fuzzdrive replay` to deterministically replay stored corpora against persistent fuzz targets.
// What: `ReplayArgs`, `ParseReplayArgs`, `FileExistsFuzz`, `ResolveReplayRoot`, `DirNameFuzz`, `ResolveFuzzExe`, and `ReplayCommand`.
// How: Runs each active (or `--target`-filtered) corpus through `octavian_fuzz --fuzz-target=<name>` via `RunChild` and fails immediately on any crash or hang.

import drive
import std.fs
import std.time

struct ReplayArgs {
    root: str
    exe: str
    target_filter: str
    timeout_ms: int
}

ParseReplayArgs(args: []str): BadCliArgs!ReplayArgs from args {
    var o := ReplayArgs(root: "", exe: "", target_filter: "", timeout_ms: 5000)
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadCliArgs }
            o.root = args[i + 1]
            i += 2
        } else if arg.Len() > 7 && arg[0..7] == "--root=" {
            o.root = arg[7..]
            i += 1
        } else if arg == "--exe" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadCliArgs }
            o.exe = args[i + 1]
            i += 2
        } else if arg.Len() > 6 && arg[0..6] == "--exe=" {
            o.exe = arg[6..]
            i += 1
        } else if arg == "--target" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadCliArgs }
            o.target_filter = args[i + 1]
            i += 2
        } else if arg.Len() > 9 && arg[0..9] == "--target=" {
            o.target_filter = arg[9..]
            i += 1
        } else if arg == "--timeout-ms" {
            if i + 1 >= args.Len() { fail BadCliArgs }
            o.timeout_ms = ParsePositive(args[i + 1]) else { fail BadCliArgs }
            i += 2
        } else if arg.Len() > 13 && arg[0..13] == "--timeout-ms=" {
            o.timeout_ms = ParsePositive(arg[13..]) else { fail BadCliArgs }
            i += 1
        } else {
            fail BadCliArgs
        }
    }
    return o
}

FileExistsFuzz(io: Io, path: str): bool {
    match fs.Stat(io, path) {
        ok(_) { return true }
        err(_) { return false }
    }
}

ResolveReplayRoot(a: &Arena, io: Io, explicit: str): OutOfMemory!str from a {
    if explicit.Len() > 0 {
        return try a.Fmt("{s}", (s: explicit))
    }
    for cand in [".", "..", "../.."] {
        probe := try JoinRoot(a, cand, "tools/fuzz/targets.txt")
        if FileExistsFuzz(io, probe) {
            return try a.Fmt("{s}", (s: cand))
        }
    }
    return try a.Fmt(".")
}

DirNameFuzz(a: &Arena, path: str): OutOfMemory!str from a {
    bs := path.AsBytes()
    var last: int = -1
    for i in 0..bs.Len() {
        if bs[i] == 47 || bs[i] == 92 {
            last = i
        }
    }
    if last <= 0 {
        return try a.Fmt(".")
    }
    return try a.Fmt("{s}", (s: path[0..last]))
}

ResolveFuzzExe(sys: &System, explicit: str, root: str): OutOfMemory!?str from sys.arena {
    a := sys.arena
    if explicit.Len() > 0 {
        if FileExistsFuzz(sys.io, explicit) {
            return some(fs.Absolute(a, sys.io, explicit) else { try a.Fmt("{s}", (s: explicit)) })
        }
        return none
    }
    exe_name := if Target.os == Os.Windows { "octavian_fuzz.exe" } else { "octavian_fuzz" }
    c1 := try a.Fmt("./{e}", (e: exe_name))
    if FileExistsFuzz(sys.io, c1) {
        return some(fs.Absolute(a, sys.io, c1) else { c1 })
    }
    if sys.args.Len() > 0 {
        d := try DirNameFuzz(a, sys.args[0])
        c2 := try JoinRoot(a, d, exe_name)
        if FileExistsFuzz(sys.io, c2) {
            return some(fs.Absolute(a, sys.io, c2) else { c2 })
        }
    }
    c3 := try JoinRoot(a, root, exe_name)
    if FileExistsFuzz(sys.io, c3) {
        return some(fs.Absolute(a, sys.io, c3) else { c3 })
    }
    return none
}

/// Runs `oct_fuzzdrive replay`: executes every seed of every active target in a real persistent
/// `octavian_fuzz --fuzz-target=<name>` child process and returns `true` iff 0 crashes/panics/hangs occurred.
ReplayCommand(sys: &System, args: []str): bool {
    o := ParseReplayArgs(args) else {
        sys.PrintErr("oct_fuzzdrive replay: [--root <dir>] [--exe <octavian_fuzz>] [--target <name>] [--timeout-ms <n>]\n") else {}
        return false
    }
    a := sys.arena
    root := ResolveReplayRoot(a, sys.io, o.root) else { return false }
    exe := (ResolveFuzzExe(sys, o.exe, root) else { return false }) else {
        sys.PrintErr("oct_fuzzdrive replay: octavian_fuzz binary not found (build ./cmd/octavian or pass --exe)\n") else {}
        return false
    }
    tpath := JoinRoot(a, root, "tools/fuzz/targets.txt") else { return false }
    t_text := fs.ReadText(a, sys.io, tpath) else {
        sys.PrintErr("oct_fuzzdrive replay: cannot read {p}\n", (p: tpath)) else {}
        return false
    }
    rows := drive.ParseTargetsTxt(a, t_text) else {
        sys.PrintErr("oct_fuzzdrive replay: malformed {p}\n", (p: tpath)) else {}
        return false
    }

    var empty_dict := List[List[u8]].New(a)
    var targets_run := 0
    var seeds_run := 0
    var total_findings := 0
    var total_cov := 0

    for row in rows.Items() {
        if o.target_filter.Len() > 0 {
            if row.target != o.target_filter {
                continue
            }
        } else if row.status != drive.TargetStatus.Active {
            continue
        }
        cdir := JoinRoot(a, root, row.corpus_dir) else { return false }
        seeds := drive.LoadCorpusSeeds(a, sys.io, cdir) else {
            sys.PrintErr("oct_fuzzdrive replay: cannot load corpus '{d}' for target '{t}'\n", (d: cdir, t: row.target)) else {}
            return false
        }
        if seeds.Len() == 0 {
            sys.PrintErr("oct_fuzzdrive replay: empty corpus '{d}' for target '{t}'\n", (d: cdir, t: row.target)) else {}
            return false
        }
        cfg := drive.GuideConfig(seed: 1, max_len: drive.DriverMaxLen, guided: false)
        var g := drive.Guide.New(a, cfg, seeds.Items(), empty_dict.Items()) else { return false }
        flag := a.Fmt("--fuzz-target={t}", (t: row.target)) else { return false }
        argv := [exe, flag]
        drive.RunChild(a, sys.io, argv[..], mut g, seeds.Len(), time.Millis(i64(o.timeout_ms))) else {
            sys.PrintErr("oct_fuzzdrive replay: failed to start '{e} {f}'\n", (e: exe, f: flag)) else {}
            return false
        }
        targets_run += 1
        seeds_run += g.execs
        total_cov += g.coverage
        total_findings += g.findings.Len()
        status_s := if g.findings.Len() == 0 { "OK" } else { "FAIL" }
        sys.Print("replay | {t} | seeds={n} | cov={c} | findings={f} | {st}\n", (t: row.target, n: g.execs, c: g.coverage, f: g.findings.Len(), st: status_s)) else {}
        for fi in 0..g.findings.Len() {
            f := &g.findings[fi]
            sys.PrintErr("  [FINDING] {t}: {sig}\n", (t: row.target, sig: f.signature)) else {}
        }
    }

    if targets_run == 0 {
        sys.PrintErr("oct_fuzzdrive replay: no matching fuzz targets found\n") else {}
        return false
    }
    sys.Print("oct_fuzzdrive replay: {st} ({t} targets, {s} seeds, {c} cov-ids, {f} findings)\n", (
        st: if total_findings == 0 { "PASS" } else { "FAIL" },
        t: targets_run,
        s: seeds_run,
        c: total_cov,
        f: total_findings,
    )) else {}
    return total_findings == 0
}
