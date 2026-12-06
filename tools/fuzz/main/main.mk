// Why: CLI dispatcher and registry validator for `oct_fuzzdrive` (`verify`, `run`, `replay`).
// What: `BadCliArgs`, `ParseRootArg`, `JoinRoot`, `EndsWith`, `VerifyFuzzRegistry`, `PrintUsage`, and `Main`.
// How: Validates `targets.txt`, `stack-audit.txt`, and non-empty active target corpora under `--root`, or dispatches to `RunCommand` / `ReplayCommand`.

import drive
import std.fs
import std.proc

error BadCliArgs

// Parses `--root <dir>` or `--root=<dir>` from CLI arguments after subcommand.
ParseRootArg(args: []str): BadCliArgs!str from args {
    var root := "."
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadCliArgs
            }
            root = args[i + 1]
            i += 2
        } else if arg.Len() > 7 && arg[0..7] == "--root=" {
            root = arg[7..arg.Len()]
            i += 1
        } else {
            fail BadCliArgs
        }
    }
    return root
}

// Joins root and rel with '/'.
JoinRoot(a: &Arena, root: str, rel: str): OutOfMemory!str from a {
    if root.Len() == 0 || root == "." {
        return try a.Fmt("{r}", (r: rel))
    }
    return try a.Fmt("{l}/{r}", (l: root, r: rel))
}

// Returns true iff `s` ends with `suffix`.
EndsWith(s: str, suffix: str): bool {
    if s.Len() < suffix.Len() {
        return false
    }
    return s[s.Len() - suffix.Len()..s.Len()] == suffix
}

// Validates tools/fuzz/targets.txt, tools/fuzz/stack-audit.txt, and active corpora under `root`.
VerifyFuzzRegistry(a: &Arena, io: Io, root: str): OutOfMemory!bool {
    tpath := try JoinRoot(a, root, "tools/fuzz/targets.txt")
    apath := try JoinRoot(a, root, "tools/fuzz/stack-audit.txt")
    t_text := fs.ReadText(a, io, tpath) else { return false }
    a_text := fs.ReadText(a, io, apath) else { return false }
    targets := drive.ParseTargetsTxt(a, t_text) else { return false }
    audits := drive.ParseStackAuditTxt(a, a_text) else { return false }

    // Every audit row must refer to a registered target.
    for ar in audits.Items() {
        if drive.FindTarget(targets.Items(), ar.target).IsNone() {
            return false
        }
    }
    // Every active target must have a matching audit row and a non-empty corpus.
    for t in targets.Items() {
        if t.status == drive.TargetStatus.Active {
            ar := drive.FindAuditRow(audits.Items(), t.target) else { return false }
            if ar.member_dir != t.member_dir {
                return false
            }
            suff := try a.Fmt(".{f}", (f: t.fuzz_fn))
            if ar.stack_symbol != t.fuzz_fn && !EndsWith(ar.stack_symbol, suff) {
                return false
            }
            cdir := try JoinRoot(a, root, t.corpus_dir)
            seeds := drive.LoadCorpusSeeds(a, io, cdir) else { return false }
            if seeds.Len() == 0 {
                return false
            }
        }
    }
    return true
}

PrintUsage(sys: &System) {
    sys.Print(
        "usage: oct_fuzzdrive <command> [options]\n\ncommands:\n  list [--root <dir>]    List registered G1 fuzz targets and their status.\n  check [--root <dir>]   Validate targets.txt, stack-audit.txt, and active seed corpora.\n  replay [--root d] [--exe <octavian_fuzz>] [--target name] [--timeout-ms n]\n                         Replay every seed of every active target in real octavian_fuzz children (O15B).\n  run --target <name> --exe <octavian_fuzz> [--root d] [--corpus d] [--out d] [--execs n] [--seed n] [--timeout-ms n] [--unguided]\n                         Guided run of one target against the persistent octavian_fuzz child (L1-106).\n",
    ) else {}
}

/// Entry point for the `oct_fuzzdrive` tool.
export Main(sys: &System) {
    _ = drive.Layer()
    if sys.args.Len() < 2 {
        PrintUsage(sys)
        proc.Exit(2)
    }
    cmd := sys.args[1]
    if cmd == "-h" || cmd == "--help" {
        PrintUsage(sys)
        return
    }
    rest := sys.args[2..sys.args.Len()]
    if cmd == "run" {
        if !RunCommand(sys, rest) {
            proc.Exit(1)
        }
        return
    }
    if cmd == "replay" {
        if !ReplayCommand(sys, rest) {
            proc.Exit(1)
        }
        return
    }
    root := ParseRootArg(rest) else {
        sys.PrintErr("oct_fuzzdrive: invalid arguments\n") else {}
        PrintUsage(sys)
        proc.Exit(2)
    }
    if cmd == "list" {
        tpath := JoinRoot(sys.arena, root, "tools/fuzz/targets.txt") else { proc.Exit(1) }
        t_text := fs.ReadText(sys.arena, sys.io, tpath) else {
            sys.PrintErr("oct_fuzzdrive: cannot read {p}\n", (p: tpath)) else {}
            proc.Exit(1)
        }
        targets := drive.ParseTargetsTxt(sys.arena, t_text) else {
            sys.PrintErr("oct_fuzzdrive: invalid targets.txt\n") else {}
            proc.Exit(1)
        }
        for t in targets.Items() {
            st := match t.status {
                drive.TargetStatus.Active { "active" }
                drive.TargetStatus.Planned { "planned" }
            }
            sys.Print("{n}\t{st}\t{m}/{mod}.{func}\n", (n: t.target, st: st, m: t.member_dir, mod: t.module, func: t.fuzz_fn)) else {}
        }
        return
    }
    if cmd == "check" {
        ok := VerifyFuzzRegistry(sys.arena, sys.io, root) else { proc.Exit(1) }
        if !ok {
            sys.PrintErr("oct_fuzzdrive check: FAILED\n") else {}
            proc.Exit(1)
        }
        sys.Print("oct_fuzzdrive check: OK\n") else {}
        return
    }
    sys.PrintErr("oct_fuzzdrive: unknown command '{c}'\n", (c: cmd)) else {}
    PrintUsage(sys)
    proc.Exit(2)
}
