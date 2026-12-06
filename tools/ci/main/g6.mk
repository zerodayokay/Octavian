// Why: Drives the G6 pointer-cage CI check (`oct_ci g6`) using `oct_cagetest`.
// What: `G6Args`, `ParseG6Args`, and `RunG6Command`.
// How: Validates the `G6` entry in `tools/ci/gates.txt`, runs `oct_cagetest --self-test` and `--planted-fail`, executes the configured tier matrix, and validates emitted `cagetest` records with `CheckG6`.

import std.fs
import std.proc

/// Parsed options for `oct_ci g6`.
struct G6Args {
    root: str
    bins: str
    tier: str
    show_help: bool
}

/// Parses arguments after `oct_ci g6`.
ParseG6Args(args: []str): BadArgs!G6Args from args {
    var root := "."
    var bins := "."
    var tier := "T2"
    var show_help := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            show_help = true
            i += 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadArgs }
            root = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--root=") {
            root = arg[7..]
            if root.Len() == 0 { fail BadArgs }
            i += 1
        } else if arg == "--bins" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadArgs }
            bins = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--bins=") {
            bins = arg[7..]
            if bins.Len() == 0 { fail BadArgs }
            i += 1
        } else if arg == "--tier" {
            if i + 1 >= args.Len() { fail BadArgs }
            tier = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--tier=") {
            tier = arg[7..]
            i += 1
        } else {
            fail BadArgs
        }
    }
    if tier != "T1" && tier != "T2" {
        fail BadArgs
    }
    return G6Args(root: root, bins: bins, tier: tier, show_help: show_help)
}

/// Runs `oct_ci g6`: verifies `tools/ci/gates.txt` maps G6 to `oct_cagetest`, executes `oct_cagetest.exe`,
/// checks `CheckG6` over its emitted records, and verifies `--planted-fail` exits non-zero.
RunG6Command(sys: &System, args: []str): OutOfMemory!bool {
    opts := ParseG6Args(args) else {
        sys.PrintErr("oct_ci g6: invalid arguments\n") else {}
        PrintUsage(sys)
        return false
    }
    if opts.show_help {
        PrintUsage(sys)
        return true
    }

    a := sys.arena
    abs_root := fs.Absolute(a, sys.io, opts.root) else {
        sys.PrintErr("oct_ci g6: cannot resolve root '{r}'\n", (r: opts.root)) else {}
        return false
    }
    abs_bins := fs.Absolute(a, sys.io, opts.bins) else {
        sys.PrintErr("oct_ci g6: cannot resolve bins '{b}'\n", (b: opts.bins)) else {}
        return false
    }

    // 1. Verify tools/ci/gates.txt entry for G6.
    sys.Print("[ci] VT19 G6 mapping (tools/ci/gates.txt) ... ") else {}
    gpath := try JoinPath(a, abs_root, "tools/ci/gates.txt")
    gtext := fs.ReadText(a, sys.io, gpath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT19] cannot read {p}\n", (p: gpath)) else {}
        return false
    }
    vt19 := try CheckGatesTxt(a, gtext, "L6")
    for f in vt19.Items() {
        if ContainsSub(f.detail, "G6") || ContainsSub(f.detail, "malformed") {
            sys.Print("FAIL\n") else {}
            sys.PrintErr("  [{chk}] {d}\n", (chk: f.check, d: f.detail)) else {}
            return false
        }
    }
    sys.Print("OK\n") else {}

    cagetest_exe := try JoinPath(a, abs_bins, "oct_cagetest.exe")
    _ = fs.Stat(sys.io, cagetest_exe) else {
        sys.PrintErr("oct_ci g6: oct_cagetest.exe not found at {p}\n", (p: cagetest_exe)) else {}
        return false
    }

    // 2. Run oct_cagetest.exe --self-test and --planted-fail negative verification.
    st_argv := [cagetest_exe, "--root", abs_root, "--self-test"]
    if !(try RunStep(sys, "oct_cagetest --self-test", st_argv[..])) {
        return false
    }
    pf_argv := [cagetest_exe, "--planted-fail", "--config=ray"]
    pf_res := proc.Run(a, sys.io, pf_argv[..], b"", 16384) else {
        sys.PrintErr("[ci] oct_cagetest --planted-fail: spawn error\n") else {}
        return false
    }
    if pf_res.code == 0 {
        sys.PrintErr("[ci] oct_cagetest --planted-fail unexpectedly exited 0\n") else {}
        return false
    }

    // 3. Run oct_cagetest.exe across all target configs for opts.tier and verify CheckG6.
    var run_argv := List[str].New(a)
    for s in [cagetest_exe, "--root", abs_root, "--bins", abs_bins, "--tier", opts.tier] {
        try run_argv.Push(try DupStr(a, s))
    }
    if opts.tier == "T2" {
        try run_argv.Push("--all-configs")
    }
    sys.Print("[ci] oct_cagetest ({t}) ... ", (t: opts.tier)) else {}
    res := proc.Run(a, sys.io, run_argv.Items(), b"", 16_777_216) else {
        sys.Print("FAIL (spawn error)\n") else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL (exit {c})\n", (c: res.code)) else {}
        err_s := str.From(res.stderr) else { "" }
        if err_s.Len() > 0 {
            sys.PrintErr("{s}\n", (s: err_s)) else {}
        }
        return false
    }
    out_s := str.From(res.stdout) else { "" }
    var g6_log := Text.New(a)
    for raw in out_s.Lines() {
        line := TrimAll(raw)
        if line.StartsWith("cagetest | ") {
            try g6_log.Push(try a.Fmt("{l}\n", (l: line)))
        }
    }
    var findings := List[CiFinding].New(a)
    recs := try ParseGateLog(a, g6_log.Str(), mut findings)
    cfgs := try G6ConfigsFor(a, opts.tier)
    try CheckG6(a, recs.Items(), opts.tier, cfgs.Items(), mut findings)
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}
