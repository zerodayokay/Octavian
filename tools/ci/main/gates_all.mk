// Why: Orchestrates `oct_ci verify` and single-gate `g4`, `g5`, `g7`, and `g8` checks, and validates extended gate logs across G1..G8.
// What: `AllGateIds`, `VerifyArgs`, `ParseVerifyArgs`, `GateSelected`, `ParseExtendedGateLog`, `CheckG4Records`, `CheckG5Records`, `CheckG7Records`, `CheckG8Records`, `CheckAllGatesLog`, `RunLiveG2`, `RunLiveG4`, `RunLiveG5`, `RunLiveG6`, `RunLiveG7`, `RunLiveG8`, and `RunVerifyGatesCommand`.
// How: Invokes live verification binaries (`oct_helios_rules`, `oct_protosim`, `oct_fuzzdrive`, `oct_perimeter`, `oct_lint`, `oct_header`, `oct_abitest`, `oct_cagetest`, and doc/table checks) and validates pipe-delimited gate-log records.

import std.fs
import std.proc

/// Canonical gate ids G1..G8 verified by `oct_ci verify`.
const AllGateIds: [8]str = ["G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8"]

/// Parsed CLI options for `oct_ci verify` and `oct_ci g4|g5|g7|g8`.
struct VerifyArgs {
    root: str
    bins: str
    tier: str
    gates_csv: str
    include_release: bool
    show_help: bool
}

/// Parses arguments for `oct_ci verify` and `oct_ci g4|g5|g7|g8`.
ParseVerifyArgs(args: []str): BadArgs!VerifyArgs from args {
    var out := VerifyArgs(
        root: ".",
        bins: ".",
        tier: "T1",
        gates_csv: "all",
        include_release: false,
        show_help: false,
    )
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            out.show_help = true
            i += 1
        } else if arg == "--release" {
            out.include_release = true
            i += 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadArgs }
            out.root = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--root=") {
            out.root = arg[7..]
            if out.root.Len() == 0 { fail BadArgs }
            i += 1
        } else if arg == "--bins" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadArgs }
            out.bins = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--bins=") {
            out.bins = arg[7..]
            if out.bins.Len() == 0 { fail BadArgs }
            i += 1
        } else if arg == "--tier" {
            if i + 1 >= args.Len() { fail BadArgs }
            out.tier = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--tier=") {
            out.tier = arg[7..]
            i += 1
        } else if arg == "--gates" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 { fail BadArgs }
            out.gates_csv = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--gates=") {
            out.gates_csv = arg[8..]
            if out.gates_csv.Len() == 0 { fail BadArgs }
            i += 1
        } else {
            fail BadArgs
        }
    }
    if out.tier != "T1" && out.tier != "T2" {
        fail BadArgs
    }
    return out
}

/// Returns true iff `gate` (e.g. `"G4"`) is selected by `gates_csv` (`"all"` or comma-separated list).
GateSelected(gates_csv: str, gate: str): bool {
    if gates_csv == "all" || gates_csv == "ALL" || gates_csv.Len() == 0 {
        return true
    }
    for tok in gates_csv.Split(",") {
        if TrimAll(tok) == gate {
            return true
        }
    }
    return false
}

/// Pure gate-log record checks for G4 (Helios rules & protocol sim), G5 (fuzz replay / xeng),
/// G7 (perimeter & lint), and G8 (C ABI header/abitest, all-targets, required docs/scope).
///
/// Record schema:
/// helios_rules | <ok|fail> | <rules_checked>
/// protosim | <ok|fail> | <scenarios>
/// fuzz_replay | <targets> | <seeds> | <findings>
/// perimeter | <count> | <ceiling>
/// lint | <new_findings>
/// abi | <header_ok|fail> | <abitest_ok|fail>
/// docs | <readme|doc_index|test262_scope> | <ok|fail>
ParseExtendedGateLog(a: &Arena into findings, log: str, findings: mut List[CiFinding]): OutOfMemory!List[List[str]] from a {
    var out := List[List[str]].New(a)
    lines := try SplitLines(a, log)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        cols := try SplitPipe(a, line)
        want := match cols[0] {
            "diff" { 6 }
            "verifier" { 3 }
            "fuzz" { 6 }
            "cagetest" { 5 }
            "helios_rules" { 3 }
            "protosim" { 3 }
            "fuzz_replay" { 4 }
            "perimeter" { 3 }
            "lint" { 2 }
            "abi" { 3 }
            "docs" { 3 }
            _ { 0 }
        }
        if cols.Len() != want {
            try AddCiFinding(a, findings, "gates", try a.Fmt("malformed extended gate log line: {l}", (l: line)))
            continue
        }
        try out.Push(cols)
    }
    return out
}

/// Checks G4 records: `oct_helios_rules --check` passed (> 0 rules) and `oct_protosim sim` passed (> 0 scenarios).
CheckG4Records(a: &Arena into findings, recs: []List[str], findings: mut List[CiFinding]): OutOfMemory!void {
    var hr_seen := false
    var ps_seen := false
    for ri in 0..recs.Len() {
        r := recs[ri].Items()
        if r[0] == "helios_rules" {
            hr_seen = true
            n := CountOf(r[2])
            if r[1] != "ok" || n <= 0 {
                try AddCiFinding(a, findings, "G4", try a.Fmt("helios_rules check failed (status={s}, rules={n})", (s: r[1], n: n)))
            }
        } else if r[0] == "protosim" {
            ps_seen = true
            n := CountOf(r[2])
            if r[1] != "ok" || n <= 0 {
                try AddCiFinding(a, findings, "G4", try a.Fmt("protosim failed (status={s}, scenarios={n})", (s: r[1], n: n)))
            }
        }
    }
    if !hr_seen {
        try AddCiFinding(a, findings, "G4", "missing helios_rules record")
    }
    if !ps_seen {
        try AddCiFinding(a, findings, "G4", "missing protosim record")
    }
}

/// Checks G5 records: `oct_fuzzdrive replay` ran >= 18 targets with > 0 seeds and 0 findings.
CheckG5Records(a: &Arena into findings, recs: []List[str], findings: mut List[CiFinding]): OutOfMemory!void {
    var seen := false
    for ri in 0..recs.Len() {
        r := recs[ri].Items()
        if r[0] != "fuzz_replay" {
            continue
        }
        seen = true
        tgts := CountOf(r[1])
        seeds := CountOf(r[2])
        found := CountOf(r[3])
        if tgts < 18 {
            try AddCiFinding(a, findings, "G5", try a.Fmt("fuzz_replay covered only {t} targets (need >= 18)", (t: tgts)))
        }
        if seeds <= 0 {
            try AddCiFinding(a, findings, "G5", "fuzz_replay executed 0 seeds")
        }
        if found != 0 {
            try AddCiFinding(a, findings, "G5", try a.Fmt("fuzz_replay reported {f} finding(s)", (f: found)))
        }
    }
    if !seen {
        try AddCiFinding(a, findings, "G5", "missing fuzz_replay record")
    }
}

/// Checks G7 records: `oct_perimeter` count <= ceiling and `oct_lint` reported 0 new findings.
CheckG7Records(a: &Arena into findings, recs: []List[str], findings: mut List[CiFinding]): OutOfMemory!void {
    var p_seen := false
    var l_seen := false
    for ri in 0..recs.Len() {
        r := recs[ri].Items()
        if r[0] == "perimeter" {
            p_seen = true
            cnt := CountOf(r[1])
            ceil := CountOf(r[2])
            if cnt < 0 || ceil < 0 || cnt > ceil {
                try AddCiFinding(a, findings, "G7", try a.Fmt("perimeter unsafe count {c} exceeds ceiling {m}", (c: cnt, m: ceil)))
            }
        } else if r[0] == "lint" {
            l_seen = true
            n := CountOf(r[1])
            if n != 0 {
                try AddCiFinding(a, findings, "G7", try a.Fmt("oct_lint reported {n} new finding(s)", (n: n)))
            }
        }
    }
    if !p_seen {
        try AddCiFinding(a, findings, "G7", "missing perimeter record")
    }
    if !l_seen {
        try AddCiFinding(a, findings, "G7", "missing lint record")
    }
}

/// Checks G8 records: `oct_header check` ok, `oct_abitest` ok, and required docs (`readme`, `doc_index`, `test262_scope`) ok.
CheckG8Records(a: &Arena into findings, recs: []List[str], findings: mut List[CiFinding]): OutOfMemory!void {
    var abi_seen := false
    var doc_readme := false
    var doc_index := false
    var doc_scope := false
    for ri in 0..recs.Len() {
        r := recs[ri].Items()
        if r[0] == "abi" {
            abi_seen = true
            if r[1] != "ok" || r[2] != "ok" {
                try AddCiFinding(a, findings, "G8", try a.Fmt("C ABI check failed (header={h}, abitest={a})", (h: r[1], a: r[2])))
            }
        } else if r[0] == "docs" {
            if r[1] == "readme" {
                doc_readme = true
            } else if r[1] == "doc_index" {
                doc_index = true
            } else if r[1] == "test262_scope" {
                doc_scope = true
            }
            if r[2] != "ok" {
                try AddCiFinding(a, findings, "G8", try a.Fmt("doc check '{d}' failed", (d: r[1])))
            }
        }
    }
    if !abi_seen {
        try AddCiFinding(a, findings, "G8", "missing abi record")
    }
    if !doc_readme {
        try AddCiFinding(a, findings, "G8", "missing docs readme record")
    }
    if !doc_index {
        try AddCiFinding(a, findings, "G8", "missing docs doc_index record")
    }
    if !doc_scope {
        try AddCiFinding(a, findings, "G8", "missing docs test262_scope record")
    }
}

/// Validates all gates G2..G9 over an extended gate log at `milestone` / `tier`.
CheckAllGatesLog(a: &Arena, log: str, tier: str, milestone: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    recs := try ParseExtendedGateLog(a, log, mut findings)
    cfgs := try G2ConfigsFor(a, milestone)
    try CheckG2Configs(a, recs.Items(), tier, cfgs.Items(), mut findings)
    try CheckG3(a, recs.Items(), mut findings)
    try CheckG4Records(a, recs.Items(), mut findings)
    try CheckG5Records(a, recs.Items(), mut findings)
    g6_cfgs := try G6ConfigsFor(a, tier)
    try CheckG6(a, recs.Items(), tier, g6_cfgs.Items(), mut findings)
    try CheckG7Records(a, recs.Items(), mut findings)
    try CheckG8Records(a, recs.Items(), mut findings)
    try CheckG9(a, recs.Items(), tier, mut findings)
    return findings
}

ToolExePath(a: &Arena, bins: str, stem: str): OutOfMemory!str from a {
    ext := if Target.os == Os.Windows { ".exe" } else { "" }
    name := try a.Fmt("{s}{e}", (s: stem, e: ext))
    return try JoinPath(a, bins, name)
}

RunSubStep(sys: &System, label: str, argv: []str): OutOfMemory!bool {
    sys.Print("  [gate] {l} ... ", (l: label)) else {}
    res := proc.Run(sys.arena, sys.io, argv, b"", 4_194_304) else {
        sys.Print("FAIL (spawn error)\n") else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL (exit {c})\n", (c: res.code)) else {}
        err_s := str.From(res.stderr) else { "" }
        if err_s.Len() > 0 {
            sys.PrintErr("{e}\n", (e: err_s)) else {}
        }
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

/// Runs G4 live gate: `oct_helios_rules --check` and `oct_protosim sim` (plus release check when `include_release`).
RunLiveG4(sys: &System, mk_exe: str, root: str, bins: str, include_release: bool): OutOfMemory!bool {
    a := sys.arena
    hr := try ToolExePath(a, bins, "oct_helios_rules")
    ps := try ToolExePath(a, bins, "oct_protosim")
    var ok := true
    if !(try RunSubStep(sys, "G4 oct_helios_rules --check", [hr, "--check"][..])) {
        ok = false
    }
    if !(try RunSubStep(sys, "G4 oct_protosim sim", [ps, "sim"][..])) {
        ok = false
    }
    if include_release {
        if !(try RunSubStep(sys, "G4 mk build --release ./cmd/octavian", [mk_exe, "build", "--release", "-j", "4", try JoinPath(a, root, "cmd/octavian")][..])) {
            ok = false
        }
    }
    return ok
}

/// Runs G5 live gate: `oct_fuzzdrive check` and `oct_fuzzdrive replay` across all active fuzz corpora.
RunLiveG5(sys: &System, root: str, bins: str): OutOfMemory!bool {
    a := sys.arena
    fd := try ToolExePath(a, bins, "oct_fuzzdrive")
    fz := try ToolExePath(a, bins, "octavian_fuzz")
    var ok := true
    if !(try RunSubStep(sys, "G5 oct_fuzzdrive check", [fd, "check", "--root", root][..])) {
        ok = false
    }
    if !(try RunSubStep(sys, "G5 oct_fuzzdrive replay", [fd, "replay", "--root", root, "--exe", fz][..])) {
        ok = false
    }
    return ok
}

/// Runs G7 live gate: `oct_perimeter` (strict ceiling check) and `oct_lint` (carried-baseline check).
RunLiveG7(sys: &System, root: str, bins: str): OutOfMemory!bool {
    a := sys.arena
    perim := try ToolExePath(a, bins, "oct_perimeter")
    lint := try ToolExePath(a, bins, "oct_lint")
    var ok := true
    if !(try RunSubStep(sys, "G7 oct_perimeter", [perim, "--root", root][..])) {
        ok = false
    }
    if !(try RunSubStep(sys, "G7 oct_lint", [lint, "--root", root][..])) {
        ok = false
    }
    return ok
}

/// Verifies that required repository documentation and scope files exist and are non-empty.
CheckRequiredDocs(sys: &System, root: str): OutOfMemory!bool {
    a := sys.arena
    req := ["README.md", "doc/README.md", "doc/concurrency.md", "tests/test262/scope.txt"]
    var ok := true
    for rel in req {
        sys.Print("  [gate] G8 check {r} ... ", (r: rel)) else {}
        full := try JoinPath(a, root, rel)
        text := fs.ReadText(a, sys.io, full) else {
            sys.Print("FAIL (missing)\n") else {}
            ok = false
            continue
        }
        if TrimAll(text).Len() == 0 {
            sys.Print("FAIL (empty)\n") else {}
            ok = false
            continue
        }
        sys.Print("OK\n") else {}
    }
    return ok
}

/// Runs G8 live gate: `mk check --all-targets ./...`, `oct_header check`, `oct_abitest`, and required doc/scope checks.
RunLiveG8(sys: &System, mk_exe: str, root: str, bins: str): OutOfMemory!bool {
    a := sys.arena
    hdr := try ToolExePath(a, bins, "oct_header")
    abi := try ToolExePath(a, bins, "oct_abitest")

    var ok := true
    if !(try RunSubStep(sys, "G8 mk check --all-targets ./...", [mk_exe, "check", "-j", "4", "--all-targets", "./..."][..])) {
        ok = false
    }
    if !(try RunSubStep(sys, "G8 oct_header check", [hdr, "check"][..])) {
        ok = false
    }
    if !(try RunSubStep(sys, "G8 oct_abitest", [abi][..])) {
        ok = false
    }
    if !(try CheckRequiredDocs(sys, root)) {
        ok = false
    }
    return ok
}

/// Runs G2 live gate: `mk fmt --check engine|cmd|tools` and `mk check -j 4 ./...`.
RunLiveG2(sys: &System, mk_exe: str, root: str): OutOfMemory!bool {
    a := sys.arena
    var ok := true
    for dir in ["engine", "cmd", "tools"] {
        p := try JoinPath(a, root, dir)
        if !(try RunSubStep(sys, try a.Fmt("G2 mk fmt --check {d}", (d: dir)), [mk_exe, "fmt", "--check", p][..])) {
            ok = false
        }
    }
    if !(try RunSubStep(sys, "G2 mk check ./...", [mk_exe, "check", "-j", "4", "./..."][..])) {
        ok = false
    }
    return ok
}

/// Runs G6 live gate: `oct_cagetest --self-test` (must exit 0) and `--planted-fail` (must exit non-zero).
RunLiveG6(sys: &System, root: str, bins: str): OutOfMemory!bool {
    a := sys.arena
    ct := try ToolExePath(a, bins, "oct_cagetest")
    if !(try RunSubStep(sys, "G6 oct_cagetest --self-test", [ct, "--self-test", "--root", root, "--bins", bins][..])) {
        return false
    }
    sys.Print("  [gate] G6 oct_cagetest --planted-fail (must fail) ... ") else {}
    res := proc.Run(a, sys.io, [ct, "--planted-fail", "--root", root, "--bins", bins][..], b"", 65536) else {
        sys.Print("FAIL (spawn error)\n") else {}
        return false
    }
    if res.code == 0 {
        sys.Print("FAIL (unexpected exit 0)\n") else {}
        return false
    }
    sys.Print("OK (exit {c})\n", (c: res.code)) else {}
    return true
}

/// Executes `oct_ci verify` (or single-gate `g4`, `g5`, `g7`, `g8`) across G1..G8.
RunVerifyGatesCommand(sys: &System, fixed_gate: str, args: []str): OutOfMemory!bool {
    opts := ParseVerifyArgs(args) else {
        sys.PrintErr("oct_ci: invalid arguments for gate command\n") else {}
        PrintUsage(sys)
        return false
    }
    if opts.show_help {
        PrintUsage(sys)
        return true
    }
    a := sys.arena
    root := fs.Absolute(a, sys.io, opts.root) else { try DupStr(a, opts.root) }
    bins := fs.Absolute(a, sys.io, opts.bins) else { try DupStr(a, opts.bins) }
    mk_opt := try ResolvePinnedMk(sys, root)
    mk_exe := if m := mk_opt { fs.Absolute(a, sys.io, m) else { m } } else { "" }

    sel := if fixed_gate.Len() > 0 { fixed_gate } else { opts.gates_csv }
    var all_ok := true
    if GateSelected(sel, "G1") {
        if mk_exe.Len() == 0 || !(try RunG1Check(sys, mk_exe, root)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G2") {
        if mk_exe.Len() == 0 || !(try RunLiveG2(sys, mk_exe, root)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G3") {
        gtxt := fs.ReadText(a, sys.io, try JoinPath(a, root, "tools/ci/gates.txt")) else { "" }
        gt_f := try CheckGatesTxt(a, gtxt, "L8")
        if gt_f.Len() > 0 {
            PrintFindings(sys, gt_f.Items())
            all_ok = false
        }
    }
    if GateSelected(sel, "G4") {
        if !(try RunLiveG4(sys, mk_exe, root, bins, opts.include_release)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G5") {
        if !(try RunLiveG5(sys, root, bins)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G6") {
        if !(try RunLiveG6(sys, root, bins)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G7") {
        if !(try RunLiveG7(sys, root, bins)) {
            all_ok = false
        }
    }
    if GateSelected(sel, "G8") {
        if mk_exe.Len() == 0 || !(try RunLiveG8(sys, mk_exe, root, bins)) {
            all_ok = false
        }
    }
    return all_ok
}
