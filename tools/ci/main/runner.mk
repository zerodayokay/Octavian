// Why: Orchestrates the `oct_ci t0` and `oct_ci t1` validation pipelines across builds, tests, lint, perimeter, headers, imports, and gate logs.
// What: `GateArgs`, `ParseGateArgs`, `RunStepInDir`, `ResolvePinnedMk`, `RunNegativeTests`, `RunShellVersionCheck`, `RunShellVt3Check`, `RunBinarySentinelCheck`, `RunShippingImportCheck`, `CarriedLintBaseline`, `T1LintCmd`, `RunT0`, and `RunT1`.
// How: Resolves the pinned `mk` and LLVM tools, builds dev/release/checked/Linux targets into isolated scratch directories, runs `oct_lint`/`oct_perimeter`/`oct_header`/`oct_helios_rules`, checks PE imports and sentinels, and delegates milestone stage jobs to `l1jobs.mk`.

import std.fs
import std.proc

// Parsed CLI arguments for `oct_ci t0` and `oct_ci t1`.
struct GateArgs {
    root: str
    milestone: str
    today: str
    show_help: bool
}

// ParseGateArgs parses arguments after `oct_ci t0` or `oct_ci t1`.
ParseGateArgs(args: []str): BadArgs!GateArgs from args {
    var root := "."
    var milestone := "L0"
    var today := ""
    var show_help := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            show_help = true
            i = i + 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            root = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--root=") {
            root = arg[7..arg.Len()]
            if root.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else if arg == "--milestone" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            milestone = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--milestone=") {
            milestone = arg[12..arg.Len()]
            if milestone.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else if arg == "--today" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            today = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--today=") {
            today = arg[8..arg.Len()]
            if today.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else {
            fail BadArgs
        }
    }
    return GateArgs(root: root, milestone: milestone, today: today, show_help: show_help)
}

// JoinPath joins two relative or absolute path segments using '/'.
JoinPath(a: &Arena, left: str, right: str): OutOfMemory!str from a {
    if left.Len() == 0 || left == "." {
        return try DupStr(a, right)
    }
    return try a.Fmt("{l}/{r}", (l: left, r: right))
}

// PrintFindings prints every finding to stderr.
PrintFindings(sys: &System, findings: []CiFinding) {
    for f in findings {
        sys.PrintErr("  [{chk}] {d}\n", (chk: f.check, d: f.detail)) else {}
    }
}

// RunStepInDir runs a subprocess with working directory set to `dir` via `cmd.exe /d /c`.
RunStepInDir(sys: &System, label: str, dir: str, argv: []str): OutOfMemory!bool {
    sys.Print("[ci] {l} ... ", (l: label)) else {}
    shell_argv := try InDirArgv(sys.arena, dir, argv)
    res := proc.Run(sys.arena, sys.io, shell_argv.Items(), b"", 33_554_432) else {
        sys.Print("FAIL (spawn error)\n") else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL (exit {c})\n", (c: res.code)) else {}
        if res.stdout.Len() > 0 {
            match str.From(res.stdout) {
                ok(out_s) {
                    sys.PrintErr("{s}\n", (s: out_s)) else {}
                }
                err(_) {}
            }
        }
        if res.stderr.Len() > 0 {
            match str.From(res.stderr) {
                ok(err_s) {
                    sys.PrintErr("{s}\n", (s: err_s)) else {}
                }
                err(_) {}
            }
        }
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunQuietInDir runs a subprocess in `dir` without printing a [ci] banner, returning true on exit 0.
RunQuietInDir(sys: &System, dir: str, argv: []str): OutOfMemory!bool {
    shell_argv := try InDirArgv(sys.arena, dir, argv)
    res := proc.Run(sys.arena, sys.io, shell_argv.Items(), b"", 4_194_304) else {
        sys.Print("FAIL (baseline build spawn)\n") else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL (baseline build exit {c})\n", (c: res.code)) else {}
        match str.From(res.stderr) {
            ok(err_s) {
                sys.PrintErr("{s}\n", (s: err_s)) else {}
            }
            err(_) {}
        }
        return false
    }
    return true
}

// RunStep runs a subprocess and reports stdout/stderr on failure.
RunStep(sys: &System, label: str, argv: []str): OutOfMemory!bool {
    sys.Print("[ci] {l} ... ", (l: label)) else {}
    res := proc.Run(sys.arena, sys.io, argv, b"", 33_554_432) else {
        sys.Print("FAIL (spawn error)\n") else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL (exit {c})\n", (c: res.code)) else {}
        if res.stdout.Len() > 0 {
            match str.From(res.stdout) {
                ok(out_s) {
                    sys.PrintErr("{s}\n", (s: out_s)) else {}
                }
                err(_) {}
            }
        }
        if res.stderr.Len() > 0 {
            match str.From(res.stderr) {
                ok(err_s) {
                    sys.PrintErr("{s}\n", (s: err_s)) else {}
                }
                err(_) {}
            }
        }
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunStepInRoot runs argv in CWD when root is ".", or in abs_root via RunStepInDir otherwise.
RunStepInRoot(sys: &System, label: str, root: str, abs_root: str, argv: []str): OutOfMemory!bool {
    if root == "." {
        return try RunStep(sys, label, argv)
    }
    return try RunStepInDir(sys, label, abs_root, argv)
}

// ResolvePinnedMk reads MK_VERSION, locates the pinned mk binary, and verifies its build id (CS2).
ResolvePinnedMk(sys: &System, root: str): OutOfMemory!?str from sys.arena {
    pin_path := try JoinPath(sys.arena, root, "MK_VERSION")
    pin_text := fs.ReadText(sys.arena, sys.io, pin_path) else {
        sys.PrintErr("oct_ci: cannot read {p}\n", (p: pin_path)) else {}
        return none
    }
    pin := ParseMkVersion(pin_text) else {
        sys.PrintErr("oct_ci: malformed MK_VERSION at {p}\n", (p: pin_path)) else {}
        return none
    }
    rel_opt := try ExtractMkVersionField(sys.arena, pin_text, "path")
    rel := rel_opt else {
        sys.PrintErr("oct_ci: MK_VERSION missing 'path:' field\n") else {}
        return none
    }
    mk_exe := try JoinPath(sys.arena, root, rel)
    _ = fs.Stat(sys.io, mk_exe) else {
        sys.PrintErr("oct_ci: pinned mk binary not found at {p}\n", (p: mk_exe)) else {}
        return none
    }
    ver_argv := [mk_exe, "version"]
    res := proc.Run(sys.arena, sys.io, ver_argv[..], b"", 16384) else {
        sys.PrintErr("oct_ci: failed to run '{p} version'\n", (p: mk_exe)) else {}
        return none
    }
    if res.code != 0 {
        sys.PrintErr("oct_ci: '{p} version' exited {c}\n", (p: mk_exe, c: res.code)) else {}
        return none
    }
    ver_out := str.From(res.stdout) else { "" }
    if !ContainsSub(ver_out, pin.NativeBuild()) {
        sys.PrintErr(
            "oct_ci: mk build id mismatch (expected {w}, got {g})\n",
            (w: pin.NativeBuild(), g: TrimAll(ver_out)),
        ) else {}
        return none
    }
    return some(mk_exe)
}

// ResolveLlvmObjdump locates llvm-objdump via MK_LLVM, PATH, or standard LLVM install directory.
ResolveLlvmObjdump(sys: &System): OutOfMemory!?str from sys.arena {
    if llvm_dir := sys.Env("MK_LLVM") {
        if llvm_dir.Len() > 0 {
            cands := [
                try sys.arena.Fmt("{d}/llvm-objdump.exe", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/llvm-objdump", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/bin/llvm-objdump.exe", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/bin/llvm-objdump", (d: llvm_dir)),
            ]
            for c in cands {
                match fs.Stat(sys.io, c) {
                    ok(_) { return some(c) }
                    err(_) {}
                }
            }
        }
    }
    probe := ["llvm-objdump", "--version"]
    match proc.Run(sys.arena, sys.io, probe[..], b"", 4096) {
        ok(res) {
            if res.code == 0 {
                return some(try DupStr(sys.arena, "llvm-objdump"))
            }
        }
        err(_) {}
    }
    fallback := "C:/Program Files/LLVM/bin/llvm-objdump.exe"
    match fs.Stat(sys.io, fallback) {
        ok(_) { return some(try DupStr(sys.arena, fallback)) }
        err(_) {}
    }
    return none
}

// ResolveTodayYmd returns override if non-empty, else queries Python for today's YYYY-MM-DD date.
ResolveTodayYmd(sys: &System, override: str): OutOfMemory!?str from sys.arena {
    if override.Len() > 0 {
        return some(try DupStr(sys.arena, override))
    }
    argv := ["py", "-I", "-X", "utf8", "-c", "import datetime; print(datetime.date.today().isoformat())"]
    res := proc.Run(sys.arena, sys.io, argv[..], b"", 1024) else {
        return none
    }
    if res.code != 0 {
        return none
    }
    out := str.From(res.stdout) else { return none }
    trimmed := TrimAll(out)
    if dt := ParseDateYmd(trimmed) {
        _ = dt
        return some(try DupStr(sys.arena, trimmed))
    }
    return none
}

// CheckWorkspaceVersion runs the MK_VERSION vs cmd/octavian/version/version.mk check.
CheckWorkspaceVersion(sys: &System, root: str): OutOfMemory!bool {
    sys.Print("[ci] version agreement (MK_VERSION <-> oct_shell.version) ... ") else {}
    pin_path := try JoinPath(sys.arena, root, "MK_VERSION")
    ver_path := try JoinPath(sys.arena, root, "cmd/octavian/version/version.mk")
    pin_text := fs.ReadText(sys.arena, sys.io, pin_path) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  cannot read {p}\n", (p: pin_path)) else {}
        return false
    }
    ver_text := fs.ReadText(sys.arena, sys.io, ver_path) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  cannot read {p}\n", (p: ver_path)) else {}
        return false
    }
    findings := try CheckVersionAgreement(sys.arena, pin_text, ver_text)
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// CollectNegCases recursively discovers all tests/neg/<member>/<case> directories with expect.txt.
CollectNegCases(a: &Arena into out, io: Io, dir_path: str, out: mut List[str]): OutOfMemory!void {
    exp_path := try JoinPath(a, dir_path, "expect.txt")
    match fs.Stat(io, exp_path) {
        ok(_) {
            try out.Push(try DupStr(a, dir_path))
            return
        }
        err(_) {}
    }
    var d := fs.Dir.Open(io, dir_path) else { return }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        if !ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if HasPrefix(name, ".") {
            continue
        }
        sub := try JoinPath(a, dir_path, name)
        try CollectNegCases(a, io, sub, out)
    }
}

// RunNegativeTests discovers and runs all tests/neg/*/* cases.
RunNegativeTests(sys: &System, mk_exe: str, root: str): OutOfMemory!bool {
    neg_root := try JoinPath(sys.arena, root, "tests/neg")
    var cases := List[str].New(sys.arena)
    try CollectNegCases(sys.arena, sys.io, neg_root, mut cases)
    if cases.Len() == 0 {
        sys.PrintErr("[ci] negative compile tests: FAIL (no cases found under {p})\n", (p: neg_root)) else {}
        return false
    }
    sys.Print("[ci] negative compile tests ({n} cases) ... ", (n: cases.Len())) else {}
    var all_ok := true
    for cdir in cases.Items() {
        exp_path := try JoinPath(sys.arena, cdir, "expect.txt")
        exp_text := fs.ReadText(sys.arena, sys.io, exp_path) else {
            if all_ok {
                sys.Print("FAIL\n") else {}
            }
            all_ok = false
            sys.PrintErr("  [neg-test] {c}: cannot read expect.txt\n", (c: cdir)) else {}
            continue
        }
        argv := [mk_exe, "check", cdir]
        res := proc.Run(sys.arena, sys.io, argv[..], b"", 1_048_576) else {
            if all_ok {
                sys.Print("FAIL\n") else {}
            }
            all_ok = false
            sys.PrintErr("  [neg-test] {c}: failed to spawn mk check\n", (c: cdir)) else {}
            continue
        }
        out_s := str.From(res.stdout) else { "" }
        err_s := str.From(res.stderr) else { "" }
        combined := try sys.arena.Fmt("{o}\n{e}", (o: out_s, e: err_s))
        findings := try CheckNegResult(sys.arena, cdir, res.code, exp_text, combined)
        if findings.Len() > 0 {
            if all_ok {
                sys.Print("FAIL\n") else {}
            }
            all_ok = false
            PrintFindings(sys, findings.Items())
        }
    }
    if all_ok {
        sys.Print("OK\n") else {}
    }
    return all_ok
}

// ReadBinaryImports runs `llvm-objdump -p <bin>` and extracts its imported symbol names.
ReadBinaryImports(sys: &System, objdump: str, bin_path: str): OutOfMemory!?List[str] from sys.arena {
    argv := [objdump, "-p", bin_path]
    res := proc.Run(sys.arena, sys.io, argv[..], b"", 16_777_216) else {
        sys.PrintErr("  [shipping-imports] failed to run llvm-objdump on {p}\n", (p: bin_path)) else {}
        return none
    }
    if res.code != 0 {
        sys.PrintErr("  [shipping-imports] llvm-objdump exited {c} on {p}\n", (c: res.code, p: bin_path)) else {}
        return none
    }
    out_s := str.From(res.stdout) else {
        sys.PrintErr("  [shipping-imports] non-UTF8 llvm-objdump output for {p}\n", (p: bin_path)) else {}
        return none
    }
    imports := try ParseObjdumpImports(sys.arena, out_s)
    if imports.Len() == 0 {
        sys.PrintErr("  [shipping-imports] llvm-objdump -p parsed 0 imported symbols for {p}\n", (p: bin_path)) else {}
        return none
    }
    return some(imports)
}

// RunShellVersionCheck runs `octavian.exe --version` and verifies it prints MK_VERSION's commit and build id.
RunShellVersionCheck(sys: &System, root: str, oct_exe: str): OutOfMemory!bool {
    sys.Print("[ci] octavian --version matches MK_VERSION ... ") else {}
    pin_path := try JoinPath(sys.arena, root, "MK_VERSION")
    pin_text := fs.ReadText(sys.arena, sys.io, pin_path) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [version] cannot read {p}\n", (p: pin_path)) else {}
        return false
    }
    pin := ParseMkVersion(pin_text) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [version] malformed MK_VERSION\n") else {}
        return false
    }
    argv := [oct_exe, "--version"]
    res := proc.Run(sys.arena, sys.io, argv[..], b"", 16384) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [version] failed to run {p} --version\n", (p: oct_exe)) else {}
        return false
    }
    if res.code != 0 {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [version] octavian --version exited {c}\n", (c: res.code)) else {}
        return false
    }
    out_s := str.From(res.stdout) else { "" }
    if !ContainsSub(out_s, pin.commit) || !ContainsSub(out_s, pin.NativeBuild()) {
        sys.Print("FAIL\n") else {}
        sys.PrintErr(
            "  [version] octavian --version output '{o}' missing commit {c} or build {b}\n",
            (o: TrimAll(out_s), c: pin.commit, b: pin.NativeBuild()),
        ) else {}
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// CheckVt3ConfigExit checks one shell invocation's exit code against VT3's expectation (0 accepted, 2 rejected).
CheckVt3ConfigExit(a: &Arena, bin_label: str, flag: str, expect_code: int, got_code: int): OutOfMemory!?CiFinding from a {
    if got_code == expect_code {
        return none
    }
    return some(CiFinding(
        check: "VT3",
        detail: try a.Fmt("{b} {f}: expected exit {w}, got {g}", (b: bin_label, f: flag, w: expect_code, g: got_code)),
    ))
}

// RunShellVt3Check verifies VT3 configuration table acceptance and usage-error rejection on shipping octavian.exe
// and checked octavian_check.exe, including `lockdown`, `flags-on`, and `--proposals`.
RunShellVt3Check(sys: &System, oct_exe: str, chk_exe: str, scratch: str): OutOfMemory!bool {
    sys.Print("[ci] VT3 shell configuration table (incl. lockdown, flags-on, --proposals) ... ") else {}
    probe := try JoinPath(sys.arena, scratch, "vt3_probe.js")
    fs.WriteAll(
        sys.io,
        probe,
        b"function add(a, b) { return a + b; }\nvar s = 0;\nfor (var i = 0; i < 200; i++) s = add(s, i);\nif (s !== 19900) throw new Error('vt3');\n",
    ) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT3] cannot write probe script {p}\n", (p: probe)) else {}
        return false
    }
    var findings := List[CiFinding].New(sys.arena)
    ship_cases := [
        (flag: "--lockdown", want: 0),
        (flag: "--config=lockdown", want: 0),
        (flag: "--config=flags-on", want: 0),
        (flag: "--proposals=ShadowRealm", want: 0),
        (flag: "--proposals=ShadowRealm,decorators", want: 0),
        (flag: "--proposals=no-such-feature", want: 2),
        (flag: "--proposals=", want: 2),
        (flag: "--config=ray", want: 0),
        (flag: "--config=default", want: 0),
        (flag: "--config=ray-fallback", want: 2),
        (flag: "--config=vt3-unknown-config", want: 2),
    ]
    for c in ship_cases {
        argv := [oct_exe, c.flag, probe]
        res := proc.Run(sys.arena, sys.io, argv[..], b"", 65536) else {
            try AddCiFinding(sys.arena, mut findings, "VT3", try sys.arena.Fmt("failed to run {p} {f}", (p: oct_exe, f: c.flag)))
            continue
        }
        if f := try CheckVt3ConfigExit(sys.arena, "octavian.exe", c.flag, c.want, res.code) {
            try findings.Push(f)
        }
    }
    chk_cases := [
        (flag: "--lockdown", want: 0),
        (flag: "--config=lockdown", want: 0),
        (flag: "--config=flags-on", want: 0),
        (flag: "--proposals=ShadowRealm", want: 0),
        (flag: "--proposals=no-such-feature", want: 2),
        (flag: "--config=ray", want: 0),
        (flag: "--config=ray-fallback", want: 0),
        (flag: "--config=vt3-unknown-config", want: 2),
    ]
    for c in chk_cases {
        argv := [chk_exe, c.flag, probe]
        res := proc.Run(sys.arena, sys.io, argv[..], b"", 65536) else {
            try AddCiFinding(sys.arena, mut findings, "VT3", try sys.arena.Fmt("failed to run {p} {f}", (p: chk_exe, f: c.flag)))
            continue
        }
        if f := try CheckVt3ConfigExit(sys.arena, "octavian_check.exe", c.flag, c.want, res.code) {
            try findings.Push(f)
        }
    }
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunBinarySentinelCheck enforces VT2: coarse-check sentinel absent from shipping octavian.exe
// and present in checking bins octavian_check.exe and octavian_fuzz.exe.
RunBinarySentinelCheck(sys: &System, dev_dir: str, rel_oct_dir: str, chk_oct_dir: str): OutOfMemory!bool {
    sys.Print("[ci] VT2 binary sentinel check (octavian absent, octavian_check/octavian_fuzz present) ... ") else {}
    sentinel := "OCT_CHECKING_COARSE_SENTINEL_A05"
    oct_dev := fs.ReadBytes(sys.arena, sys.io, try JoinPath(sys.arena, dev_dir, "octavian.exe")) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT2] cannot read dev octavian.exe\n") else {}
        return false
    }
    oct_rel := fs.ReadBytes(sys.arena, sys.io, try JoinPath(sys.arena, rel_oct_dir, "octavian.exe")) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT2] cannot read release octavian.exe\n") else {}
        return false
    }
    chk_bin := fs.ReadBytes(sys.arena, sys.io, try JoinPath(sys.arena, chk_oct_dir, "octavian_check.exe")) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT2] cannot read checked octavian_check.exe\n") else {}
        return false
    }
    fuzz_bin := fs.ReadBytes(sys.arena, sys.io, try JoinPath(sys.arena, chk_oct_dir, "octavian_fuzz.exe")) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT2] cannot read checked octavian_fuzz.exe\n") else {}
        return false
    }

    var all_findings := List[CiFinding].New(sys.arena)
    f1 := try CheckBinarySentinel(sys.arena, "octavian.exe (dev)", oct_dev, sentinel, false)
    f2 := try CheckBinarySentinel(sys.arena, "octavian.exe (release)", oct_rel, sentinel, false)
    f3 := try CheckBinarySentinel(sys.arena, "octavian_check.exe (checked)", chk_bin, sentinel, true)
    f4 := try CheckBinarySentinel(sys.arena, "octavian_fuzz.exe (checked)", fuzz_bin, sentinel, true)
    for f in f1.Items() {
        try all_findings.Push(f)
    }
    for f in f2.Items() {
        try all_findings.Push(f)
    }
    for f in f3.Items() {
        try all_findings.Push(f)
    }
    for f in f4.Items() {
        try all_findings.Push(f)
    }
    if all_findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, all_findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunShippingImportCheck builds baseline console exe + shared dll at this pin and checks
// dev and release octavian.exe + octavianjs.dll against 's tests-only import list.
RunShippingImportCheck(
    sys: &System,
    mk_exe: str,
    scratch: str,
    dev_dir: str,
    rel_oct_dir: str,
    rel_capi_dir: str,
): OutOfMemory!bool {
    sys.Print("[ci] shipping binary import check (dev + release octavian.exe & octavianjs.dll) ... ") else {}
    objdump_opt := try ResolveLlvmObjdump(sys)
    objdump := objdump_opt else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [shipping-imports] llvm-objdump not found (set MK_LLVM or PATH)\n") else {}
        return false
    }

    // Create baseline console exe package and baseline shared dll package at this pin.
    base_exe_pkg := try JoinPath(sys.arena, scratch, "base_exe_pkg")
    base_exe_src := try JoinPath(sys.arena, base_exe_pkg, "src")
    base_dll_pkg := try JoinPath(sys.arena, scratch, "base_dll_pkg")
    base_dll_src := try JoinPath(sys.arena, base_dll_pkg, "src")
    base_dev_out := try JoinPath(sys.arena, scratch, "base_dev_out")
    base_rel_out := try JoinPath(sys.arena, scratch, "base_rel_out")

    fs.MakeDirAll(sys.io, base_exe_src) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.MakeDirAll(sys.io, base_dll_src) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.MakeDirAll(sys.io, base_dev_out) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.MakeDirAll(sys.io, base_rel_out) else {
        sys.Print("FAIL\n") else {}
        return false
    }

    exe_pkg_mk := "const Package = pkg.Package(\n    name: \"oct_ci_base_exe\",\n    bins: [pkg.Bin(name: \"base_exe\", root: \"src\", subsystem: \"console\")],\n    mk: \"0.6\",\n)\n"
    exe_main_mk := "Noop() {}\nexport Main(sys: &System) {\n    _ = sys.args.Len()\n    scope s := sys.io.Scope() {\n        s.go Noop()\n    }\n}\n"
    dll_pkg_mk := "const Package = pkg.Package(\n    name: \"oct_ci_base_dll\",\n    bins: [pkg.Bin(name: \"base_dll\", root: \"src\", kind: \"dynamic\")],\n    unsafe_modules: [\"src\"],\n    mk: \"0.6\",\n)\n"
    dll_main_mk := "export extern BaseAbi(): i32 {\n    return 1\n}\n"

    fs.WriteAll(sys.io, try JoinPath(sys.arena, base_exe_pkg, "pkg.mk"), exe_pkg_mk.AsBytes()) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.WriteAll(sys.io, try JoinPath(sys.arena, base_exe_src, "main.mk"), exe_main_mk.AsBytes()) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.WriteAll(sys.io, try JoinPath(sys.arena, base_dll_pkg, "pkg.mk"), dll_pkg_mk.AsBytes()) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    fs.WriteAll(sys.io, try JoinPath(sys.arena, base_dll_src, "lib.mk"), dll_main_mk.AsBytes()) else {
        sys.Print("FAIL\n") else {}
        return false
    }

    // Build baseline exe & dll in both dev and release using isolated output directories.
    b1 := [mk_exe, "build", base_exe_pkg]
    b2 := [mk_exe, "build", "--release", base_exe_pkg]
    b3 := [mk_exe, "build", base_dll_pkg]
    b4 := [mk_exe, "build", "--release", base_dll_pkg]
    if !(try RunQuietInDir(sys, base_dev_out, b1[..])) { return false }
    if !(try RunQuietInDir(sys, base_rel_out, b2[..])) { return false }
    if !(try RunQuietInDir(sys, base_dev_out, b3[..])) { return false }
    if !(try RunQuietInDir(sys, base_rel_out, b4[..])) { return false }

    base_exe_dev_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, base_dev_out, "base_exe.exe"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    base_exe_rel_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, base_rel_out, "base_exe.exe"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    base_dll_dev_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, base_dev_out, "base_dll.dll"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    base_dll_rel_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, base_rel_out, "base_dll.dll"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }

    oct_dev_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, dev_dir, "octavian.exe"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    oct_rel_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, rel_oct_dir, "octavian.exe"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    dll_dev_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, dev_dir, "octavianjs.dll"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }
    dll_rel_imp := (try ReadBinaryImports(sys, objdump, try JoinPath(sys.arena, rel_capi_dir, "octavianjs.dll"))) else {
        sys.Print("FAIL\n") else {}
        return false
    }

    var all_findings := List[CiFinding].New(sys.arena)
    f1 := try CheckShippingImports(sys.arena, "octavian.exe (dev)", oct_dev_imp.Items(), base_exe_dev_imp.Items())
    f2 := try CheckShippingImports(sys.arena, "octavian.exe (release)", oct_rel_imp.Items(), base_exe_rel_imp.Items())
    f3 := try CheckShippingImports(sys.arena, "octavianjs.dll (dev)", dll_dev_imp.Items(), base_dll_dev_imp.Items())
    f4 := try CheckShippingImports(sys.arena, "octavianjs.dll (release)", dll_rel_imp.Items(), base_dll_rel_imp.Items())
    for f in f1.Items() {
        try all_findings.Push(f)
    }
    for f in f2.Items() {
        try all_findings.Push(f)
    }
    for f in f3.Items() {
        try all_findings.Push(f)
    }
    for f in f4.Items() {
        try all_findings.Push(f)
    }

    if all_findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, all_findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunGatesCheck reads tools/ci/gates.txt and verifies VT19 for current_milestone.
RunGatesCheck(sys: &System, root: str, milestone: str): OutOfMemory!bool {
    sys.Print("[ci] VT19 security gates ({m}) ... ", (m: milestone)) else {}
    gpath := try JoinPath(sys.arena, root, "tools/ci/gates.txt")
    gtext := fs.ReadText(sys.arena, sys.io, gpath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT19] cannot read {p}\n", (p: gpath)) else {}
        return false
    }
    findings := try CheckGatesTxt(sys.arena, gtext, milestone)
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}

// RunQuarantineCheck reads tests/quarantine.txt and tests/bugs.txt and verifies VT20.
RunQuarantineCheck(sys: &System, root: str, today_override: str): OutOfMemory!bool {
    sys.Print("[ci] VT20 quarantine check ... ") else {}
    today_opt := try ResolveTodayYmd(sys, today_override)
    today := today_opt else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT20] cannot determine today's YYYY-MM-DD date\n") else {}
        return false
    }
    qpath := try JoinPath(sys.arena, root, "tests/quarantine.txt")
    bpath := try JoinPath(sys.arena, root, "tests/bugs.txt")
    qtext := fs.ReadText(sys.arena, sys.io, qpath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT20] cannot read {p}\n", (p: qpath)) else {}
        return false
    }
    btext := fs.ReadText(sys.arena, sys.io, bpath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [VT20] cannot read {p}\n", (p: bpath)) else {}
        return false
    }
    findings := try CheckQuarantineTxt(sys.arena, qtext, btext, today)
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK (today={t})\n", (t: today)) else {}
    return true
}

// RunT0 executes the local pre-proposal T0 gate.
RunT0(sys: &System, opts: GateArgs): OutOfMemory!bool {
    mk_exe := (try ResolvePinnedMk(sys, opts.root)) else { return false }
    if !(try CheckWorkspaceVersion(sys, opts.root)) {
        return false
    }

    tmp_root := fs.TempDir(sys.arena, sys.io) else {
        sys.PrintErr("oct_ci: cannot resolve temp directory\n") else {}
        return false
    }
    scratch := try sys.arena.Fmt("{t}/oct_ci_t0", (t: tmp_root))
    fs.RemoveAll(sys.io, scratch) else {}
    dev_dir := try JoinPath(sys.arena, scratch, "dev")
    fs.MakeDirAll(sys.io, dev_dir) else {
        sys.PrintErr("oct_ci: cannot create scratch dir {d}\n", (d: dev_dir)) else {}
        return false
    }
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe) else {
        sys.PrintErr("oct_ci: cannot resolve absolute path for mk\n") else {}
        return false
    }
    abs_root := fs.Absolute(sys.arena, sys.io, opts.root) else {
        sys.PrintErr("oct_ci: cannot resolve absolute path for root\n") else {}
        return false
    }
    abs_all := try JoinPath(sys.arena, abs_root, "...")

    fmt_engine := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "engine")]
    fmt_cmd := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "cmd")]
    fmt_tools := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "tools")]
    if !(try RunStep(sys, "mk fmt --check engine", fmt_engine[..])) { return false }
    if !(try RunStep(sys, "mk fmt --check cmd", fmt_cmd[..])) { return false }
    if !(try RunStep(sys, "mk fmt --check tools", fmt_tools[..])) { return false }

    chk := [abs_mk, "check", "./..."]
    if !(try RunStepInRoot(sys, "mk check ./...", opts.root, abs_root, chk[..])) { return false }

    bld := [abs_mk, "build", abs_all]
    if !(try RunStepInDir(sys, "mk build ./... (dev)", dev_dir, bld[..])) { return false }

    tst := [abs_mk, "test", "./..."]
    if !(try RunStepInRoot(sys, "mk test ./...", opts.root, abs_root, tst[..])) { return false }

    // T0 judges oct_lint against the same carried baseline as T1.
    lint_cmd := try T1LintCmd(sys.arena, dev_dir)
    if !(try RunStepInRoot(sys, "oct_lint", opts.root, abs_root, lint_cmd[..])) { return false }

    perim_exe := try JoinPath(sys.arena, dev_dir, "oct_perimeter.exe")
    perim_cmd := [perim_exe]
    if !(try RunStepInRoot(sys, "oct_perimeter", opts.root, abs_root, perim_cmd[..])) { return false }

    sys.Print("oct_ci t0: ALL PASSED\n") else {}
    return true
}

// The carried oct_lint findings T1 accepts, per rule and file: any other finding,
// or one past its file's count, still fails the step. The L3 batches C9, C10 and C12 empty the file.
const CarriedLintBaseline: str = "tests/lint/carried-baseline.txt"

// T1LintCmd returns T1's oct_lint step: the dev build's oct_lint.exe in dev_dir against the carried baseline, run
// from the workspace root so the baseline's path resolves.
T1LintCmd(a: &Arena, dev_dir: str): OutOfMemory![3]str from a {
    return [try JoinPath(a, dev_dir, "oct_lint.exe"), "--baseline", CarriedLintBaseline]
}

// RunT1 executes the full one-command T1 gate for L0.
RunT1(sys: &System, opts: GateArgs): OutOfMemory!bool {
    // 1. MK_VERSION check & oct_shell.version agreement.
    mk_exe := (try ResolvePinnedMk(sys, opts.root)) else { return false }
    if !(try CheckWorkspaceVersion(sys, opts.root)) {
        return false
    }

    abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe) else {
        sys.PrintErr("oct_ci: cannot resolve absolute path for mk\n") else {}
        return false
    }
    abs_root := fs.Absolute(sys.arena, sys.io, opts.root) else {
        sys.PrintErr("oct_ci: cannot resolve absolute path for root\n") else {}
        return false
    }
    abs_all := try JoinPath(sys.arena, abs_root, "...")
    abs_cmd_oct := try JoinPath(sys.arena, abs_root, "cmd/octavian")
    abs_capi := try JoinPath(sys.arena, abs_root, "engine/capi")
    abs_abitest := try JoinPath(sys.arena, abs_root, "tools/abitest")

    tmp_root := fs.TempDir(sys.arena, sys.io) else {
        sys.PrintErr("oct_ci: cannot resolve temp directory\n") else {}
        return false
    }
    scratch := try sys.arena.Fmt("{t}/oct_ci_t1", (t: tmp_root))
    fs.RemoveAll(sys.io, scratch) else {}
    dev_dir := try JoinPath(sys.arena, scratch, "dev")
    rel_oct_dir := try JoinPath(sys.arena, scratch, "rel_oct")
    rel_capi_dir := try JoinPath(sys.arena, scratch, "rel_capi")
    chk_oct_dir := try JoinPath(sys.arena, scratch, "chk_oct")
    chk_abi_dir := try JoinPath(sys.arena, scratch, "chk_abi")
    linux_dev_dir := try JoinPath(sys.arena, scratch, "linux_dev")
    linux_rel_dir := try JoinPath(sys.arena, scratch, "linux_rel")

    dirs := [dev_dir, rel_oct_dir, rel_capi_dir, chk_oct_dir, chk_abi_dir, linux_dev_dir, linux_rel_dir]
    for d in dirs {
        fs.MakeDirAll(sys.io, d) else {
            sys.PrintErr("oct_ci: cannot create scratch dir {d}\n", (d: d)) else {}
            return false
        }
    }
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    // 2. mk fmt --check on engine, cmd, tools.
    fmt_engine := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "engine")]
    fmt_cmd := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "cmd")]
    fmt_tools := [abs_mk, "fmt", "--check", try JoinPath(sys.arena, abs_root, "tools")]
    if !(try RunStep(sys, "mk fmt --check engine", fmt_engine[..])) { return false }
    if !(try RunStep(sys, "mk fmt --check cmd", fmt_cmd[..])) { return false }
    if !(try RunStep(sys, "mk fmt --check tools", fmt_tools[..])) { return false }

    // 3. mk check ./... and mk check --all-targets ./...
    chk := [abs_mk, "check", "./..."]
    chk_all := [abs_mk, "check", "--all-targets", "./..."]
    if !(try RunStepInRoot(sys, "mk check ./...", opts.root, abs_root, chk[..])) { return false }
    if !(try RunStepInRoot(sys, "mk check --all-targets ./...", opts.root, abs_root, chk_all[..])) { return false }

    // 4. Required repository documentation, Test262 scope, & UCD table reproducibility checks.
    if !(try CheckRequiredDocs(sys, abs_root)) { return false }
    if !(try RunUcdCheck(sys, abs_root)) { return false }

    // 5. Dev, release, and checked-profile builds into isolated scratch directories (VT1).
    bld_dev := [abs_mk, "build", abs_all]
    bld_rel_oct := [abs_mk, "build", "--release", abs_cmd_oct]
    bld_rel_capi := [abs_mk, "build", "--release", abs_capi]
    bld_chk_oct := [abs_mk, "build", "--profile", "checked", abs_cmd_oct]
    bld_chk_abi := [abs_mk, "build", "--profile", "checked", abs_abitest]
    if !(try RunStepInDir(sys, "mk build ./... (dev)", dev_dir, bld_dev[..])) { return false }
    if !(try RunHeliosRulesCheck(sys, dev_dir, abs_root)) { return false }
    if !(try RunStepInDir(sys, "mk build --release ./cmd/octavian", rel_oct_dir, bld_rel_oct[..])) { return false }
    if !(try RunStepInDir(sys, "mk build --release ./engine/capi", rel_capi_dir, bld_rel_capi[..])) { return false }
    if !(try RunStepInDir(sys, "mk build --profile checked ./cmd/octavian", chk_oct_dir, bld_chk_oct[..])) { return false }
    if !(try RunStepInDir(sys, "mk build --profile checked ./tools/abitest", chk_abi_dir, bld_chk_abi[..])) { return false }

    // 5b. Runtime octavian --version verification, VT2 binary sentinel check, and VT3 configuration check.
    rel_oct_exe := try JoinPath(sys.arena, rel_oct_dir, "octavian.exe")
    chk_oct_exe := try JoinPath(sys.arena, chk_oct_dir, "octavian_check.exe")
    if !(try RunShellVersionCheck(sys, opts.root, rel_oct_exe)) {
        return false
    }
    if !(try RunBinarySentinelCheck(sys, dev_dir, rel_oct_dir, chk_oct_dir)) {
        return false
    }
    if !(try RunShellVt3Check(sys, rel_oct_exe, chk_oct_exe, scratch)) {
        return false
    }

    // 6. mk test ./...
    tst := [abs_mk, "test", "./..."]
    if !(try RunStepInRoot(sys, "mk test ./...", opts.root, abs_root, tst[..])) { return false }

    // 7. Negative compile test runner.
    if !(try RunNegativeTests(sys, abs_mk, opts.root)) { return false }

    // 8. oct_lint, oct_perimeter, oct_header check (dev + release headers).
    lint_cmd := try T1LintCmd(sys.arena, dev_dir)
    perim_cmd := [try JoinPath(sys.arena, dev_dir, "oct_perimeter.exe")]
    hdr_exe := try JoinPath(sys.arena, dev_dir, "oct_header.exe")
    hdr_dev := [hdr_exe, "check", "--mk-header", try JoinPath(sys.arena, dev_dir, "octavianjs.h")]
    hdr_rel := [hdr_exe, "check", "--mk-header", try JoinPath(sys.arena, rel_capi_dir, "octavianjs.h")]
    if !(try RunStepInRoot(sys, "oct_lint", opts.root, abs_root, lint_cmd[..])) { return false }
    if !(try RunStepInRoot(sys, "oct_perimeter", opts.root, abs_root, perim_cmd[..])) { return false }
    if !(try RunStepInRoot(sys, "oct_header check (dev)", opts.root, abs_root, hdr_dev[..])) { return false }
    if !(try RunStepInRoot(sys, "oct_header check (release)", opts.root, abs_root, hdr_rel[..])) { return false }

    // 9. Linux cross builds (dev + release).
    lx_dev := [abs_mk, "build", "--target", "x86_64-linux", abs_all]
    lx_rel := [abs_mk, "build", "--release", "--target", "x86_64-linux", abs_all]
    if !(try RunStepInDir(sys, "mk build --target x86_64-linux ./... (dev)", linux_dev_dir, lx_dev[..])) { return false }
    if !(try RunStepInDir(sys, "mk build --release --target x86_64-linux ./...", linux_rel_dir, lx_rel[..])) { return false }

    // 10. Shipping binary import check.
    if !(try RunShippingImportCheck(sys, abs_mk, scratch, dev_dir, rel_oct_dir, rel_capi_dir)) {
        return false
    }

    // 11. VT19 security gates check (tools/ci/gates.txt).
    if !(try RunGatesCheck(sys, opts.root, opts.milestone)) { return false }

    // 12. VT20 quarantine check (tests/quarantine.txt + tests/bugs.txt).
    if !(try RunQuarantineCheck(sys, opts.root, opts.today)) { return false }

    // 13. barrier LLVM IR elision & fast-path check (`mk build --release --emit-ll`).
    if !(try RunBarrierIrCheck(sys, abs_mk, abs_root)) { return false }

    // 14. G1 fuzz targets, testing.Fuzz conventions, corpora, & mk query stack audit.
    if !(try RunG1Check(sys, abs_mk, abs_root)) { return false }

    // 15. L1's jobs from L1: test262 in ray and ray-fallback, the differential, fuzz and counts jobs, and
    // the gate log's G2, G3 and G9.
    if (ParseMilestoneNum(opts.milestone) else { 0 }) >= 1 {
        today := (try ResolveTodayYmd(sys, opts.today)) else {
            sys.PrintErr("oct_ci t1: cannot determine today's date\n") else {}
            return false
        }
        // Its own scratch, outside T1's (removed on exit), so the gate log and snapshots outlive a failed run.
        l1_scratch := (try L1Scratch(sys, "oct_ci_t1_l1")) else { return false }
        var cov := List[str].New(sys.arena)
        r := L1Run(tier: "T1", milestone: opts.milestone, today: today, root: abs_root, bins: dev_dir, mk: abs_mk, scratch: l1_scratch, jobs: DefaultL1Jobs, suite: "")
        l1 := try RunL1Tier(sys, &r, mut cov)
        for j in l1.Items() {
            if !j.ok {
                return false
            }
        }
    }

    sys.Print("oct_ci t1: ALL PASSED\n") else {}
    return true
}
