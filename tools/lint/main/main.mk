// Why: CLI entry point and workspace rule runner for `oct_lint`.
// What: `MemberScan`, `LintOptions`, `LintRun`, `AuxTables`, `CollectMemberFiles`, `CheckMemberModules`, `LoadAuxTables`, `RunAllRules`, and `Main`.
// How: Walks workspace manifests and `.mk`/`.s`/data files, runs per-file and query-backed lint rules, and supports `--baseline`, `spec-names`, and `marks` subcommands.

import std.fs
import std.proc

// Accumulator for scanning a member directory's `.mk` and `.s` files, and its `data/` files for `data-pins`: their
// paths relative to `data/`, and the text of `data/VERSIONS.txt` when there is one.
struct MemberScan {
    sources: List[SourceFile]
    asm_globals: List[str]
    data_files: List[str]
    versions: ?str
}

// Recursively collects all `.mk` files under `sub_rel` belonging to member `m`, the `.globl` symbols of the `.s`
// files listed in `m.asm_sources`, and the other files under its `data/` with the text of `data/VERSIONS.txt`.
CollectMemberFiles(
    a: &Arena into scan,
    io: Io,
    root: str,
    m: &MemberSpec,
    sub_rel: str,
    scan: mut MemberScan,
): OutOfMemory!void {
    full_dir := if sub_rel.Len() == 0 {
        try JoinPath(a, root, m.dir)
    } else {
        m_sub := try JoinPath(a, m.dir, sub_rel)
        try JoinPath(a, root, m_sub)
    }
    var d := fs.Dir.Open(io, full_dir) else { return }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        // Skip generated views, testdata, and hidden directories (do not skip `data`, which is module `oct_heap.data`).
        if ent.is_dir {
            if name == "gen" || name == "testdata" || HasPrefix(name, ".") {
                continue
            }
            next_sub := if sub_rel.Len() == 0 { name } else { try JoinPath(a, sub_rel, name) }
            try CollectMemberFiles(a, io, root, m, next_sub, scan)
            continue
        }
        if name == "pkg.mk" {
            continue
        }
        rel_in_member := if sub_rel.Len() == 0 { name } else { try JoinPath(a, sub_rel, name) }
        rel_path := try JoinPath(a, m.dir, rel_in_member)
        full_path := try JoinPath(a, root, rel_path)
        if !HasSuffix(name, ".mk") && InDataDir(sub_rel) {
            if sub_rel == DataDirName && name == VersionsFileName {
                scan.versions = some(fs.ReadText(a, io, full_path) else { "" })
            } else {
                try scan.data_files.Push(rel_in_member[DataDirName.Len() + 1..rel_in_member.Len()])
            }
            continue
        }
        if HasSuffix(name, ".s") {
            if ListHas(m.asm_sources.Items(), rel_in_member) || ListHas(m.asm_sources.Items(), rel_path) {
                text := fs.ReadText(a, io, full_path) else { continue }
                try CollectAsmGlobals(a, text, mut scan.asm_globals)
            }
            continue
        }
        if !HasSuffix(name, ".mk") {
            continue
        }
        text := fs.ReadText(a, io, full_path) else { continue }
        mod_dir := if sub_rel.Len() == 0 { "." } else { try a.Fmt("{s}", (s: sub_rel)) }
        is_test := HasPrefix(name, "tests_")
        is_stub := HasPrefix(text, StubMarker)
        is_perim := ListHas(m.unsafe_modules.Items(), mod_dir)
        m_name := try a.Fmt("{s}", (s: m.name))
        m_dir := try a.Fmt("{s}", (s: m.dir))
        m_layer := try a.Fmt("{s}", (s: m.layer))
        try scan.sources.Push(SourceFile(
            member: m_name,
            member_dir: m_dir,
            layer: m_layer,
            mod_dir: mod_dir,
            rel_path: rel_path,
            file_name: name,
            is_test: is_test,
            is_stub: is_stub,
            is_perimeter: is_perim,
            text: text,
        ))
    }
}

// Per-module rules over member `m`'s files `sources`: missing-module check, gen-leaf, and module-tests.
CheckMemberModules(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    m: &MemberSpec,
    sources: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void *sources into a {
    for mod_spec in layout.modules.Items() {
        if mod_spec.member != m.name {
            continue
        }
        var mod_files := List[SourceFile].New(a)
        for sf in sources {
            norm := NormalizeModDir(m.name, sf.mod_dir)
            if norm == mod_spec.mod_dir {
                try mod_files.Push(sf)
            }
        }
        if mod_files.Items().Len() == 0 {
            msg := try a.Fmt("layout: module `{m}.{d}` listed in tools/workspace/layout.py has no `.mk` files on disk", (m: m.name, d: mod_spec.mod_dir))
            try AddFinding(a, findings, "layout", m.dir, 1, msg)
        } else {
            try CheckGenLeafModule(a, mod_files.Items(), findings)
            try CheckModuleTests(a, m.name, mod_spec.mod_dir, mod_files.Items(), findings)
        }
    }
}

// How oct_lint runs: the workspace root, whether to skip the `mk query` rules, `--spec`'s file and the
// OCT_ECMA262_DIR directory ("" when unset).
struct LintOptions {
    root: str
    skip_mk_query: bool
    spec_arg: str
    ecma262_dir: str
}

// One lint run's findings, and spec-header's table: its row count (none: the rule checks the headers' form only)
// and where the pinned text was looked for.
struct LintRun {
    findings: List[Finding]
    spec_rows: int
    spec_source: SpecSource
}

// The tables the per-file rules read, loaded once per run.
struct AuxTables {
    open_holes: List[str]
    bug_ids: List[str]
    io_allowed: List[str]
    timing_allowed: List[str]
    native_callers: List[str]
    shared_mem_allowed: List[str]
    lock_rows: List[str]
    spec: SpecTable
}

// ReadRootText returns the text of `rel` under `root`, or "" when it cannot be read.
ReadRootText(a: &Arena, io: Io, root: str, rel: str): OutOfMemory!str from a {
    path := try JoinPath(a, root, rel)
    return fs.ReadText(a, io, path) else { "" }
}

// LoadAuxTables loads the defect and bug IDs, caller allow-lists, lock table and spec-header's table.
LoadAuxTables(a: &Arena into findings, io: Io, opts: &LintOptions, findings: mut List[Finding]): OutOfMemory!AuxTables from a {
    root := opts.root
    return AuxTables(
        open_holes: try ParseOpenHoles(a, try ReadRootText(a, io, root, "tools/lint/defects.json")),
        bug_ids: try ParseBugIdsValidated(a, try ReadRootText(a, io, root, "tests/bugs.txt"), findings),
        io_allowed: try ParseIoAllowed(a, try ReadRootText(a, io, root, "tools/lint/io-allowed.txt")),
        timing_allowed: try ParseTimingAllowed(a, try ReadRootText(a, io, root, TimingAllowedPath), findings),
        native_callers: try ParseNativeCallers(a, try ReadRootText(a, io, root, NativeCallersPath), findings),
        shared_mem_allowed: try ParseSharedMemAllowed(a, try ReadRootText(a, io, root, SharedMemAllowedPath), findings),
        lock_rows: try ParseLockTable(a, try ReadRootText(a, io, root, "doc/concurrency.md")),
        spec: try LoadSpecTable(a, io, root, opts.spec_arg, opts.ecma262_dir, findings),
    )
}

// RunAllRules runs every lint rule over the workspace rooted at `opts.root`.
RunAllRules(a: &Arena, io: Io, opts: &LintOptions): OutOfMemory!LintRun from a {
    var findings := List[Finding].New(a)
    root := opts.root

    // 1. Load tools/workspace/layout.py.
    mw_path := try JoinPath(a, root, "tools/workspace/layout.py")
    mw_text := fs.ReadText(a, io, mw_path) else {
        try AddFinding(a, mut findings, "layout", "tools/workspace/layout.py", 1, "cannot read tools/workspace/layout.py")
        return LintRun(findings: findings, spec_rows: 0, spec_source: SpecSource(path: "", found: false))
    }
    layout := try ParseMakeWorkspace(a, mw_text)

    // 2. Load the auxiliary tables, and check the spec, test262 and tool pins (data-pins).
    aux := try LoadAuxTables(a, io, opts, mut findings)
    try CheckToolPins(a, io, root, mut findings)

    // 3. Layout manifests check.
    try CheckLayoutManifests(a, io, root, &layout, mut findings)

    // 4. Collect all member source files and asm globals, and run per-file & per-module rules.
    var all_files := List[SourceFile].New(a)
    var exp_acc := ExportsAcc(
        raw_perim_exports: List[RawPerimExport].New(a),
        query_items: List[ExportQueryItem].New(a),
        findings: findings,
    )

    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        m := &ms[mi]
        var m_scan := MemberScan(sources: List[SourceFile].New(a), asm_globals: List[str].New(a), data_files: List[str].New(a), versions: none)
        try CollectMemberFiles(a, io, root, m, "", mut m_scan)

        for sf in m_scan.sources.Items() {
            try all_files.Push(sf)
            try CheckLayoutSourceFile(a, &layout, &sf, m_scan.asm_globals.Items(), mut exp_acc.findings)
            try CheckDagFile(a, &layout, &sf, mut exp_acc.findings)
            try CheckUnsafeReasonFile(a, &sf, mut exp_acc.findings)
            try CheckGlobalsFile(a, &sf, mut exp_acc.findings)
            try CheckDefectIdsFile(a, &sf, aux.open_holes.Items(), mut exp_acc.findings)
            try CheckTodoFile(a, &sf, aux.bug_ids.Items(), mut exp_acc.findings)
            try CheckCageArithFile(a, &sf, mut exp_acc.findings)
            try CheckNoIoFile(a, &sf, aux.io_allowed.Items(), mut exp_acc.findings)
            try CheckExportsFile(a, &sf, mut exp_acc)
            try CheckLockTableFile(a, &sf, aux.lock_rows.Items(), mut exp_acc.findings)
            try CheckGenFuelFile(a, &sf, mut exp_acc.findings)
            try CheckOrderingCommentsFile(a, &sf, mut exp_acc.findings)
            try CheckSpecHeaderFile(a, &sf, &aux.spec, mut exp_acc.findings)
            try CheckCustomAllocFile(a, &sf, mut exp_acc.findings)
            try CheckNoTimingFile(a, &sf, aux.timing_allowed.Items(), mut exp_acc.findings)
            try CheckNativeCallersFile(a, &layout, &sf, aux.native_callers.Items(), mut exp_acc.findings)
            try CheckFrameFormsFile(a, &sf, mut exp_acc.findings)
            try CheckSharedMemFile(a, &sf, aux.shared_mem_allowed.Items(), mut exp_acc.findings)
            try CheckFnFromAddrFile(a, &sf, mut exp_acc.findings)
            try CheckFilterBudgetFile(a, &sf, mut exp_acc.findings)
            try CheckGlintEmittersFile(a, &sf, mut exp_acc.findings)
        }

        try CheckMemberModules(a, &layout, m, m_scan.sources.Items(), mut exp_acc.findings)
        try CheckDataPinsMember(a, m, m_scan.data_files.Items(), m_scan.versions, mut exp_acc.findings)
    }

    // Query-backed rules: `mk query sig` (exports SX4/CS40), `mk query panics --member`,
    // `mk query sig --member` (raw-across-collect CS38), and `mk query allocs/stack` (filter-budget CS46).
    if !opts.skip_mk_query {
        if mk_exe := try ReadPinnedMkPath(a, io, root) {
            // One `mk query sig --member` run per member, shared by the exports rule and raw-across-collect.
            queried := try QueriedExportMembers(a, exp_acc.query_items.Items())
            heap_members := try HeapMembers(a, &layout)
            var want := Set[str].New(a)
            for mi in 0..ms.Len() {
                name := ms[mi].name
                if queried.Has(&name) || heap_members.Has(&name) {
                    _ = try want.Add(name)
                }
            }
            listings := try FetchListings(a, io, mk_exe, root, &layout, &want)
            try CheckExportsQueryWorkspace(a, io, root, mk_exe, &layout, &listings, &queried, mut exp_acc)
            try CheckInvariantMarksWorkspace(a, io, root, mk_exe, &layout, mut exp_acc.findings)
            try CheckRawAcrossCollectShared(a, &layout, &heap_members, all_files.Items(), &listings, mut exp_acc.findings)
            try CheckFilterBudgetWorkspace(a, io, root, mk_exe, all_files.Items(), mut exp_acc.findings)
        } else {
            try AddFinding(a, mut exp_acc.findings, "invariant-marks", "MK_VERSION", 1, "cannot locate pinned mk binary from MK_VERSION")
        }
    }

    // Cross-module SX4 check: raw-signature perimeter exports referenced only by perimeter modules.
    try CheckRawPerimeterImports(a, &layout, all_files.Items(), exp_acc.raw_perim_exports.Items(), mut exp_acc.findings)

    // Workspace rules that read every file's declarations before checking any file: SX8, jit-disp (J4), and fuzz-surfaces (CS50).
    try CheckTrustedGetWorkspace(a, all_files.Items(), mut exp_acc.findings)
    try CheckJitDispWorkspace(a, all_files.Items(), mut exp_acc.findings)
    try CheckFuzzSurfacesWorkspace(a, io, root, all_files.Items(), mut exp_acc.findings)

    ExportsAcc(raw_perim_exports: _, query_items: _, findings: out_findings) := exp_acc
    return LintRun(findings: out_findings, spec_rows: aux.spec.rows.Len(), spec_source: aux.spec.source)
}

const Usage: str = "usage: oct_lint [spec-names | marks] [--root <dir>] [--spec <spec.html>] [--no-query] [--baseline <file>]\n"

/// Main runs oct_lint over the Octavian workspace (default `.`, or `--root <dir>`); `oct_lint spec-names` writes
/// tools/lint/spec-names.txt from the pinned ECMA-262 text (`--spec <file>`, else `spec.html` in OCT_ECMA262_DIR,
/// else in tools/spec.version's `ecma262_checkout_default` from the root). `--no-query` skips the rules that run the
/// pinned mk: the exports' `mk query sig`, invariant-marks and raw-across-collect. `oct_lint marks` prints the
/// `// DEFECT` mark report (report_marks.mk), which never fails on what it counts. `--baseline <file>` (baseline.mk)
/// accepts the carried findings that file lists, per rule and file, and fails only on new ones.
export Main(sys: &System) {
    var root := "."
    var spec_arg := ""
    var skip_query := false
    var spec_names := false
    var marks := false
    var baseline := ""
    args := sys.args
    var i := 1
    for i < args.Len() {
        arg := args[i]
        if (arg == "--root" || arg == "--spec" || arg == "--baseline") && i + 1 >= args.Len() {
            sys.PrintErr("oct_lint: {arg} requires an argument\n", (arg: arg)) else {}
            proc.Exit(2)
        }
        if arg == "--root" {
            root = args[i + 1]
            i += 2
        } else if arg == "--spec" {
            spec_arg = args[i + 1]
            i += 2
        } else if arg == "--baseline" {
            baseline = args[i + 1]
            i += 2
        } else if arg == "--no-query" {
            skip_query = true
            i += 1
        } else if arg == "spec-names" && i == 1 {
            spec_names = true
            i += 1
        } else if arg == "marks" && i == 1 {
            marks = true
            i += 1
        } else if arg == "-h" || arg == "--help" {
            sys.Print(Usage) else {}
            return
        } else {
            sys.PrintErr("oct_lint: unknown argument `{arg}`\n", (arg: arg)) else {}
            proc.Exit(2)
        }
    }

    if marks {
        ok := RunMarkReport(sys, root) else {
            sys.PrintErr("oct_lint: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    ecma262_dir := sys.Env(Ecma262DirEnv) else { "" }
    if spec_names {
        ok := RunSpecNames(sys, root, spec_arg, ecma262_dir) else {
            sys.PrintErr("oct_lint: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    opts := LintOptions(root: root, skip_mk_query: skip_query, spec_arg: spec_arg, ecma262_dir: ecma262_dir)
    run := RunAllRules(sys.arena, sys.io, &opts) else {
        sys.PrintErr("oct_lint: out of memory\n") else {}
        proc.Exit(1)
    }
    if run.spec_rows == 0 {
        sys.Print("oct_lint: spec-header checks the headers' form only: tools/lint/spec-names.txt has no rows\n") else {}
    }
    if !run.spec_source.found && run.spec_source.path.Len() == 0 {
        sys.Print("oct_lint: spec-header's table is not checked against the pinned ECMA-262 text: no location is named (set --spec, {e} or tools/spec.version's ecma262_checkout_default)\n", (e: Ecma262DirEnv)) else {}
    } else if !run.spec_source.found {
        sys.Print("oct_lint: spec-header's table is not checked against the pinned ECMA-262 text: none at `{p}` (set --spec or {e})\n", (p: run.spec_source.path, e: Ecma262DirEnv)) else {}
    }
    fs_list := run.findings.Items()
    if baseline.Len() > 0 {
        ok := ReportAgainstBaseline(sys, fs_list, baseline) else {
            sys.PrintErr("oct_lint: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if fs_list.Len() == 0 {
        sys.Print("oct_lint: ok\n") else {}
        return
    }
    for f in fs_list {
        PrintFinding(sys, &f)
    }
    sys.PrintErr("oct_lint: {n} violation(s)\n", (n: fs_list.Len())) else {}
    proc.Exit(1)
}
