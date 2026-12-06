// Why: CLI entry point, suite discovery, and end-to-end execution/reporting coordinator for `oct_test262`.
// What: `CliOptions`, `SuiteRunReport`, `ParseCliOptions`, `DiscoverTestFiles`, `RunSuite`, and `Main`.
// How: Discovers `.js` files (skipping fixtures), evaluates scope/proposal/sample filters, dispatches active modes across the worker pool, checks expectations, and emits markdown status and snapshot diffs.

import std.fs
import std.proc

/// Parsed command-line options for `oct_test262`.
export struct CliOptions {
    /// Repository root directory used to default `scope.txt`, `expectations.txt`, `map.txt`, and the test262 status output directory.
    export root: str
    /// Path to test262 `test/` root directory.
    export suite: str
    /// Target milestone (`L1`..`L8`).
    export milestone: str
    /// Target configuration name (e.g. `ray`, `ray-fallback`, `glint-first`).
    export config: str
    /// Path to `tests/test262/scope.txt`.
    export scope_file: str
    /// Path to `tests/test262/expectations.txt`.
    export expectations_file: str
    /// Path to `tools/test262/map.txt`.
    export map_file: str
    /// Engine module filter names (`--module`, mapped via `map.txt`).
    export modules: []str
    /// Worker executable path (e.g. `octavian.exe`, `octavian_check.exe`).
    export worker_bin: str
    /// Worker CLI flags (defaults to `["--test262"]`).
    export worker_args: []str
    /// Output markdown status file path (defaults to `<root>/tests/test262` status directory for `<config>.md`).
    export status_out: str
    /// Optional per-run outcome snapshot output file path.
    export snapshot_out: str
    /// True if `--write-status` is enabled.
    export write_status: bool
    /// Percentage of tests to keep via deterministic path-hash sampling (`10` for `--sample`, `100` for full).
    export sample_percent: int
    /// Enable experimental proposal features (`flag` in `scope.txt`).
    export proposals: bool
    /// Optional explicit comma-separated `--proposals=<list>` subset; empty uses all `flag` features.
    export proposal_list: str
    /// Worker pool concurrency (`--jobs`).
    export jobs: int
    /// Synchronous run timeout in ms.
    export timeout_ms: int
    /// Async run timeout in ms.
    export async_timeout_ms: int
    /// Maximum runs per worker process before clean restart (`1000` default).
    export max_worker_tests: int
    /// Previous outcome snapshot path for `--diff-status`.
    export diff_prev: str
    /// Current outcome snapshot path for `--diff-status`.
    export diff_curr: str
    /// Parse/filter/validate only without executing worker processes.
    export dry_run: bool
    /// Show help text and exit 0.
    export show_help: bool
}

/// Complete report returned by `RunSuite`.
export struct SuiteRunReport {
    /// All per-test/per-run results (including skipped and runner-error records).
    export results: []JobResult
    /// Diagnostic messages for every CI failure (unexpected failures, unexpected passes, crashes, runner errors, expectation violations).
    export failures: []str
    /// Aggregated skip counts by reason.
    export skip_summary: []SkipBucket
    /// Generated status markdown text.
    export status_markdown: str
    /// Generated outcome snapshot text (`<path> | <mode> | <outcome>`).
    export outcome_snapshot: str
    /// True iff zero failures occurred.
    export ci_ok: bool
}

ParsePositiveInt(s: str): ?int {
    n := s.ParseInt() else { return none }
    if n <= 0 || n > 1_000_000_000 {
        return none
    }
    return some(int(n))
}

JoinSlashPath(a: &Arena, base: str, rel: str): OutOfMemory!str from a, base, rel {
    if base.Len() == 0 || base == "." {
        return rel
    }
    if base.EndsWith("/") || base.EndsWith("\\") {
        return try a.Fmt("{b}{r}", (b: base, r: rel))
    }
    return try a.Fmt("{b}/{r}", (b: base, r: rel))
}

NormalizeSlashes(a: &Arena, s: str): OutOfMemory!str from a, s {
    if !s.Has("\\") {
        return s
    }
    var buf := List[u8].New(a)
    bs := s.AsBytes()
    for i in 0..bs.Len() {
        b := bs[i]
        try buf.Push(if b == b'\\' { b'/' } else { b })
    }
    return str.From(buf.Done()[..]) else { s }
}

/// Parses `oct_test262` CLI flags into `CliOptions` (writing error details to `diag` on failure).
export ParseCliOptions(a: &Arena, args: []str, diag: mut Text): Test262Error!CliOptions from a, args {
    var root := "."
    var suite := ""
    var milestone := "L1"
    var config := "ray"
    var scope_file := ""
    var expectations_file := ""
    var map_file := ""
    var modules := List[str].New(a)
    var worker_bin := "octavian.exe"
    var worker_args := List[str].New(a)
    var status_out := ""
    var snapshot_out := ""
    var write_status := false
    var sample_percent := 100
    var proposals := false
    var proposal_list := ""
    var jobs := 1
    var timeout_ms := 10000
    var async_timeout_ms := 20000
    var max_worker_tests := 1000
    var diff_prev := ""
    var diff_curr := ""
    var dry_run := false
    var show_help := false

    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--help" || arg == "-h" {
            show_help = true
            i += 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() { SetDiag(diag, "--root requires a path")
                fail Test262Error }
            root = args[i + 1]
            i += 2
        } else if arg == "--suite" {
            if i + 1 >= args.Len() { SetDiag(diag, "--suite requires a path")
                fail Test262Error }
            suite = args[i + 1]
            i += 2
        } else if arg == "--milestone" {
            if i + 1 >= args.Len() { SetDiag(diag, "--milestone requires L1..L8")
                fail Test262Error }
            milestone = args[i + 1]
            if ParseMilestoneNum(milestone).IsNone() {
                SetDiag(diag, "invalid --milestone (expected L1..L8)")
                fail Test262Error
            }
            i += 2
        } else if arg == "--config" {
            if i + 1 >= args.Len() { SetDiag(diag, "--config requires a configuration name")
                fail Test262Error }
            config = args[i + 1]
            i += 2
        } else if arg.StartsWith("--config=") {
            val := arg[9..]
            if val.Len() == 0 { SetDiag(diag, "--config= requires a configuration name")
                fail Test262Error }
            config = val
            i += 1
        } else if arg == "--scope" {
            if i + 1 >= args.Len() { SetDiag(diag, "--scope requires a file path")
                fail Test262Error }
            scope_file = args[i + 1]
            i += 2
        } else if arg == "--expectations" {
            if i + 1 >= args.Len() { SetDiag(diag, "--expectations requires a file path")
                fail Test262Error }
            expectations_file = args[i + 1]
            i += 2
        } else if arg == "--map" {
            if i + 1 >= args.Len() { SetDiag(diag, "--map requires a file path")
                fail Test262Error }
            map_file = args[i + 1]
            i += 2
        } else if arg == "--module" {
            if i + 1 >= args.Len() { SetDiag(diag, "--module requires a module name")
                fail Test262Error }
            m_dup := a.Dup(args[i + 1]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            modules.Push(m_dup) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            i += 2
        } else if arg == "--worker" {
            if i + 1 >= args.Len() { SetDiag(diag, "--worker requires an executable path")
                fail Test262Error }
            worker_bin = args[i + 1]
            i += 2
        } else if arg == "--worker-arg" {
            if i + 1 >= args.Len() { SetDiag(diag, "--worker-arg requires an argument")
                fail Test262Error }
            wa_dup := a.Dup(args[i + 1]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            worker_args.Push(wa_dup) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            i += 2
        } else if arg == "--status-out" {
            if i + 1 >= args.Len() { SetDiag(diag, "--status-out requires a file path")
                fail Test262Error }
            status_out = args[i + 1]
            write_status = true
            i += 2
        } else if arg == "--snapshot-out" {
            if i + 1 >= args.Len() { SetDiag(diag, "--snapshot-out requires a file path")
                fail Test262Error }
            snapshot_out = args[i + 1]
            i += 2
        } else if arg == "--write-status" {
            write_status = true
            i += 1
        } else if arg == "--sample" {
            sample_percent = 10
            i += 1
        } else if arg == "--sample-percent" {
            if i + 1 >= args.Len() { SetDiag(diag, "--sample-percent requires an integer 1..100")
                fail Test262Error }
            p := ParsePositiveInt(args[i + 1]) else { SetDiag(diag, "invalid --sample-percent")
                fail Test262Error }
            if p > 100 { SetDiag(diag, "--sample-percent must be 1..100")
                fail Test262Error }
            sample_percent = p
            i += 2
        } else if arg == "--proposals" {
            proposals = true
            i += 1
        } else if arg.StartsWith("--proposals=") {
            val := arg[12..]
            if val.Len() == 0 { SetDiag(diag, "--proposals= requires a non-empty comma list")
                fail Test262Error }
            proposals = true
            proposal_list = val
            i += 1
        } else if arg == "--jobs" {
            if i + 1 >= args.Len() { SetDiag(diag, "--jobs requires a positive integer")
                fail Test262Error }
            jobs = ParsePositiveInt(args[i + 1]) else { SetDiag(diag, "invalid --jobs")
                fail Test262Error }
            i += 2
        } else if arg == "--timeout-ms" {
            if i + 1 >= args.Len() { SetDiag(diag, "--timeout-ms requires a positive integer")
                fail Test262Error }
            timeout_ms = ParsePositiveInt(args[i + 1]) else { SetDiag(diag, "invalid --timeout-ms")
                fail Test262Error }
            i += 2
        } else if arg == "--async-timeout-ms" {
            if i + 1 >= args.Len() { SetDiag(diag, "--async-timeout-ms requires a positive integer")
                fail Test262Error }
            async_timeout_ms = ParsePositiveInt(args[i + 1]) else { SetDiag(diag, "invalid --async-timeout-ms")
                fail Test262Error }
            i += 2
        } else if arg == "--max-worker-tests" {
            if i + 1 >= args.Len() { SetDiag(diag, "--max-worker-tests requires a positive integer")
                fail Test262Error }
            max_worker_tests = ParsePositiveInt(args[i + 1]) else { SetDiag(diag, "invalid --max-worker-tests")
                fail Test262Error }
            i += 2
        } else if arg == "--diff-status" {
            if i + 2 >= args.Len() { SetDiag(diag, "--diff-status requires <prev_snapshot> <curr_snapshot>")
                fail Test262Error }
            diff_prev = args[i + 1]
            diff_curr = args[i + 2]
            i += 3
        } else if arg == "--dry-run" {
            dry_run = true
            i += 1
        } else {
            msg := a.Fmt("unknown argument `{arg}`", (arg: arg)) else { "unknown argument" }
            SetDiag(diag, msg)
            fail Test262Error
        }
    }

    if config == "flags-on" {
        proposals = true
    }
    if worker_args.Len() == 0 {
        worker_args.Push("--test262") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    if scope_file.Len() == 0 {
        scope_file = JoinSlashPath(a, root, "tests/test262/scope.txt") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    if expectations_file.Len() == 0 {
        expectations_file = JoinSlashPath(a, root, "tests/test262/expectations.txt") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    if map_file.Len() == 0 {
        map_file = JoinSlashPath(a, root, "tools/test262/map.txt") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    if status_out.Len() == 0 && write_status {
        rel := a.Fmt("tests/test262/status/{c}.md", (c: config)) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        status_out = JoinSlashPath(a, root, rel) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    if suite.Len() == 0 {
        suite = JoinSlashPath(a, root, "../LuxJs-ext/test262/test") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    return CliOptions(
        root: root,
        suite: suite,
        milestone: milestone,
        config: config,
        scope_file: scope_file,
        expectations_file: expectations_file,
        map_file: map_file,
        modules: modules.Done()[..],
        worker_bin: worker_bin,
        worker_args: worker_args.Done()[..],
        status_out: status_out,
        snapshot_out: snapshot_out,
        write_status: write_status,
        sample_percent: sample_percent,
        proposals: proposals,
        proposal_list: proposal_list,
        jobs: jobs,
        timeout_ms: timeout_ms,
        async_timeout_ms: async_timeout_ms,
        max_worker_tests: max_worker_tests,
        diff_prev: diff_prev,
        diff_curr: diff_curr,
        dry_run: dry_run,
        show_help: show_help,
    )
}

/// Discovers all sorted relative `.js` test paths under `suite_dir`, excluding `_FIXTURE` files.
export DiscoverTestFiles(a: &Arena, h: &Heap, io: Io, suite_dir: str, diag: mut Text): Test262Error![]str from a {
    suite_norm := NormalizeSlashes(a, suite_dir) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    var w := fs.Walk(h, io, suite_dir) else e {
        _ = e
        msg := a.Fmt("cannot walk test262 suite directory `{d}`", (d: suite_dir)) else { "cannot walk suite directory" }
        SetDiag(diag, msg)
        fail Test262Error
    }
    defer w.Close()

    var rels := List[str].New(a)
    for {
        opt := w.Next(a, io) else e {
            _ = e
            SetDiag(diag, "error walking test262 suite directory")
            fail Test262Error
        }
        entry := opt else { break }
        if entry.kind != fs.Kind.File {
            continue
        }
        raw_p := entry.path.Str() else { continue }
        full_norm := NormalizeSlashes(a, raw_p) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        var rel := full_norm
        if full_norm.StartsWith(suite_norm) {
            rel = full_norm[suite_norm.Len()..]
            if rel.StartsWith("/") {
                rel = rel[1..]
            }
        }
        if !rel.EndsWith(".js") {
            continue
        }
        if IsFixturePath(rel) {
            continue
        }
        rels.Push(rel) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    rels.SortStable(a.Alloc(), fn(x: &str, y: &str): bool {
        return *x < *y
    }) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    return rels.Done()[..]
}

ParentDirOf(path: str): str {
    var best := -1
    bs := path.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == b'/' || bs[i] == b'\\' {
            best = i
        }
    }
    if best <= 0 {
        return ""
    }
    return path[..best]
}

/// Runs the test262 suite according to `opts` and returns the structured `SuiteRunReport`.
export RunSuite(a: &Arena into a, h: &Heap, io: Io, opts: &CliOptions, diag: mut Text): Test262Error!SuiteRunReport from a {
    m_num := ParseMilestoneNum(opts.milestone) else { SetDiag(diag, "invalid --milestone")
        fail Test262Error }
    scope_text := fs.ReadText(a, io, opts.scope_file) else e {
        _ = e
        msg := a.Fmt("cannot read scope file `{f}`", (f: opts.scope_file)) else { "cannot read scope file" }
        SetDiag(diag, msg)
        fail Test262Error
    }
    scope_tbl := try ParseScopeFile(a, scope_text, diag)
    empty_str_list: [0]str = []
    var enabled_proposals: []str = empty_str_list[..]
    var proposals_csv := ""
    if opts.proposal_list.Len() > 0 {
        enabled_proposals = try ParseProposalCsv(a, &scope_tbl, opts.proposal_list, diag)
        proposals_csv = FormatProposalsCsv(a, enabled_proposals) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    } else if opts.proposals {
        flag_features := CollectFlagFeatures(a, &scope_tbl) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        proposals_csv = FormatProposalsCsv(a, flag_features) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    exp_text := fs.ReadText(a, io, opts.expectations_file) else e {
        _ = e
        msg := a.Fmt("cannot read expectations file `{f}`", (f: opts.expectations_file)) else { "cannot read expectations file" }
        SetDiag(diag, msg)
        fail Test262Error
    }
    exp_tbl := try ParseExpectations(a, exp_text, diag)

    var prefix_filter: []str = (&EmptyStrSlice)[..]
    if opts.modules.Len() > 0 {
        map_text := fs.ReadText(a, io, opts.map_file) else e {
            _ = e
            msg := a.Fmt("cannot read map file `{f}`", (f: opts.map_file)) else { "cannot read map file" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        entries := try ParseModuleMap(a, map_text, diag)
        prefix_filter = try ResolveModulePrefixes(a, entries, opts.modules, diag)
    }

    rels := try DiscoverTestFiles(a, h, io, opts.suite, diag)

    var all_results := List[JobResult].New(a)
    var jobs := List[TestJob].New(a)
    var next_id := 1
    var fm_diag := Text.New(a)

    for i in 0..rels.Len() {
        rel := rels[i]
        if !MatchesAnyPrefix(rel, prefix_filter) {
            continue
        }
        if !InDeterministicSample(rel, opts.sample_percent) {
            continue
        }
        full_path := JoinSlashPath(a, opts.suite, rel) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        full_path_dup := a.Dup(full_path) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        src := fs.ReadText(a, io, full_path_dup) else e {
            _ = e
            msg := a.Fmt("failed to read test file `{p}`", (p: full_path_dup)) else { "failed to read test file" }
            all_results.Push(JobResult(
                id: next_id,
                rel_path: rel,
                mode: RunMode.Sloppy,
                outcome: RunOutcome.RunnerError,
                message: msg,
                skip_reason: "",
                ms: 0,
                worker_gen: 0,
            )) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            next_id += 1
            continue
        }
        fm_diag.Clear()
        fm := ParseFrontmatter(a, src, mut fm_diag) else {
            emsg := a.Dup(fm_diag.Str()) else { "frontmatter parse error" }
            all_results.Push(JobResult(
                id: next_id,
                rel_path: rel,
                mode: RunMode.Sloppy,
                outcome: RunOutcome.RunnerError,
                message: emsg,
                skip_reason: "",
                ms: 0,
                worker_gen: 0,
            )) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            next_id += 1
            continue
        }

        if opts.config == "flags-on" && !HasFlagFeature(&scope_tbl, &fm) {
            continue
        }

        flt := EvaluateScopeWithProposals(a, &scope_tbl, m_num, opts.proposals, enabled_proposals, rel, &fm) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        match flt {
            .RunnerErr(msg) {
                all_results.Push(JobResult(
                    id: next_id,
                    rel_path: rel,
                    mode: RunMode.Sloppy,
                    outcome: RunOutcome.RunnerError,
                    message: msg,
                    skip_reason: "",
                    ms: 0,
                    worker_gen: 0,
                )) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                next_id += 1
            }
            .Skip(reason) {
                all_results.Push(JobResult(
                    id: next_id,
                    rel_path: rel,
                    mode: RunMode.Sloppy,
                    outcome: RunOutcome.Skip,
                    message: "",
                    skip_reason: reason,
                    ms: 0,
                    worker_gen: 0,
                )) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                next_id += 1
            }
            .Run {
                modes := ExpandRunModes(a, &fm) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                incs := EffectiveIncludes(a, &fm) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                can_block := !fm.has_can_block_false
                if opts.dry_run {
                    for mi in 0..modes.Len() {
                        all_results.Push(JobResult(
                            id: next_id,
                            rel_path: rel,
                            mode: modes[mi],
                            outcome: RunOutcome.Pass,
                            message: "dry-run",
                            skip_reason: "",
                            ms: 0,
                            worker_gen: 0,
                        )) else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                        next_id += 1
                    }
                } else {
                    job_proposals := if opts.proposals { proposals_csv } else { "" }
                    for mi in 0..modes.Len() {
                        jobs.Push(TestJob(
                            id: next_id,
                            rel_path: rel,
                            full_path: full_path_dup,
                            mode: modes[mi],
                            includes: incs,
                            is_async: fm.has_async,
                            can_block: can_block,
                            negative: fm.negative,
                            proposals: job_proposals,
                        )) else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                        next_id += 1
                    }
                }
            }
        }
    }

    if !opts.dry_run && jobs.Len() > 0 {
        var eff_worker_args := List[str].New(a)
        var has_proposals_arg := false
        var has_config_arg := false
        for wi in 0..opts.worker_args.Len() {
            wa := a.Dup(opts.worker_args[wi]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            eff_worker_args.Push(wa) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            if wa.StartsWith("--proposals=") || wa == "--proposals" {
                has_proposals_arg = true
            }
            if wa.StartsWith("--config=") || wa == "--config" {
                has_config_arg = true
            }
        }
        if !has_config_arg && opts.config.Len() > 0 {
            c_arg := a.Fmt("--config={c}", (c: opts.config)) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            eff_worker_args.Push(c_arg) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        }
        if opts.proposals && !has_proposals_arg && proposals_csv.Len() > 0 {
            p_arg := a.Fmt("--proposals={p}", (p: proposals_csv)) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            eff_worker_args.Push(p_arg) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        }
        wcfg := WorkerConfig(
            worker_bin: opts.worker_bin,
            worker_args: eff_worker_args.Done()[..],
            configuration: opts.config,
            timeout_ms: opts.timeout_ms,
            async_timeout_ms: opts.async_timeout_ms,
            max_worker_tests: opts.max_worker_tests,
            jobs: opts.jobs,
        )
        ran := try RunWorkerPool(a, h, io, &wcfg, jobs.Done()[..], diag)
        for i in 0..ran.Len() {
            all_results.Push(ran[i]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        }
    }

    final_res := all_results.Done()[..]
    var failures := List[str].New(a)
    for i in 0..final_res.Len() {
        r := final_res[i]
        v := EvaluateExpectation(a, &exp_tbl, r.rel_path, RunModeName(r.mode), opts.config, r.outcome, r.message) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        if !v.ci_ok {
            failures.Push(v.diagnostic) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        }
    }

    skips := try BuildSkipSummary(a, final_res, diag)
    md := try FormatStatusMarkdown(a, opts.config, opts.milestone, final_res, diag)
    snap := try FormatOutcomeSnapshot(a, final_res, diag)

    if opts.write_status && opts.status_out.Len() > 0 {
        pdir := ParentDirOf(opts.status_out)
        if pdir.Len() > 0 {
            fs.MakeDirAll(io, pdir) else e { _ = e }
        }
        fs.WriteAll(io, opts.status_out, md.AsBytes()) else e {
            _ = e
            msg := a.Fmt("failed to write status file `{p}`", (p: opts.status_out)) else { "failed to write status file" }
            SetDiag(diag, msg)
            fail Test262Error
        }
    }
    if opts.snapshot_out.Len() > 0 {
        pdir := ParentDirOf(opts.snapshot_out)
        if pdir.Len() > 0 {
            fs.MakeDirAll(io, pdir) else e { _ = e }
        }
        fs.WriteAll(io, opts.snapshot_out, snap.AsBytes()) else e {
            _ = e
            msg := a.Fmt("failed to write snapshot file `{p}`", (p: opts.snapshot_out)) else { "failed to write snapshot file" }
            SetDiag(diag, msg)
            fail Test262Error
        }
    }

    fails_slice := failures.Done()[..]
    return SuiteRunReport(
        results: final_res,
        failures: fails_slice,
        skip_summary: skips,
        status_markdown: md,
        outcome_snapshot: snap,
        ci_ok: fails_slice.Len() == 0,
    )
}

PrintText(w: mut Writer, s: str) {
    w.Str(s) else e { _ = e }
    w.Flush() else e { _ = e }
}

/// Entry point for the `oct_test262` runner.
export Main(sys: &System) {
    var out := sys.Stdout()
    var err_w := sys.Stderr()
    var diag := Text.New(sys.arena)
    opts := ParseCliOptions(sys.arena, sys.args[1..], mut diag) else {
        PrintText(mut err_w, "oct_test262: ")
        PrintText(mut err_w, diag.Str())
        PrintText(mut err_w, "\n")
        proc.Exit(2)
    }
    if opts.show_help {
        PrintText(mut out, "Usage: oct_test262 [--milestone L1] [--config ray|flags-on] [--proposals[=<list>]] [--suite <dir>] [--scope <file>] [--expectations <file>] [--worker <exe>] [--module <name>] [--sample] [--write-status] [--status-out <file>] [--diff-status <prev> <curr>] [--dry-run]\n")
        return
    }
    if opts.diff_prev.Len() > 0 {
        prev_s := fs.ReadText(sys.arena, sys.io, opts.diff_prev) else {
            PrintText(mut err_w, "oct_test262: failed to read previous snapshot\n")
            proc.Exit(2)
        }
        curr_s := fs.ReadText(sys.arena, sys.io, opts.diff_curr) else {
            PrintText(mut err_w, "oct_test262: failed to read current snapshot\n")
            proc.Exit(2)
        }
        d := DiffOutcomeSnapshots(sys.arena, prev_s, curr_s, mut diag) else {
            PrintText(mut err_w, diag.Str())
            PrintText(mut err_w, "\n")
            proc.Exit(2)
        }
        md := FormatStatusDiff(sys.arena, &d) else {
            proc.Exit(1)
        }
        PrintText(mut out, md)
        return
    }

    rep := RunSuite(sys.arena, sys.heap, sys.io, &opts, mut diag) else {
        PrintText(mut err_w, "oct_test262: ")
        PrintText(mut err_w, diag.Str())
        PrintText(mut err_w, "\n")
        proc.Exit(1)
    }

    PrintText(mut out, rep.status_markdown)
    if !rep.ci_ok {
        PrintText(mut err_w, "\nCI failures:\n")
        for i in 0..rep.failures.Len() {
            PrintText(mut err_w, "- ")
            PrintText(mut err_w, rep.failures[i])
            PrintText(mut err_w, "\n")
        }
        proc.Exit(1)
    }
}
