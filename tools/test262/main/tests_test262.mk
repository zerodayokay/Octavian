// Why: End-to-end and unit tests for `oct_test262` frontmatter parsing, scope/proposal filtering, expectations, worker pool, and status diffs.
// What: `IsFilterRun` and six `test` blocks covering all Test262 runner stages.
// How: Spawns mock shell worker scripts to test negative parse/runtime matching, async `$DONE`, worker crash restarts, timeouts, and `flags-on` runs.

import std.fs

IsFilterRun(r: FilterResult): bool {
    return match r {
        .Run { true }
        _ { false }
    }
}

test "frontmatter parses folded/literal/plain scalars, lists, negative, esid, locale, and rejects invalid metadata" (sys: &System) {
    a := sys.arena
    var diag := Text.New(a)

    src1 := "/*---\nesid: sec-array.prototype.push\ndescription: >\n  Multi-line folded\n  description line.\ninfo: |\n  Literal block\n  second line\nauthor: Multi line\n  plain scalar\nincludes:\n  - propertyHelper.js\n  - compareArray.js\nflags: [onlyStrict, async, CanBlockIsFalse]\nfeatures: [Symbol, Array.prototype.includes]\nlocale: [en-US, de-DE]\nnegative:\n  phase: parse\n  type: SyntaxError\n---*/\n"
    fm1 := ParseFrontmatter(a, src1, mut diag).Must()
    Assert(fm1.esid == "sec-array.prototype.push")
    Assert(fm1.description == "Multi-line folded description line.\n")
    Assert(fm1.includes.Len() == 2 && fm1.includes[0] == "propertyHelper.js" && fm1.includes[1] == "compareArray.js")
    Assert(fm1.has_only_strict && fm1.has_async && fm1.has_can_block_false)
    Assert(fm1.features.Len() == 2 && fm1.features[0] == "Symbol" && fm1.features[1] == "Array.prototype.includes")
    Assert(fm1.locales.Len() == 2 && fm1.locales[0] == "en-US" && fm1.locales[1] == "de-DE")
    if neg := fm1.negative {
        Assert(neg.phase == NegPhase.Parse)
        Assert(neg.err_type == "SyntaxError")
    } else {
        Assert(false)
    }

    // Includes on CR-only lines must reach the worker without changing source text.
    mixed := "/*---\resid: sec-test\rdescription: first\r\nincludes: [nativeFunctionMatcher.js]\rflags: [onlyStrict]\n---*/\r"
    cr := ParseFrontmatter(a, mixed, mut diag).Must()
    Assert(cr.has_only_strict && cr.includes.Len() == 1 && cr.includes[0] == "nativeFunctionMatcher.js")

    // Inline flow mapping negative + quotes escaping + empty includes.
    src2 := "/*---\ndescription: 'It''s quoted'\nnegative: { phase: runtime, type: \"RangeError\" }\nflags: [module]\nincludes: []\n---*/\nexport default 1;\n"
    fm2 := ParseFrontmatter(a, src2, mut diag).Must()
    Assert(fm2.description == "It's quoted")
    Assert(fm2.has_module)
    if neg2 := fm2.negative {
        Assert(neg2.phase == NegPhase.Runtime)
        Assert(neg2.err_type == "RangeError")
    } else {
        Assert(false)
    }

    // Mode expansion and effective includes.
    var none_fm := ParseFrontmatter(a, "/*---\ndescription: plain\n---*/\n", mut diag).Must()
    m_none := ExpandRunModes(a, &none_fm).Must()
    Assert(m_none.Len() == 2 && m_none[0] == RunMode.Sloppy && m_none[1] == RunMode.Strict)
    inc_none := EffectiveIncludes(a, &none_fm).Must()
    Assert(inc_none.Len() == 2 && inc_none[0] == "assert.js" && inc_none[1] == "sta.js")

    inc_async := EffectiveIncludes(a, &fm1).Must()
    Assert(inc_async.Len() == 5 && inc_async[4] == "doneprintHandle.js")

    raw_fm := ParseFrontmatter(a, "/*---\ndescription: raw\nflags: [raw]\n---*/\n", mut diag).Must()
    m_raw := ExpandRunModes(a, &raw_fm).Must()
    Assert(m_raw.Len() == 1 && m_raw[0] == RunMode.Raw)
    inc_raw := EffectiveIncludes(a, &raw_fm).Must()
    Assert(inc_raw.Len() == 0)

    // module + raw (real test262 combination) runs as Module without includes; top-level leading space also supported.
    mod_raw_fm := ParseFrontmatter(a, "/*---\n description: >\n   Leading space base indent\n flags: [module, raw]\n---*/\n", mut diag).Must()
    m_mod_raw := ExpandRunModes(a, &mod_raw_fm).Must()
    Assert(m_mod_raw.Len() == 1 && m_mod_raw[0] == RunMode.Module)
    Assert(EffectiveIncludes(a, &mod_raw_fm).Must().Len() == 0)
    Assert(mod_raw_fm.description == "Leading space base indent\n")

    // Fixtures detection.
    Assert(IsFixturePath("language/module-code/eval_FIXTURE.js"))
    Assert(!IsFixturePath("language/expressions/addition/basic.js"))

    // Malformed / conflicting metadata must return Test262Error.
    bad_cases := [
        "/*---\ndescription: unterminated\n",
        "/*---\ndescription: conflict\nflags: [onlyStrict, noStrict]\n---*/\n",
        "/*---\ndescription: raw+onlyStrict\nflags: [raw, onlyStrict]\n---*/\n",
        "/*---\ndescription: bad flag\nflags: [unknownFlag]\n---*/\n",
        "/*---\ndescription: bad neg\nnegative:\n  phase: bogus\n  type: SyntaxError\n---*/\n",
    ]
    for b in bad_cases {
        var failed := false
        _ = ParseFrontmatter(a, b, mut diag) else { failed = true }
        Assert(failed)
        Assert(diag.Len() > 0)
    }
}

test "scope filtering skips intl402 at L1, skips staging at every milestone, gates L3+ and locales, and flags unknown features" (sys: &System) {
    a := sys.arena
    var diag := Text.New(a)

    scope_src := "[paths]\npath | intl402/ | L8 | ECMA-402\npath | staging/ | - | staging area\npath | built-ins/RegExp/ | L3 | regex\npath | built-ins/ | L1 | core builtins\n\n[features]\nfeature | Symbol | L1 | 1.0 | core\nfeature | BigInt | L3 | 1.0 | m3\nfeature | regexp-v-flag | L3 | flag | stage3\nfeature | import-assertions | - | not 1.0 | dropped\n"
    sc := ParseScopeFile(a, scope_src, mut diag).Must()

    fm_plain := ParseFrontmatter(a, "/*---\ndescription: plain\n---*/\n", mut diag).Must()
    fm_sym := ParseFrontmatter(a, "/*---\ndescription: sym\nfeatures: [Symbol]\n---*/\n", mut diag).Must()
    fm_bigint := ParseFrontmatter(a, "/*---\ndescription: bi\nfeatures: [BigInt]\n---*/\n", mut diag).Must()
    fm_flag := ParseFrontmatter(a, "/*---\ndescription: flag\nfeatures: [regexp-v-flag]\n---*/\n", mut diag).Must()
    fm_not10 := ParseFrontmatter(a, "/*---\ndescription: dropped\nfeatures: [import-assertions]\n---*/\n", mut diag).Must()
    fm_unknown := ParseFrontmatter(a, "/*---\ndescription: unk\nfeatures: [never-seen-feature]\n---*/\n", mut diag).Must()
    fm_de := ParseFrontmatter(a, "/*---\ndescription: de\nlocale: [de-DE]\n---*/\n", mut diag).Must()
    fm_en := ParseFrontmatter(a, "/*---\ndescription: en\nlocale: [en-US]\n---*/\n", mut diag).Must()

    // Core path runs at L1.
    Assert(IsFilterRun(EvaluateScope(a, &sc, 1, false, "built-ins/Array/push.js", &fm_sym).Must()))

    // intl402 skipped at L1, runs at L8.
    r_intl_l1 := EvaluateScope(a, &sc, 1, false, "intl402/Collator/basic.js", &fm_plain).Must()
    match r_intl_l1 {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }
    Assert(IsFilterRun(EvaluateScope(a, &sc, 8, false, "intl402/Collator/basic.js", &fm_plain).Must()))

    // staging skipped at both L1 and L8.
    for ms in [1, 8] {
        r_stg := EvaluateScope(a, &sc, ms, false, "staging/sm/Array/test.js", &fm_plain).Must()
        match r_stg {
            .Skip(reason) { Assert(reason.Len() > 0) }
            _ { Assert(false) }
        }
    }

    // L3 path & L3 feature gated at L1, open at L3.
    match EvaluateScope(a, &sc, 1, false, "built-ins/RegExp/test.js", &fm_plain).Must() {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }
    match EvaluateScope(a, &sc, 1, false, "built-ins/Array/bi.js", &fm_bigint).Must() {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }
    Assert(IsFilterRun(EvaluateScope(a, &sc, 3, false, "built-ins/Array/bi.js", &fm_bigint).Must()))

    // Flag feature gated on --proposals.
    match EvaluateScope(a, &sc, 3, false, "built-ins/Array/v.js", &fm_flag).Must() {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }
    Assert(IsFilterRun(EvaluateScope(a, &sc, 3, true, "built-ins/Array/v.js", &fm_flag).Must()))

    // not 1.0 feature skipped at L8 too.
    match EvaluateScope(a, &sc, 8, true, "built-ins/Array/ia.js", &fm_not10).Must() {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }

    // Locale gating: en-US runs at L1, de-DE skipped at L1, runs at L8.
    Assert(IsFilterRun(EvaluateScope(a, &sc, 1, false, "built-ins/Date/en.js", &fm_en).Must()))
    match EvaluateScope(a, &sc, 1, false, "built-ins/Date/de.js", &fm_de).Must() {
        .Skip(reason) { Assert(reason.Len() > 0) }
        _ { Assert(false) }
    }
    Assert(IsFilterRun(EvaluateScope(a, &sc, 8, false, "built-ins/Date/de.js", &fm_de).Must()))

    // Unknown feature produces RunnerErr.
    match EvaluateScope(a, &sc, 1, false, "built-ins/Array/unk.js", &fm_unknown).Must() {
        .RunnerErr(msg) { Assert(msg.Len() > 0) }
        _ { Assert(false) }
    }
}

test "expectations enforce VT5 (no crash entries, no overlap, fail-listed crash fails CI, unexpected pass fails CI)" (sys: &System) {
    a := sys.arena
    var diag := Text.New(a)

    // Invalid expectations rejected.
    bad_exps := [
        "a/b.js | strict | * | crash | BUG-1\n",
        "a/b.js | strict | glint-first | fail | tier:L1 missing bug\n",
        "a/b.js | strict | * | fail | BUG-1\na/b.js | strict | ray | fail | BUG-2\n",
    ]
    for bx in bad_exps {
        var failed := false
        _ = ParseExpectations(a, bx, mut diag) else { failed = true }
        Assert(failed)
        Assert(diag.Len() > 0)
    }

    ok_exp := "a/expected_fail.js | strict | * | fail | BUG-42\na/expected_to.js | * | ray | timeout | BUG-43\n"
    tbl := ParseExpectations(a, ok_exp, mut diag).Must()

    // Expected fail passes CI; unexpected pass fails CI; crash on expected fail fails CI.
    v_exp_fail := EvaluateExpectation(a, &tbl, "a/expected_fail.js", "strict", "ray", RunOutcome.Fail, "err").Must()
    Assert(v_exp_fail.ci_ok && v_exp_fail.was_expected_fail)

    v_unexp_pass := EvaluateExpectation(a, &tbl, "a/expected_fail.js", "strict", "ray", RunOutcome.Pass, "").Must()
    Assert(!v_unexp_pass.ci_ok)

    v_crash := EvaluateExpectation(a, &tbl, "a/expected_fail.js", "strict", "ray", RunOutcome.Crash, "segfault").Must()
    Assert(!v_crash.ci_ok)

    v_rerr := EvaluateExpectation(a, &tbl, "a/other.js", "sloppy", "ray", RunOutcome.RunnerError, "bad yaml").Must()
    Assert(!v_rerr.ci_ok)

    v_to := EvaluateExpectation(a, &tbl, "a/expected_to.js", "sloppy", "ray", RunOutcome.Timeout, "hang").Must()
    Assert(v_to.ci_ok && v_to.was_expected_fail)
}

test "worker pool exercises VT4 negative checks, async $DONE, crashes + restarts, timeout kill, max_worker_tests, and parallel jobs" (sys: &System) {
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_t262_worker_test", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    worker_py := sys.arena.Fmt("{s}/mock_worker.py", (s: scratch)).Must()
    py_src := "import json, sys, time\nfor line in sys.stdin:\n    line = line.strip()\n    if not line:\n        continue\n    req = json.loads(line)\n    rid = req['id']\n    p = req['path']\n    if p == 'crash_70':\n        sys.exit(70)\n    if p == 'crash_eof':\n        sys.exit(0)\n    if p == 'hang':\n        time.sleep(1.5)\n        sys.exit(0)\n    if p == 'pass':\n        resp = {'id': rid, 'status': 'pass', 'async_done': False, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}\n    elif p == 'async_ok':\n        resp = {'id': rid, 'status': 'pass', 'async_done': True, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}\n    elif p == 'async_nodone':\n        resp = {'id': rid, 'status': 'pass', 'async_done': False, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}\n    elif p == 'neg_match':\n        resp = {'id': rid, 'status': 'fail', 'async_done': False, 'phase': 'parse', 'error_type': 'SyntaxError', 'message': 'bad syntax', 'ms': 1}\n    elif p == 'neg_phase_mismatch':\n        resp = {'id': rid, 'status': 'fail', 'async_done': False, 'phase': 'runtime', 'error_type': 'SyntaxError', 'message': 'late', 'ms': 1}\n    elif p == 'neg_type_mismatch':\n        resp = {'id': rid, 'status': 'fail', 'async_done': False, 'phase': 'runtime', 'error_type': 'ReferenceError', 'message': 'wrong', 'ms': 1}\n    elif p == 'neg_unexp_ok':\n        resp = {'id': rid, 'status': 'pass', 'async_done': False, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}\n    else:\n        resp = {'id': rid, 'status': 'fail', 'async_done': False, 'phase': 'runtime', 'error_type': 'Error', 'message': 'fail', 'ms': 1}\n    sys.stdout.write(json.dumps(resp) + '\\n')\n    sys.stdout.flush()\n"
    fs.WriteAll(sys.io, worker_py, py_src.AsBytes()).Must()

    var diag := Text.New(sys.arena)
    no_inc := List[str].New(sys.arena).Done()
    w_args := ["-I", "-u", worker_py]

    // 1. Sequential test with crashes, timeout, max_worker_tests = 2 restart, negative expectations, and async.
    neg_parse := NegativeSpec(phase: NegPhase.Parse, err_type: "SyntaxError")
    neg_rt_type := NegativeSpec(phase: NegPhase.Runtime, err_type: "TypeError")
    jobs := [
        TestJob(id: 0, rel_path: "pass", full_path: "pass", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
        TestJob(id: 1, rel_path: "async_ok", full_path: "async_ok", mode: RunMode.Strict, includes: no_inc[..], is_async: true, can_block: true, negative: none, proposals: ""),
        TestJob(id: 2, rel_path: "pass", full_path: "pass", mode: RunMode.Sloppy, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
        TestJob(id: 3, rel_path: "async_nodone", full_path: "async_nodone", mode: RunMode.Strict, includes: no_inc[..], is_async: true, can_block: true, negative: none, proposals: ""),
        TestJob(id: 4, rel_path: "neg_match", full_path: "neg_match", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: some(neg_parse), proposals: ""),
        TestJob(id: 5, rel_path: "neg_phase_mismatch", full_path: "neg_phase_mismatch", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: some(neg_parse), proposals: ""),
        TestJob(id: 6, rel_path: "neg_type_mismatch", full_path: "neg_type_mismatch", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: some(neg_rt_type), proposals: ""),
        TestJob(id: 7, rel_path: "neg_unexp_ok", full_path: "neg_unexp_ok", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: some(neg_parse), proposals: ""),
        TestJob(id: 8, rel_path: "crash_70", full_path: "crash_70", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
        TestJob(id: 9, rel_path: "crash_eof", full_path: "crash_eof", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
        TestJob(id: 10, rel_path: "hang", full_path: "hang", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
        TestJob(id: 11, rel_path: "pass", full_path: "pass", mode: RunMode.Strict, includes: no_inc[..], is_async: false, can_block: true, negative: none, proposals: ""),
    ]

    cfg1 := WorkerConfig(
        worker_bin: "python",
        worker_args: &w_args,
        configuration: "ray",
        timeout_ms: 150,
        async_timeout_ms: 150,
        max_worker_tests: 2,
        jobs: 1,
    )
    res1 := RunWorkerPool(sys.arena, sys.heap, sys.io, &cfg1, &jobs, mut diag).Must()
    Assert(res1.Len() == 12)
    Assert(res1[0].outcome == RunOutcome.Pass && res1[0].worker_gen == 1)
    Assert(res1[1].outcome == RunOutcome.Pass && res1[1].worker_gen == 1)
    // max_worker_tests=2 triggers restart on id=2 -> worker_gen == 2.
    Assert(res1[2].outcome == RunOutcome.Pass && res1[2].worker_gen == 2)
    Assert(res1[3].outcome == RunOutcome.Fail && res1[3].worker_gen == 2)
    Assert(res1[4].outcome == RunOutcome.Pass && res1[4].worker_gen == 3)
    Assert(res1[5].outcome == RunOutcome.Fail)
    Assert(res1[6].outcome == RunOutcome.Fail)
    Assert(res1[7].outcome == RunOutcome.Fail)
    Assert(res1[8].outcome == RunOutcome.Crash)
    Assert(res1[9].outcome == RunOutcome.Crash)
    Assert(res1[9].worker_gen > res1[8].worker_gen)
    Assert(res1[10].outcome == RunOutcome.Timeout)
    Assert(res1[10].worker_gen > res1[9].worker_gen)
    // Recovered cleanly after timeout kill.
    Assert(res1[11].outcome == RunOutcome.Pass)
    Assert(res1[11].worker_gen > res1[10].worker_gen)

    // 2. Concurrent pool (`jobs: 2`) returns sorted results for every job.
    cfg2 := WorkerConfig(
        worker_bin: "python",
        worker_args: &w_args,
        configuration: "ray",
        timeout_ms: 300,
        async_timeout_ms: 300,
        max_worker_tests: 1000,
        jobs: 2,
    )
    res2 := RunWorkerPool(sys.arena, sys.heap, sys.io, &cfg2, jobs[0..4], mut diag).Must()
    Assert(res2.Len() == 4)
    for i in 0..4 {
        Assert(res2[i].id == i)
    }
    Assert(res2[0].outcome == RunOutcome.Pass)
    Assert(res2[1].outcome == RunOutcome.Pass)
    Assert(res2[2].outcome == RunOutcome.Pass)
    Assert(res2[3].outcome == RunOutcome.Fail)
}

test "status summary, deterministic 10% sample, module map, snapshot diff, and RunSuite end-to-end" (sys: &System) {
    // 1. Sample bounds & stability.
    Assert(!InDeterministicSample("built-ins/Array/push.js", 0))
    Assert(InDeterministicSample("built-ins/Array/push.js", 100))
    var sample_hits := 0
    for i in 0..200 {
        p := sys.arena.Fmt("built-ins/Array/t_{n}.js", (n: i)).Must()
        s1 := InDeterministicSample(p, 10)
        s2 := InDeterministicSample(p, 10)
        Assert(s1 == s2)
        if s1 {
            sample_hits += 1
        }
    }
    Assert(sample_hits >= 5 && sample_hits <= 40)

    // 2. Real tools/test262/map.txt parses and resolves prefixes cleanly.
    var diag := Text.New(sys.arena)
    var root := ""
    var cur := "."
    for step in 0..8 {
        _ = step
        candidate := sys.arena.Fmt("{c}/tools/test262/map.txt", (c: cur)).Must()
        var ok := true
        _ = fs.ReadText(sys.arena, sys.io, candidate) else { ok = false }
        if ok {
            root = cur
            break
        }
        cur = sys.arena.Fmt("{c}/..", (c: cur)).Must()
    }
    Assert(root.Len() > 0)
    map_text := fs.ReadText(sys.arena, sys.io, sys.arena.Fmt("{r}/tools/test262/map.txt", (r: root)).Must()).Must()
    entries := ParseModuleMap(sys.arena, map_text, mut diag).Must()
    Assert(entries.Len() >= 27)
    mods := ["oct_exec.builtins/string"]
    prefixes := ResolveModulePrefixes(sys.arena, entries, &mods, mut diag).Must()
    Assert(prefixes.Len() >= 1 && prefixes[0] == "built-ins/String/")

    // 3. Rejects Skip without skip_reason, and DiffOutcomeSnapshots detects regressions and fixes.
    bad_skip := [JobResult(id: 0, rel_path: "a.js", mode: RunMode.Strict, outcome: RunOutcome.Skip, message: "", skip_reason: "", ms: 0, worker_gen: 0)]
    var vt6_failed := false
    _ = BuildSkipSummary(sys.arena, &bad_skip, mut diag) else { vt6_failed = true }
    Assert(vt6_failed)

    prev_snap := "a.js | strict | pass\nb.js | strict | fail\nc.js | sloppy | pass\n"
    curr_snap := "a.js | strict | runner-error\nb.js | strict | pass\nd.js | strict | pass\n"
    diff := DiffOutcomeSnapshots(sys.arena, prev_snap, curr_snap, mut diag).Must()
    Assert(diff.added.Len() == 1 && diff.added[0] == "d.js [strict]")
    Assert(diff.removed.Len() == 1 && diff.removed[0] == "c.js [sloppy]")
    Assert(diff.newly_failing.Len() == 1 && diff.newly_failing[0] == "a.js [strict]")
    Assert(diff.newly_passing.Len() == 1 && diff.newly_passing[0] == "b.js [strict]")

    // 4. End-to-end RunSuite over synthetic test262 tree.
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_t262_suite_test", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    suite_dir := sys.arena.Fmt("{s}/suite", (s: scratch)).Must()
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array", (d: suite_dir)).Must()).Must()
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/intl402/Collator", (d: suite_dir)).Must()).Must()
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/staging/sm", (d: suite_dir)).Must()).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/ok.js", (d: suite_dir)).Must(), "/*---\ndescription: ok\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/helper_FIXTURE.js", (d: suite_dir)).Must(), "// fixture".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/bad_yaml.js", (d: suite_dir)).Must(), "/*---\ndescription: unterminated\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/unk_feat.js", (d: suite_dir)).Must(), "/*---\ndescription: unk\nfeatures: [unknown-feature]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/crash_exp.js", (d: suite_dir)).Must(), "/*---\ndescription: crash\nflags: [onlyStrict]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/built-ins/Array/unexp_pass.js", (d: suite_dir)).Must(), "/*---\ndescription: pass\nflags: [onlyStrict]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/intl402/Collator/x.js", (d: suite_dir)).Must(), "/*---\ndescription: intl\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, sys.arena.Fmt("{d}/staging/sm/x.js", (d: suite_dir)).Must(), "/*---\ndescription: staging\n---*/\n".AsBytes()).Must()

    scope_path := sys.arena.Fmt("{s}/scope.txt", (s: scratch)).Must()
    exp_path := sys.arena.Fmt("{s}/expectations.txt", (s: scratch)).Must()
    status_path := sys.arena.Fmt("{s}/ray.md", (s: scratch)).Must()
    snap_path := sys.arena.Fmt("{s}/snap.txt", (s: scratch)).Must()
    worker_py := sys.arena.Fmt("{s}/suite_worker.py", (s: scratch)).Must()

    fs.WriteAll(sys.io, scope_path, "[paths]\npath | intl402/ | L8 | intl\npath | staging/ | - | staging\npath | built-ins/ | L1 | core\n[features]\n".AsBytes()).Must()
    fs.WriteAll(sys.io, exp_path, "built-ins/Array/crash_exp.js | strict | * | fail | BUG-9\nbuilt-ins/Array/unexp_pass.js | strict | * | fail | BUG-10\n".AsBytes()).Must()
    fs.WriteAll(sys.io, worker_py, "import json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    if req['path'] == 'built-ins/Array/crash_exp.js':\n        sys.exit(70)\n    sys.stdout.write(json.dumps({'id': req['id'], 'status': 'pass', 'async_done': False, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}) + '\\n')\n    sys.stdout.flush()\n".AsBytes()).Must()

    no_mods: [0]str = []
    w_args := ["-I", "-u", worker_py]
    opts := CliOptions(
        root: root,
        suite: suite_dir,
        milestone: "L1",
        config: "ray",
        scope_file: scope_path,
        expectations_file: exp_path,
        map_file: sys.arena.Fmt("{r}/tools/test262/map.txt", (r: root)).Must(),
        modules: &no_mods,
        worker_bin: "python",
        worker_args: &w_args,
        status_out: status_path,
        snapshot_out: snap_path,
        write_status: true,
        sample_percent: 100,
        proposals: false,
        proposal_list: "",
        jobs: 1,
        timeout_ms: 500,
        async_timeout_ms: 500,
        max_worker_tests: 1000,
        diff_prev: "",
        diff_curr: "",
        dry_run: false,
        show_help: false,
    )
    rep := RunSuite(sys.arena, sys.heap, sys.io, &opts, mut diag).Must()
    // 4 failure diagnostics expected: bad_yaml (runner-error), unk_feat (runner-error), crash_exp (crash), unexp_pass (unexpected pass).
    Assert(rep.failures.Len() == 4)
    Assert(rep.skip_summary.Len() == 2)
    status_md := fs.ReadText(sys.arena, sys.io, status_path).Must()
    Assert(status_md.Has("# test262 status: ray (L1)"))
    snap_txt := fs.ReadText(sys.arena, sys.io, snap_path).Must()
    Assert(snap_txt.Has("built-ins/Array/ok.js | sloppy | pass"))
}

test "L8-30 scope.txt flag features, --config=flags-on selection, worker --proposals launch, and flags-on status" (sys: &System) {
    a := sys.arena
    var diag := Text.New(a)

    // 1. Locate repo root and parse real tests/test262/scope.txt flag features.
    var root := ""
    var cur := "."
    for step in 0..8 {
        _ = step
        candidate := a.Fmt("{c}/tests/test262/scope.txt", (c: cur)).Must()
        var ok := true
        _ = fs.ReadText(a, sys.io, candidate) else { ok = false }
        if ok {
            root = cur
            break
        }
        cur = a.Fmt("{c}/..", (c: cur)).Must()
    }
    Assert(root.Len() > 0)
    real_scope_text := fs.ReadText(a, sys.io, a.Fmt("{r}/tests/test262/scope.txt", (r: root)).Must()).Must()
    real_sc := ParseScopeFile(a, real_scope_text, mut diag).Must()
    real_flags := CollectFlagFeatures(a, &real_sc).Must()
    Assert(real_flags.Len() == 8)
    real_csv := FormatProposalsCsv(a, real_flags).Must()
    Assert(real_csv == "ShadowRealm,decorators,source-phase-imports,source-phase-imports-module-source,import-defer,import-text,nonextensible-applies-to-private,await-dictionary")

    // 2. ParseCliOptions supports --config=flags-on, --config flags-on, --proposals, and --proposals=<list>.
    c1 := ["--config=flags-on"]
    o1 := ParseCliOptions(a, &c1, mut diag).Must()
    Assert(o1.config == "flags-on" && o1.proposals && o1.proposal_list.Len() == 0)
    c2 := ["--config", "flags-on"]
    o2 := ParseCliOptions(a, &c2, mut diag).Must()
    Assert(o2.config == "flags-on" && o2.proposals)
    c3 := ["--proposals=ShadowRealm,decorators"]
    o3 := ParseCliOptions(a, &c3, mut diag).Must()
    Assert(o3.proposals && o3.proposal_list == "ShadowRealm,decorators")

    for bad_cli in [["--config="], ["--proposals="]] {
        var failed := false
        _ = ParseCliOptions(a, &bad_cli, mut diag) else { failed = true }
        Assert(failed)
    }

    // 3. RunSuite with --config=flags-on selects only tests with a flag-status feature, launches worker with
    //    --proposals=<flag-list>, passes configuration/proposals in JSON requests, and writes the flags-on markdown report.
    tmp_root := fs.TempDir(a, sys.io).Must()
    scratch := a.Fmt("{t}/oct_t262_flags_on_test", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    suite_dir := a.Fmt("{s}/suite", (s: scratch)).Must()
    fs.MakeDirAll(sys.io, a.Fmt("{d}/built-ins/ShadowRealm", (d: suite_dir)).Must()).Must()
    fs.MakeDirAll(sys.io, a.Fmt("{d}/language/decorators", (d: suite_dir)).Must()).Must()
    fs.MakeDirAll(sys.io, a.Fmt("{d}/built-ins/Array", (d: suite_dir)).Must()).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    fs.WriteAll(sys.io, a.Fmt("{d}/built-ins/ShadowRealm/sr.js", (d: suite_dir)).Must(), "/*---\ndescription: sr\nflags: [onlyStrict]\nfeatures: [ShadowRealm]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/language/decorators/dec.js", (d: suite_dir)).Must(), "/*---\ndescription: dec\nflags: [onlyStrict]\nfeatures: [decorators]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/language/decorators/not10.js", (d: suite_dir)).Must(), "/*---\ndescription: drop\nflags: [onlyStrict]\nfeatures: [decorators, export-defer]\n---*/\n".AsBytes()).Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/built-ins/Array/core.js", (d: suite_dir)).Must(), "/*---\ndescription: core\nflags: [onlyStrict]\nfeatures: [Symbol]\n---*/\n".AsBytes()).Must()

    scope_path := a.Fmt("{s}/scope.txt", (s: scratch)).Must()
    exp_path := a.Fmt("{s}/expectations.txt", (s: scratch)).Must()
    status_path := a.Fmt("{s}/flags-on.md", (s: scratch)).Must()
    snap_path := a.Fmt("{s}/snap.txt", (s: scratch)).Must()
    worker_py := a.Fmt("{s}/flags_worker.py", (s: scratch)).Must()
    args_log := a.Fmt("{s}/worker_args.txt", (s: scratch)).Must()

    fs.WriteAll(sys.io, scope_path, real_scope_text.AsBytes()).Must()
    fs.WriteAll(sys.io, exp_path, b"").Must()
    py_worker := a.Fmt(
        "import json, sys\nwith open(r'{log}', 'w', encoding='utf-8') as f:\n    f.write('|'.join(sys.argv[1:]))\nfor line in sys.stdin:\n    req = json.loads(line)\n    assert req.get('configuration') == 'flags-on'\n    assert '--proposals=' + req.get('proposals', '') in sys.argv[1:]\n    sys.stdout.write(json.dumps({{'id': req['id'], 'status': 'pass', 'async_done': False, 'phase': '', 'error_type': '', 'message': '', 'ms': 1}}) + '\\n')\n    sys.stdout.flush()\n",
        (log: args_log),
    ).Must()
    fs.WriteAll(sys.io, worker_py, py_worker.AsBytes()).Must()

    cli := [
        "--root",
        root,
        "--suite",
        suite_dir,
        "--milestone",
        "L8",
        "--config=flags-on",
        "--scope",
        scope_path,
        "--expectations",
        exp_path,
        "--worker",
        "python",
        "--worker-arg",
        "-I",
        "--worker-arg",
        "-u",
        "--worker-arg",
        worker_py,
        "--status-out",
        status_path,
        "--snapshot-out",
        snap_path,
    ]
    opts := ParseCliOptions(a, &cli, mut diag).Must()
    rep := RunSuite(a, sys.heap, sys.io, &opts, mut diag).Must()
    Assert(rep.ci_ok)
    // Only flagged tests selected: ShadowRealm (pass), decorators (pass), not10 (skip: feature export-defer).
    // built-ins/Array/core.js (Symbol only) is NOT selected!
    snap_txt := fs.ReadText(a, sys.io, snap_path).Must()
    Assert(snap_txt.Has("built-ins/ShadowRealm/sr.js | strict | pass"))
    Assert(snap_txt.Has("language/decorators/dec.js | strict | pass"))
    Assert(snap_txt.Has("language/decorators/not10.js | sloppy | skip"))
    Assert(!snap_txt.Has("built-ins/Array/core.js"))

    // Verify worker CLI received `--config=flags-on` and `--proposals=<8 flag features>`.
    logged_args := fs.ReadText(a, sys.io, args_log).Must()
    Assert(logged_args.Has("--config=flags-on"))
    want_flag := a.Fmt("--proposals={c}", (c: real_csv)).Must()
    Assert(logged_args.Has(want_flag))

    // Verify generated flags-on markdown header and skip summary.
    status_md := fs.ReadText(a, sys.io, status_path).Must()
    Assert(status_md.Has("# test262 status: flags-on (L8)"))
    Assert(status_md.Has("- Pass: 2\n- Fail: 0\n- Timeout: 0\n- Skip: 1\n- Crash: 0"))
    Assert(status_md.Has("feature export-defer (-)"))

    // 4. Invalid --proposals=<unknown> fails RunSuite cleanly with Test262Error.
    bad_cli := ["--root", root, "--suite", suite_dir, "--milestone", "L8", "--scope", scope_path, "--expectations", exp_path, "--proposals=no-such-feature", "--dry-run"]
    bad_opts := ParseCliOptions(a, &bad_cli, mut diag).Must()
    var bad_failed := false
    _ = RunSuite(a, sys.heap, sys.io, &bad_opts, mut diag) else { bad_failed = true }
    Assert(bad_failed && diag.Str().Has("unknown proposal"))
}
