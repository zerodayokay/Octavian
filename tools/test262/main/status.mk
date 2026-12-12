// Why: Formats Test262 markdown status summaries, deterministic path-hash sampling, module mappings, and snapshot diffs.
// What: `DirCounts`, `SkipBucket`, `ModuleMapEntry`, `StatusDiff`, `InDeterministicSample`, `ParseModuleMap`, `ResolveModulePrefixes`, `MatchesAnyPrefix`, `BuildSkipSummary`, `FormatStatusMarkdown`, `FormatOutcomeSnapshot`, `DiffOutcomeSnapshots`, and `FormatStatusDiff`.
// How: Aggregates directory and skip-reason counts, validates non-empty skip reasons, and compares per-test outcome snapshots.

import std.hash

/// Counts recorded for one directory or suite summary in the per-config markdown status report.
export struct DirCounts {
    /// Directory key (e.g. `built-ins` or `built-ins/Array`).
    export name: str
    /// Passing run count.
    export pass_cnt: int
    /// Failing run count (includes unexpected failures and expected non-passing `fail`).
    export fail_cnt: int
    /// Timed-out run count.
    export timeout_cnt: int
    /// Skipped test count.
    export skip_cnt: int
    /// Crashed run count.
    export crash_cnt: int
}

/// Skip reason bucket produced for skip verification and reporting.
export struct SkipBucket {
    /// Skip reason naming path rule, feature, flag, or locale.
    export reason: str
    /// Number of tests skipped for this reason.
    export count: int
}

/// Mapping entry from an engine module name (`tools/test262/map.txt`) to test262 path prefixes.
export struct ModuleMapEntry {
    /// Module name (e.g. `oct_exec.builtins/string`, `oct_front.prism`).
    export module: str
    /// Mapped test262 relative path prefixes under `test/`.
    export prefixes: []str
}

/// Result of comparing two per-test outcome snapshots for `--diff-status`.
export struct StatusDiff {
    /// Tests present in current snapshot and absent from previous snapshot.
    export added: []str
    /// Tests present in previous snapshot and absent from current snapshot.
    export removed: []str
    /// Tests that passed in previous snapshot and now fail/timeout/crash.
    export newly_failing: []str
    /// Tests that failed/timed out/crashed in previous snapshot and now pass.
    export newly_passing: []str
}

/// Returns true iff `rel_path` belongs to the deterministic `percent`% path-hash sample.
/// Uses `std.hash.Xx` over the normalized relative path so the sample is stable across runs and hosts.
export InDeterministicSample(rel_path: str, percent: int): bool {
    if percent <= 0 {
        return false
    }
    if percent >= 100 {
        return true
    }
    h := hash.Xx(rel_path.AsBytes())
    bucket := Trunc[int](h % 100)
    return bucket < percent
}

/// Parses `tools/test262/map.txt` entries of the form `<module> | <prefix1>, <prefix2>, ...`.
export ParseModuleMap(a: &Arena into a, content: str into a, diag: mut Text): Test262Error![]ModuleMapEntry from a, content {
    lines := SplitLinesNormalized(a, content) else { SetDiag(diag, "out of memory parsing map.txt")
        fail Test262Error }
    ls := lines.Done()
    var out := List[ModuleMapEntry].New(a)
    for idx in 0..ls.Len() {
        line := TrimAscii(ls[idx])
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        cols := SplitPipeFields(a, line) else { SetDiag(diag, "out of memory splitting map.txt")
            fail Test262Error }
        cs := cols.Done()
        if cs.Len() != 2 || cs[0].Len() == 0 {
            msg := a.Fmt("map.txt:{n}: expected `<module> | <prefix1>, ...`", (n: idx + 1)) else { "malformed map.txt line" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        mod_name := a.Dup(cs[0]) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        raw_prefs := cs[1]
        var plist := List[str].New(a)
        bs := raw_prefs.AsBytes()
        var start := 0
        for i in 0..bs.Len() + 1 {
            if i == bs.Len() || bs[i] == b',' {
                seg := TrimAscii(raw_prefs[start..i])
                if seg.Len() > 0 {
                    seg_dup := a.Dup(seg) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                    plist.Push(seg_dup) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                }
                start = i + 1
            }
        }
        if plist.Len() == 0 {
            msg := a.Fmt("map.txt:{n}: module `{m}` has no test262 path prefixes", (n: idx + 1, m: mod_name)) else { "empty prefix list in map.txt" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        out.Push(ModuleMapEntry(module: mod_name, prefixes: plist.Done()[..])) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    return out.Done()[..]
}

/// Resolves requested `modules` against `entries` and returns deduplicated test262 prefixes.
export ResolveModulePrefixes(a: &Arena, entries: []ModuleMapEntry, modules: []str, diag: mut Text): Test262Error![]str from a {
    var out := List[str].New(a)
    for i in 0..modules.Len() {
        m := modules[i]
        var found := false
        for j in 0..entries.Len() {
            if entries[j].module == m {
                found = true
                ps := entries[j].prefixes
                for k in 0..ps.Len() {
                    p := ps[k]
                    var seen := false
                    cur := out.Items()
                    for x in 0..cur.Len() {
                        if cur[x] == p {
                            seen = true
                            break
                        }
                    }
                    if !seen {
                        p_dup := a.Dup(p) else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                        out.Push(p_dup) else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                    }
                }
            }
        }
        if !found {
            msg := a.Fmt("module `{m}` not found in tools/test262/map.txt", (m: m)) else { "unknown module in map.txt" }
            SetDiag(diag, msg)
            fail Test262Error
        }
    }
    return out.Done()[..]
}

/// Returns true iff `prefixes` is empty or `rel_path` starts with at least one prefix.
export MatchesAnyPrefix(rel_path: str, prefixes: []str): bool {
    if prefixes.Len() == 0 {
        return true
    }
    for i in 0..prefixes.Len() {
        if rel_path.StartsWith(prefixes[i]) {
            return true
        }
    }
    return false
}

/// Aggregates skip counts by reason and fails if any `Skip` lacks a reason.
export BuildSkipSummary(a: &Arena, results: []JobResult, diag: mut Text): Test262Error![]SkipBucket from a {
    var buckets := List[SkipBucket].New(a)
    for i in 0..results.Len() {
        r := results[i]
        if r.outcome != RunOutcome.Skip {
            continue
        }
        if TrimAscii(r.skip_reason).Len() == 0 {
            msg := a.Fmt("VT6 violation: skipped test `{p}` has no skip reason", (p: r.rel_path)) else { "VT6: skip without reason" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        items := buckets.ItemsMut()
        var found_idx := -1
        for j in 0..items.Len() {
            if items[j].reason == r.skip_reason {
                found_idx = j
                break
            }
        }
        if found_idx >= 0 {
            items[found_idx].count += 1
        } else {
            reason_dup := a.Dup(r.skip_reason) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            buckets.Push(SkipBucket(reason: reason_dup, count: 1)) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        }
    }
    buckets.SortStable(a.Alloc(), fn(x: &SkipBucket, y: &SkipBucket): bool {
        if x.count != y.count {
            return x.count > y.count
        }
        return x.reason < y.reason
    }) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    return buckets.Done()[..]
}

AddOutcomeCount(list: mut List[DirCounts], key: str into list, outcome: RunOutcome): OutOfMemory!void {
    items := list.Items()
    var idx := -1
    for i in 0..items.Len() {
        if items[i].name == key {
            idx = i
            break
        }
    }
    if idx < 0 {
        try list.Push(DirCounts(name: key, pass_cnt: 0, fail_cnt: 0, timeout_cnt: 0, skip_cnt: 0, crash_cnt: 0))
        items2 := list.Items()
        idx = items2.Len() - 1
    }
    items3 := list.ItemsMut()
    match outcome {
        .Pass { items3[idx].pass_cnt += 1 }
        .Fail { items3[idx].fail_cnt += 1 }
        .Timeout { items3[idx].timeout_cnt += 1 }
        .Skip { items3[idx].skip_cnt += 1 }
        .Crash { items3[idx].crash_cnt += 1 }
        .RunnerError { items3[idx].crash_cnt += 1 }
    }
}

SortDirCounts(arr: mut []DirCounts) {
    for i in 1..arr.Len() {
        cur := arr[i]
        var j := i
        for j > 0 && cur.name < arr[j - 1].name {
            arr[j] = arr[j - 1]
            j -= 1
        }
        arr[j] = cur
    }
}

FormatPassFraction(a: &Arena, pass_cnt: int, non_skip_cnt: int): OutOfMemory!str from a {
    if non_skip_cnt <= 0 {
        return "n/a"
    }
    scaled := (Cast[i64](pass_cnt) * 10000 + Cast[i64](non_skip_cnt) / 2) / Cast[i64](non_skip_cnt)
    whole := scaled / 10000
    frac := scaled % 10000
    d1 := frac / 1000
    d2 := (frac / 100) % 10
    d3 := (frac / 10) % 10
    d4 := frac % 10
    return try a.Fmt("{w}.{a}{b}{c}{d}", (w: whole, a: d1, b: d2, c: d3, d: d4))
}

AppendDirTable(a: &Arena, buf: mut List[u8], heading: str, rows: []DirCounts): OutOfMemory!void {
    h := try a.Fmt("\n## {h}\n\n| Directory | Pass | Fail | Timeout | Skip | Crash | Pass Fraction |\n|---|---:|---:|---:|---:|---:|---:|\n", (h: heading))
    try PushStr(buf, h)
    for i in 0..rows.Len() {
        c := rows[i]
        non_skip := c.pass_cnt + c.fail_cnt + c.timeout_cnt + c.crash_cnt
        frac := try FormatPassFraction(a, c.pass_cnt, non_skip)
        row := try a.Fmt("| {n} | {p} | {f} | {t} | {s} | {cr} | {fr} |\n", (n: c.name, p: c.pass_cnt, f: c.fail_cnt, t: c.timeout_cnt, s: c.skip_cnt, cr: c.crash_cnt, fr: frac))
        try PushStr(buf, row)
    }
}

/// Formats the markdown status report for `<configuration>`.
export FormatStatusMarkdown(a: &Arena, config: str, milestone: str, results: []JobResult, diag: mut Text): Test262Error!str from a {
    var top_list := List[DirCounts].New(a)
    var sub_list := List[DirCounts].New(a)
    var tot_pass := 0
    var tot_fail := 0
    var tot_timeout := 0
    var tot_skip := 0
    var tot_crash := 0

    for i in 0..results.Len() {
        r := results[i]
        match r.outcome {
            .Pass { tot_pass += 1 }
            .Fail { tot_fail += 1 }
            .Timeout { tot_timeout += 1 }
            .Skip { tot_skip += 1 }
            .Crash { tot_crash += 1 }
            .RunnerError { tot_crash += 1 }
        }
        dirs := ExtractTopAndSubDir(a, r.rel_path) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        top_dup := a.Dup(dirs.top) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        sub_dup := a.Dup(dirs.sub) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        AddOutcomeCount(mut top_list, top_dup, r.outcome) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        AddOutcomeCount(mut sub_list, sub_dup, r.outcome) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    top_arr := top_list.Done()
    sub_arr := sub_list.Done()
    SortDirCounts(top_arr)
    SortDirCounts(sub_arr)

    skips := try BuildSkipSummary(a, results, diag)

    var buf := List[u8].New(a)
    non_skip := tot_pass + tot_fail + tot_timeout + tot_crash
    tot_frac := FormatPassFraction(a, tot_pass, non_skip) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    hdr := a.Fmt("# test262 status: {c} ({m})\n\nGenerated by `oct_test262`. See [Language support](https://zerodayokay.github.io/Octavian/conformance) for the scope and commands.\n\n- Pass: {p}\n- Fail: {f}\n- Timeout: {t}\n- Skip: {s}\n- Crash: {cr}\n- Pass fraction (non-skipped): {fr}\n", (c: config, m: milestone, p: tot_pass, f: tot_fail, t: tot_timeout, s: tot_skip, cr: tot_crash, fr: tot_frac)) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    PushStr(mut buf, hdr) else { SetDiag(diag, "out of memory")
        fail Test262Error }

    AppendDirTable(a, mut buf, "Top-level directories", top_arr[..]) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    AppendDirTable(a, mut buf, "Second-level directories", sub_arr[..]) else { SetDiag(diag, "out of memory")
        fail Test262Error }

    PushStr(mut buf, "\n## Skip summary (VT6)\n\n| Reason | Count |\n|---|---:|\n") else { SetDiag(diag, "out of memory")
        fail Test262Error }
    for i in 0..skips.Len() {
        b := skips[i]
        row := a.Fmt("| {r} | {c} |\n", (r: b.reason, c: b.count)) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        PushStr(mut buf, row) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    return str.From(buf.Done()[..]) else { SetDiag(diag, "invalid UTF-8 in status markdown")
        fail Test262Error }
}

/// Formats a sorted per-run outcome snapshot (`<rel_path> | <mode> | <outcome>`) used by `--diff-status`.
export FormatOutcomeSnapshot(a: &Arena, results: []JobResult, diag: mut Text): Test262Error!str from a {
    var keys := List[str].New(a)
    for i in 0..results.Len() {
        r := results[i]
        line := a.Fmt("{p} | {m} | {o}", (p: r.rel_path, m: RunModeName(r.mode), o: RunOutcomeName(r.outcome))) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        keys.Push(line) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    keys.SortStable(a.Alloc(), fn(x: &str, y: &str): bool {
        return *x < *y
    }) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    arr := keys.Done()
    var buf := List[u8].New(a)
    for i in 0..arr.Len() {
        PushStr(mut buf, arr[i]) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        PushStr(mut buf, "\n") else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    return str.From(buf.Done()[..]) else { SetDiag(diag, "invalid UTF-8")
        fail Test262Error }
}

struct SnapshotRow {
    key: str
    outcome: str
}

ParseSnapshotRows(a: &Arena, text: str into a, diag: mut Text): Test262Error![]SnapshotRow from a, text {
    lines := SplitLinesNormalized(a, text) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    ls := lines.Done()
    var out := List[SnapshotRow].New(a)
    for idx in 0..ls.Len() {
        t := TrimAscii(ls[idx])
        if t.Len() == 0 || t.StartsWith("#") {
            continue
        }
        cols := SplitPipeFields(a, t) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        cs := cols.Done()
        if cs.Len() != 3 {
            msg := a.Fmt("snapshot line {n}: expected `<path> | <mode> | <outcome>`", (n: idx + 1)) else { "malformed snapshot line" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        key := a.Fmt("{p} [{m}]", (p: cs[0], m: cs[1])) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        out.Push(SnapshotRow(key: key, outcome: cs[2])) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    out.SortStable(a.Alloc(), fn(x: &SnapshotRow, y: &SnapshotRow): bool {
        return x.key < y.key
    }) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    return out.Done()[..]
}

/// Computes `added`, `removed`, `newly_failing`, and `newly_passing` across two outcome snapshots.
export DiffOutcomeSnapshots(a: &Arena, prev_text: str into a, curr_text: str into a, diag: mut Text): Test262Error!StatusDiff from a, prev_text, curr_text {
    prev := try ParseSnapshotRows(a, prev_text, diag)
    curr := try ParseSnapshotRows(a, curr_text, diag)

    var added := List[str].New(a)
    var removed := List[str].New(a)
    var newly_failing := List[str].New(a)
    var newly_passing := List[str].New(a)

    var pi := 0
    var ci := 0
    for pi < prev.Len() && ci < curr.Len() {
        p := prev[pi]
        c := curr[ci]
        if p.key == c.key {
            p_pass := p.outcome == "pass"
            c_pass := c.outcome == "pass"
            c_fail := c.outcome == "fail" || c.outcome == "timeout" || c.outcome == "crash" || c.outcome == "runner-error"
            p_fail := p.outcome == "fail" || p.outcome == "timeout" || p.outcome == "crash" || p.outcome == "runner-error"
            if p_pass && c_fail {
                k_dup := a.Dup(c.key) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                newly_failing.Push(k_dup) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            } else if p_fail && c_pass {
                k_dup := a.Dup(c.key) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                newly_passing.Push(k_dup) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
            pi += 1
            ci += 1
        } else if p.key < c.key {
            k_dup := a.Dup(p.key) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            removed.Push(k_dup) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            pi += 1
        } else {
            k_dup := a.Dup(c.key) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            added.Push(k_dup) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            ci += 1
        }
    }
    for pi < prev.Len() {
        k_dup := a.Dup(prev[pi].key) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        removed.Push(k_dup) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        pi += 1
    }
    for ci < curr.Len() {
        k_dup := a.Dup(curr[ci].key) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        added.Push(k_dup) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        ci += 1
    }

    return StatusDiff(
        added: added.Done()[..],
        removed: removed.Done()[..],
        newly_failing: newly_failing.Done()[..],
        newly_passing: newly_passing.Done()[..],
    )
}

/// Formats a `StatusDiff` as human-readable markdown for test262 update summaries.
export FormatStatusDiff(a: &Arena, d: &StatusDiff): OutOfMemory!str from a {
    var buf := List[u8].New(a)
    hdr := try a.Fmt("# test262 bump diff\n\n- Added: {a}\n- Removed: {r}\n- Newly failing: {nf}\n- Newly passing: {np}\n", (a: d.added.Len(), r: d.removed.Len(), nf: d.newly_failing.Len(), np: d.newly_passing.Len()))
    try PushStr(mut buf, hdr)
    if d.added.Len() > 0 {
        try PushStr(mut buf, "\n## Added\n")
        for i in 0..d.added.Len() {
            ln := try a.Fmt("- {v}\n", (v: d.added[i]))
            try PushStr(mut buf, ln)
        }
    }
    if d.removed.Len() > 0 {
        try PushStr(mut buf, "\n## Removed\n")
        for i in 0..d.removed.Len() {
            ln := try a.Fmt("- {v}\n", (v: d.removed[i]))
            try PushStr(mut buf, ln)
        }
    }
    if d.newly_failing.Len() > 0 {
        try PushStr(mut buf, "\n## Newly failing\n")
        for i in 0..d.newly_failing.Len() {
            ln := try a.Fmt("- {v}\n", (v: d.newly_failing[i]))
            try PushStr(mut buf, ln)
        }
    }
    if d.newly_passing.Len() > 0 {
        try PushStr(mut buf, "\n## Newly passing\n")
        for i in 0..d.newly_passing.Len() {
            ln := try a.Fmt("- {v}\n", (v: d.newly_passing[i]))
            try PushStr(mut buf, ln)
        }
    }
    return str.From(buf.Done()[..]) else { "" }
}
