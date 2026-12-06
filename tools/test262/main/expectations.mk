// Why: Parses `tests/test262/expectations.txt` and judges actual Test262 outcomes against allowed non-passing entries.
// What: `ExpectedOutcome`, `ExpectedOutcomeName`, `RunOutcome`, `RunOutcomeName`, `ExpectationEntry`, `ExpectationsTable`, `ExpectationVerdict`, `ParseExpectations`, `FindExpectation`, and `EvaluateExpectation`.
// How: Rejects `crash` entries and overlapping rules, treats unexpected passes and unexpected failures as CI failures, and requires exact `(path, mode, config)` evaluation.

/// Allowed non-passing expectation statuses in `expectations.txt` (`crash` is never valid).
export enum ExpectedOutcome {
    Fail
    Timeout
}

/// Returns the canonical lowercase string for `e`.
export ExpectedOutcomeName(e: ExpectedOutcome): str {
    return match e {
        .Fail { "fail" }
        .Timeout { "timeout" }
    }
}

/// Final per-run outcome produced by the test262 runner.
export enum RunOutcome {
    Pass
    Fail
    Timeout
    Crash
    Skip
    RunnerError
}

/// Returns the canonical lowercase string for `o`.
export RunOutcomeName(o: RunOutcome): str {
    return match o {
        .Pass { "pass" }
        .Fail { "fail" }
        .Timeout { "timeout" }
        .Crash { "crash" }
        .Skip { "skip" }
        .RunnerError { "runner-error" }
    }
}

/// Parsed line from `tests/test262/expectations.txt`.
export struct ExpectationEntry {
    /// Relative test path under `test/`.
    export path: str
    /// Mode pattern (`strict`, `sloppy`, `module`, `raw`, or `*`).
    export mode_pat: str
    /// Configuration pattern (`ray`, `glint-first`, etc., or `*`).
    export config_pat: str
    /// Expected non-passing outcome (`fail` or `timeout`).
    export expected: ExpectedOutcome
    /// Bug or feature reason string.
    export reason: str
    /// 1-based line number in `expectations.txt`.
    export line: int
}

/// Collection of validated expectations from `tests/test262/expectations.txt`.
export struct ExpectationsTable {
    /// Parsed entries.
    export entries: []ExpectationEntry
}

/// Result of checking a single run's actual outcome against `ExpectationsTable`.
export struct ExpectationVerdict {
    /// True iff the run satisfies `expectations.txt`.
    export ci_ok: bool
    /// True iff an expectation matched and was satisfied as expected.
    export was_expected_fail: bool
    /// Diagnostic explanation when `ci_ok` is false.
    export diagnostic: str
}

PatternsOverlap(a_pat: str, b_pat: str): bool {
    return a_pat == "*" || b_pat == "*" || a_pat == b_pat
}

IsTierConfigRequiringBugId(cfg: str): bool {
    return cfg == "quicken" ||
        cfg == "glint-first" ||
        cfg == "helios-o1-forced" ||
        cfg == "helios-o2-forced" ||
        cfg == "exits"
}

/// Parses and validates `tests/test262/expectations.txt` (writing error details to `diag` on failure).
export ParseExpectations(a: &Arena, content: str into a, diag: mut Text): Test262Error!ExpectationsTable from a, content {
    lines := SplitLinesNormalized(a, content) else { SetDiag(diag, "out of memory parsing expectations.txt")
        fail Test262Error }
    ls := lines.Done()
    var list := List[ExpectationEntry].New(a)

    for idx in 0..ls.Len() {
        line := TrimAscii(ls[idx])
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        cols := SplitPipeFields(a, line) else { SetDiag(diag, "out of memory splitting expectations line")
            fail Test262Error }
        cs := cols.Done()
        if cs.Len() != 5 {
            msg := a.Fmt("expectations.txt:{n}: expected 5 `|`-separated fields", (n: idx + 1)) else { "malformed expectations.txt line" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        path := cs[0]
        mode_pat := cs[1]
        config_pat := cs[2]
        status_str := cs[3]
        reason := cs[4]

        if path.Len() == 0 {
            msg := a.Fmt("expectations.txt:{n}: empty test path", (n: idx + 1)) else { "empty test path" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if mode_pat != "*" && ParseRunMode(mode_pat).IsNone() {
            msg := a.Fmt("expectations.txt:{n}: invalid mode `{m}`", (n: idx + 1, m: mode_pat)) else { "invalid mode" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if config_pat.Len() == 0 {
            msg := a.Fmt("expectations.txt:{n}: empty configuration", (n: idx + 1)) else { "empty configuration" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if status_str == "crash" {
            msg := a.Fmt("expectations.txt:{n}: VT5 violation: `crash` is never a legal expectation", (n: idx + 1)) else { "VT5: crash expectation forbidden" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        var exp := ExpectedOutcome.Fail
        if status_str == "fail" {
            exp = ExpectedOutcome.Fail
        } else if status_str == "timeout" {
            exp = ExpectedOutcome.Timeout
        } else {
            msg := a.Fmt("expectations.txt:{n}: invalid expected status `{s}` (must be `fail` or `timeout`)", (n: idx + 1, s: status_str)) else { "invalid expected status" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if reason.Len() == 0 {
            msg := a.Fmt("expectations.txt:{n}: empty reason", (n: idx + 1)) else { "empty reason" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if exp == ExpectedOutcome.Fail && IsTierConfigRequiringBugId(config_pat) && !reason.Has("BUG-") {
            msg := a.Fmt("expectations.txt:{n}: tier configuration `{c}` failure must cite a BUG- id", (n: idx + 1, c: config_pat)) else { "tier config fail must cite BUG- id" }
            SetDiag(diag, msg)
            fail Test262Error
        }

        prev := list.Items()
        for j in 0..prev.Len() {
            p := prev[j]
            if p.path == path && PatternsOverlap(p.mode_pat, mode_pat) && PatternsOverlap(p.config_pat, config_pat) {
                msg := a.Fmt("expectations.txt:{n}: overlapping rules (VT5 forbids `*` and specific config matching same run) with line {k}", (n: idx + 1, k: p.line)) else { "overlapping expectation rules" }
                SetDiag(diag, msg)
                fail Test262Error
            }
        }

        list.Push(ExpectationEntry(
            path: path,
            mode_pat: mode_pat,
            config_pat: config_pat,
            expected: exp,
            reason: reason,
            line: idx + 1,
        )) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }

    return ExpectationsTable(entries: list.Done()[..])
}

/// Finds the unique expectation entry matching `(rel_path, mode_name, config_name)`, if any.
export FindExpectation(tbl: &ExpectationsTable, rel_path: str, mode_name: str, config_name: str): ?ExpectationEntry from tbl {
    for i in 0..tbl.entries.Len() {
        e := tbl.entries[i]
        if e.path == rel_path &&
            (e.mode_pat == "*" || e.mode_pat == mode_name) &&
            (e.config_pat == "*" || e.config_pat == config_name) {
            return some(e)
        }
    }
    return none
}

/// Evaluates `actual` outcome against `tbl`.
export EvaluateExpectation(a: &Arena, tbl: &ExpectationsTable, rel_path: str, mode_name: str, config_name: str, actual: RunOutcome, message: str): OutOfMemory!ExpectationVerdict from a {
    if actual == RunOutcome.Skip {
        return ExpectationVerdict(ci_ok: true, was_expected_fail: false, diagnostic: "")
    }
    if actual == RunOutcome.Crash {
        diag := try a.Fmt("VT5: crash on {p} [{m}] ({cfg}): {msg}", (p: rel_path, m: mode_name, cfg: config_name, msg: message))
        return ExpectationVerdict(ci_ok: false, was_expected_fail: false, diagnostic: diag)
    }
    if actual == RunOutcome.RunnerError {
        diag := try a.Fmt("runner-error on {p} [{m}]: {msg}", (p: rel_path, m: mode_name, msg: message))
        return ExpectationVerdict(ci_ok: false, was_expected_fail: false, diagnostic: diag)
    }

    matched := FindExpectation(tbl, rel_path, mode_name, config_name) else {
        if actual == RunOutcome.Pass {
            return ExpectationVerdict(ci_ok: true, was_expected_fail: false, diagnostic: "")
        }
        diag := try a.Fmt("unexpected {s} on {p} [{m}] ({cfg}): {msg}", (s: RunOutcomeName(actual), p: rel_path, m: mode_name, cfg: config_name, msg: message))
        return ExpectationVerdict(ci_ok: false, was_expected_fail: false, diagnostic: diag)
    }

    if actual == RunOutcome.Pass {
        diag := try a.Fmt("VT5: unexpected pass on {p} [{m}] ({cfg}) (expected {e}: {r})", (p: rel_path, m: mode_name, cfg: config_name, e: ExpectedOutcomeName(matched.expected), r: matched.reason))
        return ExpectationVerdict(ci_ok: false, was_expected_fail: false, diagnostic: diag)
    }

    exp_matches := (actual == RunOutcome.Fail && matched.expected == ExpectedOutcome.Fail) ||
        (actual == RunOutcome.Timeout && matched.expected == ExpectedOutcome.Timeout)
    if exp_matches {
        return ExpectationVerdict(ci_ok: true, was_expected_fail: true, diagnostic: "")
    }

    diag := try a.Fmt("expected {e} but got {a} on {p} [{m}] ({cfg}): {msg}", (e: ExpectedOutcomeName(matched.expected), a: RunOutcomeName(actual), p: rel_path, m: mode_name, cfg: config_name, msg: message))
    return ExpectationVerdict(ci_ok: false, was_expected_fail: false, diagnostic: diag)
}
