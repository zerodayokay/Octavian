// Why: Parses `tests/test262/scope.txt` and evaluates path, feature, proposal-flag, and locale gating.
// What: `PathRule`, `FeatureRule`, `ScopeTable`, `FilterResult`, `ParseMilestoneNum`, `ParseScopeFile`, `LookupPathRule`, `LookupFeatureRule`, `CollectFlagFeatures`, `FormatProposalsCsv`, `HasFlagFeature`, `ParseProposalCsv`, `IsLocaleSupported`, `EvaluateScopeWithProposals`, and `EvaluateScope`.
// How: Matches longest path prefixes, validates every frontmatter feature against `[features]`, supports `flag` proposal subsets, and returns explicit skip reasons.

/// Path routing rule from `tests/test262/scope.txt`.
export struct PathRule {
    /// Path prefix relative to test262 `test/` (e.g. `intl402/`, `language/statements/class/`).
    export prefix: str
    /// Target milestone (`L1`..`L8`) or `-` (excluded at all milestones).
    export milestone: str
    /// Human-readable reason from `scope.txt`.
    export reason: str
}

/// Feature routing rule from `tests/test262/scope.txt`.
export struct FeatureRule {
    /// Test262 feature flag name.
    export name: str
    /// Target milestone (`L1`..`L8`) or `-`.
    export milestone: str
    /// Scope status (`1.0`, `flag`, or `not 1.0`).
    export status: str
    /// Optional note from `scope.txt`.
    export note: str
}

/// Parsed `tests/test262/scope.txt` table.
export struct ScopeTable {
    /// Path rules in `[paths]`.
    export path_rules: []PathRule
    /// Feature rules in `[features]`.
    export features: []FeatureRule
}

/// Result of filtering a test262 test against `scope.txt` and locale support.
export enum FilterResult {
    Run
    Skip(reason: str)
    RunnerErr(msg: str)
}

/// Parses a milestone token (`L1`..`L8`) into `1..8`, or `none` for `-` / invalid strings.
export ParseMilestoneNum(m: str): ?int {
    if m.Len() == 2 && m.StartsWith("L") {
        d := m.AsBytes()[1]
        if d >= b'1' && d <= b'8' {
            return some(int(d - b'0'))
        }
    }
    return none
}

SplitPipeFields(a: &Arena, line: str into a): OutOfMemory!List[str] from a, line {
    var out := List[str].New(a)
    bs := line.AsBytes()
    var start := 0
    for i in 0..bs.Len() {
        if bs[i] == b'|' {
            try out.Push(TrimAscii(line[start..i]))
            start = i + 1
        }
    }
    try out.Push(TrimAscii(line[start..]))
    return out
}

/// Parses `tests/test262/scope.txt` into a `ScopeTable` (writing error details to `diag` on failure).
export ParseScopeFile(a: &Arena, content: str into a, diag: mut Text): Test262Error!ScopeTable from a, content {
    lines := SplitLinesNormalized(a, content) else { SetDiag(diag, "out of memory parsing scope.txt")
        fail Test262Error }
    ls := lines.Done()
    var path_rules := List[PathRule].New(a)
    var feature_rules := List[FeatureRule].New(a)
    var section := 0 // 0=none, 1=paths, 2=features
    for idx in 0..ls.Len() {
        line := TrimAscii(ls[idx])
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        if line == "[paths]" {
            section = 1
            continue
        }
        if line == "[features]" {
            section = 2
            continue
        }
        cols := SplitPipeFields(a, line) else { SetDiag(diag, "out of memory splitting scope.txt line")
            fail Test262Error }
        cs := cols.Done()
        if section == 1 {
            if cs.Len() < 3 || cs[0] != "path" {
                msg := a.Fmt("malformed [paths] line {n} in scope.txt", (n: idx + 1)) else { "malformed [paths] line in scope.txt" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            prefix := cs[1]
            ms := cs[2]
            if ms != "-" && ParseMilestoneNum(ms).IsNone() {
                msg := a.Fmt("invalid milestone `{m}` on scope.txt line {n}", (m: ms, n: idx + 1)) else { "invalid milestone in scope.txt" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            reason := if cs.Len() >= 4 { cs[3] } else { "" }
            path_rules.Push(PathRule(prefix: prefix, milestone: ms, reason: reason)) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        } else if section == 2 {
            if cs.Len() < 4 || cs[0] != "feature" {
                msg := a.Fmt("malformed [features] line {n} in scope.txt", (n: idx + 1)) else { "malformed [features] line in scope.txt" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            name := cs[1]
            ms := cs[2]
            status := cs[3]
            if ms != "-" && ParseMilestoneNum(ms).IsNone() {
                msg := a.Fmt("invalid feature milestone `{m}` on scope.txt line {n}", (m: ms, n: idx + 1)) else { "invalid feature milestone in scope.txt" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            if status != "1.0" && status != "flag" && status != "not 1.0" {
                msg := a.Fmt("invalid feature status `{s}` on scope.txt line {n}", (s: status, n: idx + 1)) else { "invalid feature status in scope.txt" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            note := if cs.Len() >= 5 { cs[4] } else { "" }
            feature_rules.Push(FeatureRule(name: name, milestone: ms, status: status, note: note)) else { SetDiag(diag, "out of memory")
                fail Test262Error }
        } else {
            msg := a.Fmt("entry outside [paths]/[features] section at scope.txt line {n}", (n: idx + 1)) else { "entry outside section in scope.txt" }
            SetDiag(diag, msg)
            fail Test262Error
        }
    }
    return ScopeTable(path_rules: path_rules.Done()[..], features: feature_rules.Done()[..])
}

/// Finds the longest matching path prefix rule in `sc` for `rel_path`.
export LookupPathRule(sc: &ScopeTable, rel_path: str): ?PathRule from sc {
    var best: ?PathRule = none
    var best_len := -1
    for i in 0..sc.path_rules.Len() {
        r := sc.path_rules[i]
        if rel_path.StartsWith(r.prefix) && r.prefix.Len() > best_len {
            best = some(r)
            best_len = r.prefix.Len()
        }
    }
    return best
}

/// Looks up `name` in `sc.features`.
export LookupFeatureRule(sc: &ScopeTable, name: str): ?FeatureRule from sc {
    for i in 0..sc.features.Len() {
        f := sc.features[i]
        if f.name == name {
            return some(f)
        }
    }
    return none
}

/// Collects every active `flag`-status feature name from `sc` in table order.
export CollectFlagFeatures(a: &Arena, sc: &ScopeTable): OutOfMemory![]str from a {
    var out := List[str].New(a)
    for i in 0..sc.features.Len() {
        f := sc.features[i]
        if f.status == "flag" && f.milestone != "-" {
            try out.Push(try a.Dup(f.name))
        }
    }
    return out.Done()[..]
}

/// Formats `flags` as a comma-separated `--proposals` list.
export FormatProposalsCsv(a: &Arena, flags: []str): OutOfMemory!str from a {
    var t := Text.New(a)
    for i in 0..flags.Len() {
        if i > 0 {
            try t.Push(",")
        }
        try t.Push(flags[i])
    }
    return try a.Dup(t.Str())
}

/// Returns true iff `fm.features` includes at least one `flag`-status feature from `sc`.
export HasFlagFeature(sc: &ScopeTable, fm: &Frontmatter): bool {
    for i in 0..fm.features.Len() {
        if frule := LookupFeatureRule(sc, fm.features[i]) {
            if frule.status == "flag" {
                return true
            }
        }
    }
    return false
}

/// Parses and validates a comma-separated `--proposals=<list>` against `sc`'s `flag`-status features.
export ParseProposalCsv(a: &Arena, sc: &ScopeTable, csv: str, diag: mut Text): Test262Error![]str from a {
    if csv.Len() == 0 {
        SetDiag(diag, "--proposals list must not be empty")
        fail Test262Error
    }
    var out := List[str].New(a)
    bs := csv.AsBytes()
    var start := 0
    for i in 0..bs.Len() + 1 {
        if i == bs.Len() || bs[i] == b',' {
            seg := TrimAscii(csv[start..i])
            if seg.Len() == 0 {
                SetDiag(diag, "empty entry in --proposals list")
                fail Test262Error
            }
            frule := LookupFeatureRule(sc, seg) else {
                msg := a.Fmt("unknown proposal `{p}` not listed in scope.txt", (p: seg)) else { "unknown proposal in --proposals" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            if frule.status != "flag" || frule.milestone == "-" {
                msg := a.Fmt("feature `{p}` is not a `flag`-status proposal in scope.txt", (p: seg)) else { "feature is not a flag proposal" }
                SetDiag(diag, msg)
                fail Test262Error
            }
            dup := a.Dup(seg) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            out.Push(dup) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            start = i + 1
        }
    }
    return out.Done()[..]
}

ListHasStr(items: []str, target: str): bool {
    for i in 0..items.Len() {
        if items[i] == target {
            return true
        }
    }
    return false
}

/// Returns true iff locale tag `tag` is supported at milestone `milestone_num`.
export IsLocaleSupported(tag: str, milestone_num: int): bool {
    if milestone_num < 8 {
        return tag == "en-US"
    }
    return tag.Len() > 0
}

/// Evaluates whether `rel_path` with parsed `fm` runs or skips at `milestone_num`, allowing only `enabled_proposals`
/// when non-empty.
export EvaluateScopeWithProposals(a: &Arena, sc: &ScopeTable, milestone_num: int, proposals: bool, enabled_proposals: []str, rel_path: str, fm: &Frontmatter): OutOfMemory!FilterResult from a {
    prule := LookupPathRule(sc, rel_path) else {
        msg := try a.Fmt("no path rule in scope.txt matches `{p}`", (p: rel_path))
        return FilterResult.RunnerErr(msg: msg)
    }
    if prule.milestone == "-" {
        r := try a.Fmt("path {p} (-)", (p: prule.prefix))
        return FilterResult.Skip(reason: r)
    }
    if pm := ParseMilestoneNum(prule.milestone) {
        if pm > milestone_num {
            r := try a.Fmt("path {p} ({m})", (p: prule.prefix, m: prule.milestone))
            return FilterResult.Skip(reason: r)
        }
    }

    for i in 0..fm.features.Len() {
        fname := fm.features[i]
        frule := LookupFeatureRule(sc, fname) else {
            msg := try a.Fmt("unknown feature `{f}` not listed in scope.txt", (f: fname))
            return FilterResult.RunnerErr(msg: msg)
        }
        if frule.milestone == "-" || frule.status == "not 1.0" {
            r := try a.Fmt("feature {f} ({m})", (f: fname, m: frule.milestone))
            return FilterResult.Skip(reason: r)
        }
        if fm_num := ParseMilestoneNum(frule.milestone) {
            if fm_num > milestone_num {
                r := try a.Fmt("feature {f} ({m})", (f: fname, m: frule.milestone))
                return FilterResult.Skip(reason: r)
            }
        }
        if frule.status == "flag" && (!proposals || (enabled_proposals.Len() > 0 && !ListHasStr(enabled_proposals, fname))) {
            r := try a.Fmt("flag {f}", (f: fname))
            return FilterResult.Skip(reason: r)
        }
    }

    for i in 0..fm.locales.Len() {
        loc := fm.locales[i]
        if !IsLocaleSupported(loc, milestone_num) {
            r := try a.Fmt("locale {l}", (l: loc))
            return FilterResult.Skip(reason: r)
        }
    }

    return FilterResult.Run
}

/// Evaluates whether `rel_path` with parsed `fm` runs or skips at `milestone_num`.
export EvaluateScope(a: &Arena, sc: &ScopeTable, milestone_num: int, proposals: bool, rel_path: str, fm: &Frontmatter): OutOfMemory!FilterResult from a {
    empty: [0]str = []
    return try EvaluateScopeWithProposals(a, sc, milestone_num, proposals, empty[..], rel_path, fm)
}
