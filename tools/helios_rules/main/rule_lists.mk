// Why: Parsers and validators for `fuzz-only.txt` and `tests/proofs/cache.txt` rule authorization lists.
// What: `RuleListed`, `RuleProvedEntry`, `RuleListLines`, `RuleFuzzOnly`, `RuleProvedEntries`, `RuleProved`, `RuleCheckListedEntries`, `RuleCheckListed`, and `RuleListedIn`.
// How: Ensures every rule in `ir.rules` is either explicitly justified in `fuzz-only.txt` or backed by a `proved` cache line matching both rule hash and meanings hash.

// Parses the fuzz-only list (`engine/jit/data/helios/fuzz-only.txt`) and the proof
// cache (`tests/proofs/cache.txt`). Both skip blank lines and `#` comments:
//
//   fuzz-only.txt:  <rule name> | <reason>
//   cache.txt:      <rule-hash> | <meanings-hash> | <z3-version> | <result> | <date>
//
// Every rule must have either a fuzz-only entry or a `proved` cache entry matching its `RuleHash` and `RuleMeaningsHash`.

/// One fuzz-only line.
struct RuleListed {
    name: str
    reason: str
    line: u32
}

/// The lines of `src` that carry data, each with its 1-based line number, split at `|` into trimmed fields; a line
/// with a number of fields other than `n` or an empty field is refused.
RuleListLines(a: &Arena, src: str into a, n: int): RuleFailure!List[(line: u32, fields: []str)] from a {
    var out := List[(line: u32, fields: []str)].New(a)
    var line: u32 = 0
    for raw in src.Lines() {
        line += 1
        t := raw.Trim()
        if t.Len() == 0 || t.StartsWith("#") {
            continue
        }
        var parts := List[str].New(a)
        for f in t.Split("|") {
            ft := f.Trim()
            if ft.Len() == 0 {
                fail RuleError(line: line, code: RuleErrorCode.BadList)
            }
            try parts.Push(ft)
        }
        if parts.Len() != n {
            fail RuleError(line: line, code: RuleErrorCode.BadList)
        }
        try out.Push((line: line, fields: parts.Done()[..]))
    }
    return out
}

/// The fuzz-only list `src`: one rule name and its reason per line; a name listed twice is refused.
RuleFuzzOnly(a: &Arena, src: str into a): RuleFailure!List[RuleListed] from a {
    lines := try RuleListLines(a, src, 2)
    var out := List[RuleListed].New(a)
    for l in &lines {
        for e in &out {
            if e.name == l.fields[0] {
                fail RuleError(line: l.line, code: RuleErrorCode.BadList)
            }
        }
        try out.Push(RuleListed(name: l.fields[0], reason: l.fields[1], line: l.line))
    }
    return out
}

/// One `proved` proof-cache entry (`rule-hash` + `meanings-hash`).
struct RuleProvedEntry {
    rule_hash: str
    meanings_hash: str
}

/// The `proved` lines of proof cache `src` with both `rule-hash` and `meanings-hash`.
RuleProvedEntries(a: &Arena, src: str into a): RuleFailure!List[RuleProvedEntry] from a {
    lines := try RuleListLines(a, src, 5)
    var out := List[RuleProvedEntry].New(a)
    for l in &lines {
        if l.fields[3] == "proved" {
            try out.Push(RuleProvedEntry(rule_hash: l.fields[0], meanings_hash: l.fields[1]))
        }
    }
    return out
}

/// The rule hashes of the proof cache `src`'s `proved` lines.
RuleProved(a: &Arena, src: str into a): RuleFailure!List[str] from a {
    lines := try RuleListLines(a, src, 5)
    var out := List[str].New(a)
    for l in &lines {
        if l.fields[3] == "proved" {
            try out.Push(l.fields[0])
        }
    }
    return out
}

/// Verifies every rule of `f` has a fuzz-only line or a `proved` cache line
/// whose `rule-hash` AND `meanings-hash` match the rule; every fuzz-only line names a rule of `f`.
RuleCheckListedEntries(a: &Arena, f: &RuleFile, fuzz: []RuleListed, proved: []RuleProvedEntry): RuleFailure!void {
    for r in &f.rules {
        if RuleListedIn(f.Name(r.name), fuzz) {
            continue
        }
        h := try RuleHash(a, f, r)
        mh := (try RuleMeaningsHash(a, f, r)) else {
            fail RuleError(line: r.line, code: RuleErrorCode.Unlisted)
        }
        var found := false
        for p in proved {
            if p.rule_hash == h && p.meanings_hash == mh {
                found = true
                break
            }
        }
        if !found {
            fail RuleError(line: r.line, code: RuleErrorCode.Unlisted)
        }
    }
    for e in fuzz {
        var named := false
        for r in &f.rules {
            if f.Name(r.name) == e.name {
                named = true
                break
            }
        }
        if !named {
            fail RuleError(line: e.line, code: RuleErrorCode.Stale)
        }
    }
}

/// Verifies every rule of `f` by rule hash only (for unit tests with synthetic rule hashes).
RuleCheckListed(a: &Arena, f: &RuleFile, fuzz: []RuleListed, proved: []str): RuleFailure!void {
    for r in &f.rules {
        if RuleListedIn(f.Name(r.name), fuzz) {
            continue
        }
        h := try RuleHash(a, f, r)
        var found := false
        for p in proved {
            if p == h {
                found = true
                break
            }
        }
        if !found {
            fail RuleError(line: r.line, code: RuleErrorCode.Unlisted)
        }
    }
    for e in fuzz {
        var named := false
        for r in &f.rules {
            if f.Name(r.name) == e.name {
                named = true
                break
            }
        }
        if !named {
            fail RuleError(line: e.line, code: RuleErrorCode.Stale)
        }
    }
}

// True when `name` has a fuzz-only line.
RuleListedIn(name: str, fuzz: []RuleListed): bool {
    for e in fuzz {
        if e.name == name {
            return true
        }
    }
    return false
}
