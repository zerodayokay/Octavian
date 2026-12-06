// Why: Validates `G2`, `G3`, `G6`, and `G9` gate-log records emitted by CI runs (`oct_ci gates`).
// What: `G2Configs`, `L6G2Configs`, `G2Corpora`, `G3Verifiers`, `G9Targets`, `G6T1Configs`, `G6T2Configs`, `ParseGateLog`, `CheckG2`, `CheckG3`, `CheckG9`, `CheckG6`, `CheckGateLogFor`, `CheckGateLogWithG6`, `CheckGateLog`, and `RunGatesLog`.
// How: Parses pipe-delimited `diff`, `verifier`, `fuzz`, and `cagetest` records and verifies required configurations, corpora, non-zero verifier counters, fuzz durations, and zero findings.

import std.fs

/// G2's configurations: each runs against `ray-fallback`, the baseline: Ray, the shipping
/// policy, and Ray's four dispatch shapes. Later milestones extend the active set.
const G2Configs: [6]str = ["ray", "default", "ray-match", "ray-t4", "ray-t4p", "ray-t6"]

/// Extended G2 configurations adding `lockdown` from L6 onward.
const L6G2Configs: [7]str = ["ray", "default", "ray-match", "ray-t4", "ray-t4p", "ray-t6", "lockdown"]

/// Returns the G2 configuration list active at `milestone`.
G2ConfigsFor(a: &Arena, milestone: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    num := ParseMilestoneNum(milestone) else { 0 }
    if num >= 6 {
        for c in L6G2Configs {
            try out.Push(c)
        }
    } else {
        for c in G2Configs {
            try out.Push(c)
        }
    }
    return out
}

/// G2's corpora: T1 runs the first two, `diff-tests` and `diff-gen`; T2 runs all three.
const G2Corpora: [3]str = ["diff-tests", "diff-gen", "diff-test262"]

/// G3's verifiers: the bytecode verifier and the heap verifier.
const G3Verifiers: [2]str = ["bytecode", "heap"]

/// G9's untrusted-input fuzz targets.
const G9Targets: [1]str = ["bytecode"]

/// G6's Cage test configurations in T1 (smoke) and T2 (full configuration matrix).
const G6T1Configs: [4]str = ["default", "ray", "ray-fallback", "lockdown"]
const G6T2Configs: [9]str = ["default", "ray", "ray-fallback", "lockdown", "flags-on", "ray-match", "ray-t4", "ray-t4p", "ray-t6"]

/// Returns the required G6 configuration list for `tier` (`T1` or `T2`).
G6ConfigsFor(a: &Arena, tier: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    if tier == "T1" {
        for c in G6T1Configs {
            try out.Push(c)
        }
    } else if tier == "T2" {
        for c in G6T2Configs {
            try out.Push(c)
        }
    }
    return out
}

/// The seconds each fuzz target runs in `tier` (17 6.3): T1 replays the corpus, T2 runs 10 minutes, T3 2 hours.
FuzzSecondsFor(tier: str): ?int {
    return match tier {
        "T1" { some(0) }
        "T2" { some(600) }
        "T3" { some(7200) }
        _ { none }
    }
}

// The log's records, or a finding per malformed line.
// One record is its columns, the first naming its kind.
ParseGateLog(a: &Arena into findings, log: str, findings: mut List[CiFinding]): OutOfMemory!List[List[str]] from a {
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
            _ { 0 }
        }
        if cols.Len() != want {
            try AddCiFinding(a, findings, "gates", try a.Fmt("malformed gate log line: {l}", (l: line)))
            continue
        }
        try out.Push(cols)
    }
    return out
}

// A count column, or -1 when it is not a decimal.
CountOf(s: str): int {
    return ParseDecInt(s) else { -1 }
}

/// G2 (07 G2; 17 4.1): every configuration in `configs` ran every corpus of `tier` against `ray-fallback`, and none mismatched.
CheckG2Configs(a: &Arena into findings, recs: []List[str], tier: str, configs: []str, findings: mut List[CiFinding]): OutOfMemory!void {
    n := if tier == "T1" { 2 } else { G2Corpora.Len() }
    for ci in 0..n {
        corpus := G2Corpora[ci]
        for config in configs {
            var seen := false
            for ri in 0..recs.Len() {
                r := recs[ri].Items()
                if r[0] != "diff" || r[1] != corpus || r[2] != config {
                    continue
                }
                seen = true
                agree := CountOf(r[3])
                mismatch := CountOf(r[4])
                if agree < 0 || mismatch < 0 || CountOf(r[5]) < 0 {
                    try AddCiFinding(a, findings, "G2", try a.Fmt("{c} on {k}: bad counts", (c: config, k: corpus)))
                } else if mismatch > 0 {
                    try AddCiFinding(a, findings, "G2", try a.Fmt("{c} on {k}: {m} mismatch(es) with ray-fallback", (c: config, k: corpus, m: mismatch)))
                } else if agree == 0 {
                    try AddCiFinding(a, findings, "G2", try a.Fmt("{c} on {k}: no program agreed (empty run)", (c: config, k: corpus)))
                }
            }
            if !seen {
                try AddCiFinding(a, findings, "G2", try a.Fmt("configuration {c} skipped on corpus {k}", (c: config, k: corpus)))
            }
        }
    }
}

/// G2 (07 G2; 17 4.1): every L1 configuration ran every corpus of `tier` against `ray-fallback`, and none mismatched.
CheckG2(a: &Arena into findings, recs: []List[str], tier: str, findings: mut List[CiFinding]): OutOfMemory!void {
    try CheckG2Configs(a, recs, tier, G2Configs[..], findings)
}

/// G3 (07 G3; 14 G3): each L1 verifier's enabled-check counter is above 0 in the run.
CheckG3(a: &Arena into findings, recs: []List[str], findings: mut List[CiFinding]): OutOfMemory!void {
    for v in G3Verifiers {
        var count := -1
        for ri in 0..recs.Len() {
            r := recs[ri].Items()
            if r[0] == "verifier" && r[1] == v {
                count = CountOf(r[2])
            }
        }
        if count < 0 {
            try AddCiFinding(a, findings, "G3", try a.Fmt("verifier {v}: no enabled-check counter in the log", (v: v)))
        } else if count == 0 {
            try AddCiFinding(a, findings, "G3", try a.Fmt("verifier {v}: enabled-check counter reads 0", (v: v)))
        }
    }
}

/// G9 (07 G9, SX19, SX20; 17 6.3): each L1 untrusted input's fuzz target ran in `tier` for at least the tier's
/// duration, with the heap verifier on (SX20), and found nothing.
CheckG9(a: &Arena into findings, recs: []List[str], tier: str, findings: mut List[CiFinding]): OutOfMemory!void {
    need := FuzzSecondsFor(tier) else {
        try AddCiFinding(a, findings, "G9", try a.Fmt("unknown tier '{t}'", (t: tier)))
        return
    }
    for t in G9Targets {
        var seen := false
        for ri in 0..recs.Len() {
            r := recs[ri].Items()
            if r[0] != "fuzz" || r[1] != t || r[2] != tier {
                continue
            }
            seen = true
            secs := CountOf(r[3])
            found := CountOf(r[4])
            if secs < need {
                try AddCiFinding(a, findings, "G9", try a.Fmt("target {t} ran {s} s in {tr}, needs {n} s", (t: t, s: secs, tr: tier, n: need)))
            }
            if found != 0 {
                try AddCiFinding(a, findings, "G9", try a.Fmt("target {t}: {f} finding(s)", (t: t, f: found)))
            }
            if r[5] != "on" {
                try AddCiFinding(a, findings, "G9", try a.Fmt("target {t}: heap verifier not on (SX20)", (t: t)))
            }
        }
        if !seen {
            try AddCiFinding(a, findings, "G9", try a.Fmt("target {t} missing from the {tr} fuzz runs", (t: t, tr: tier)))
        }
    }
}

/// G6: every configuration in `configs` ran all 7 Cage classes K1..K7 in `tier` with 0 findings.
CheckG6(a: &Arena into findings, recs: []List[str], tier: str, configs: []str, findings: mut List[CiFinding]): OutOfMemory!void {
    if configs.Len() == 0 {
        try AddCiFinding(a, findings, "G6", try a.Fmt("unknown tier '{t}' for G6", (t: tier)))
        return
    }
    for cfg in configs {
        var seen := false
        for ri in 0..recs.Len() {
            r := recs[ri].Items()
            if r[0] != "cagetest" || r[1] != tier || r[2] != cfg {
                continue
            }
            seen = true
            classes := CountOf(r[3])
            bad := CountOf(r[4])
            if classes < 0 || bad < 0 {
                try AddCiFinding(a, findings, "G6", try a.Fmt("{c} in {t}: bad counts", (c: cfg, t: tier)))
            } else if bad > 0 {
                try AddCiFinding(a, findings, "G6", try a.Fmt("{c} in {t}: {b} cage finding(s)", (c: cfg, t: tier, b: bad)))
            } else if classes < 7 {
                try AddCiFinding(a, findings, "G6", try a.Fmt("{c} in {t}: ran {k}/7 K-classes", (c: cfg, t: tier, k: classes)))
            }
        }
        if !seen {
            try AddCiFinding(a, findings, "G6", try a.Fmt("configuration {c} missing from {t} cagetest runs", (c: cfg, t: tier)))
        }
    }
}

/// G2, G3 and G9 over one gate log of `tier` at `milestone`.
CheckGateLogFor(a: &Arena, log: str, tier: str, milestone: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    recs := try ParseGateLog(a, log, mut findings)
    cfgs := try G2ConfigsFor(a, milestone)
    try CheckG2Configs(a, recs.Items(), tier, cfgs.Items(), mut findings)
    try CheckG3(a, recs.Items(), mut findings)
    try CheckG9(a, recs.Items(), tier, mut findings)
    return findings
}

/// G2, G3, G9, and (from L3 onward) G6 over one gate log of `tier` at `milestone`.
CheckGateLogWithG6(a: &Arena, log: str, tier: str, milestone: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    recs := try ParseGateLog(a, log, mut findings)
    cfgs := try G2ConfigsFor(a, milestone)
    try CheckG2Configs(a, recs.Items(), tier, cfgs.Items(), mut findings)
    try CheckG3(a, recs.Items(), mut findings)
    try CheckG9(a, recs.Items(), tier, mut findings)
    if (ParseMilestoneNum(milestone) else { 0 }) >= 3 && (tier == "T1" || tier == "T2") {
        g6_cfgs := try G6ConfigsFor(a, tier)
        try CheckG6(a, recs.Items(), tier, g6_cfgs.Items(), mut findings)
    }
    return findings
}

/// G2, G3 and G9 over one gate log of `tier` (L1 baseline).
CheckGateLog(a: &Arena, log: str, tier: str): OutOfMemory!List[CiFinding] from a {
    return try CheckGateLogFor(a, log, tier, "L1")
}

/// `oct_ci gates --log <file> [--tier T1|T2|T3] [--milestone L<n>] [--g6]`: checks one gate log; false on any finding.
RunGatesLog(sys: &System, args: []str): OutOfMemory!bool {
    var log_path := ""
    var tier := "T1"
    var milestone := "L1"
    var check_g6 := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--g6" {
            check_g6 = true
            i += 1
        } else if i + 1 < args.Len() {
            if arg == "--log" {
                log_path = args[i + 1]
            } else if arg == "--tier" {
                tier = args[i + 1]
            } else if arg == "--milestone" {
                milestone = args[i + 1]
            } else {
                break
            }
            i += 2
        } else {
            break
        }
    }
    if i != args.Len() || log_path.Len() == 0 {
        sys.PrintErr("usage: oct_ci gates --log <file> [--tier T1|T2|T3] [--milestone L<n>] [--g6]\n") else {}
        return false
    }
    if check_g6 && (ParseMilestoneNum(milestone) else { 0 }) < 3 {
        milestone = "L3"
    }
    label := if check_g6 || (ParseMilestoneNum(milestone) else { 0 }) >= 3 { "G2, G3, G6, G9" } else { "L1 gates G2, G3, G9" }
    sys.Print("[ci] {lbl} ({t}) over {p} ... ", (lbl: label, t: tier, p: log_path)) else {}
    text := fs.ReadText(sys.arena, sys.io, log_path) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [gates] cannot read {p}\n", (p: log_path)) else {}
        return false
    }
    findings := if check_g6 || (ParseMilestoneNum(milestone) else { 0 }) >= 3 {
        try CheckGateLogWithG6(sys.arena, text, tier, milestone)
    } else {
        try CheckGateLog(sys.arena, text, tier)
    }
    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}
