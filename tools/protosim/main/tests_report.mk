// Why: Tests `BuildReport`, `ReportStatus`, `ParseArgs`, and `TraceText` for `oct_protosim`.
// What: Test helpers (`Pass`, `SimOf`, `ModelOf`) and six `test` blocks.
// How: Verifies complete pass reports, missing simulation/model detection at milestone boundaries, failing rows, and CLI flag defaults.

import models
import oct_heap.verify

const Pass: verify.Outcome = verify.Outcome(verdict: verify.Verdict.Pass, code: 0, steps: 4, seed: 0)

SimOf(protocol: str, verdict: verify.Verdict, seeds: u64): models.SimRow from protocol {
    o := verify.Outcome(verdict: verdict, code: 0, steps: 4, seed: seeds)
    return models.SimRow(protocol: protocol, outcome: o, seeds: seeds, nanos: 1, explored: Pass, runs: 6)
}

ModelOf(protocol: str): ModelRow from protocol {
    return ModelRow(protocol: protocol, checker: Checker.Genmc, file: "planted.c", due: 3)
}

test "VT18: the report lists each protocol with its seed count and model, and passes when each has both" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    due: [2]Due = [Due(protocol: "planted A", milestone: 3), Due(protocol: "planted B", milestone: 3)]
    sims: [2]models.SimRow = [SimOf("planted A", verify.Verdict.Pass, 1_000_000), SimOf("planted B", verify.Verdict.Pass, 1_000_000)]
    rows: [2]ModelRow = [ModelOf("planted A"), ModelOf("planted B")]
    outcomes: [2]Outcome = [Outcome.Pass, Outcome.Pass]
    lines := try BuildReport(&a, &due, 3, &sims, &rows, &outcomes)
    Assert(lines.Len() == 2 && ReportStatus(lines.Items()) == 0)
    first := lines.Items()[0]
    Assert(first.protocol == "planted A" && first.status == LineStatus.Ok)
    Assert(sims[first.sim].seeds == 1_000_000 && outcomes[first.model] == Outcome.Pass)
}

test "VT18: the report fails a planted protocol due by the milestone with no entry, and one with half of one" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    due: [4]Due = [
        Due(protocol: "planted A", milestone: 3),
        Due(protocol: "planted none", milestone: 3),
        Due(protocol: "planted sim only", milestone: 3),
        Due(protocol: "planted later", milestone: 6),
    ]
    sims: [2]models.SimRow = [SimOf("planted A", verify.Verdict.Pass, 10_000), SimOf("planted sim only", verify.Verdict.Pass, 10_000)]
    rows: [2]ModelRow = [ModelOf("planted A"), ModelOf("planted extra")]
    outcomes: [2]Outcome = [Outcome.Pass, Outcome.Pass]
    lines := try BuildReport(&a, &due, 3, &sims, &rows, &outcomes)
    // A, none, sim only, then the modelled protocol no due row names; "planted later" has no entry and is not due.
    Assert(lines.Len() == 4 && ReportStatus(lines.Items()) == 1)
    Assert(lines.Items()[0].status == LineStatus.Ok)
    Assert(lines.Items()[1].protocol == "planted none" && lines.Items()[1].status == LineStatus.NoEntry)
    Assert(lines.Items()[2].status == LineStatus.NoModel && lines.Items()[3].protocol == "planted extra")
    Assert(lines.Items()[3].status == LineStatus.Ok)
    // At the milestone "planted later" is due by, its missing entry fails too.
    at6 := try BuildReport(&a, &due, 6, &sims, &rows, &outcomes)
    Assert(at6.Len() == 5 && at6.Items()[3].status == LineStatus.NoEntry)
    // Only the protocol's entry missing fails the report: the same tables without the bad rows pass.
    Assert(ReportStatus(lines.Items()[0..1]) == 0)
}

test "VT18: a failing simulation or a failing model fails its line" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    due: [2]Due = [Due(protocol: "planted A", milestone: 3), Due(protocol: "planted B", milestone: 3)]
    sims: [2]models.SimRow = [SimOf("planted A", verify.Verdict.Failed, 17), SimOf("planted B", verify.Verdict.Pass, 10_000)]
    rows: [2]ModelRow = [ModelOf("planted A"), ModelOf("planted B")]
    outcomes: [2]Outcome = [Outcome.Pass, Outcome.Error]
    lines := try BuildReport(&a, &due, 3, &sims, &rows, &outcomes)
    Assert(lines.Items()[0].status == LineStatus.Failed && sims[lines.Items()[0].sim].seeds == 17)
    Assert(lines.Items()[1].status == LineStatus.Failed && ReportStatus(lines.Items()) == 1)
}

test "VT18: every registered simulation is named as the due table names its protocol" {
    for name in models.Registered {
        var found := false
        for d in DueProtocols {
            found = found || d.protocol == name
        }
        Assert(found)
    }
}

test "the command line: defaults per command, tiers, replay's required flags, and usage errors" {
    sim := ["oct_protosim", "sim"]
    s := ParseArgs(&sim) else {
        Assert(false)
        return
    }
    Assert(s.command == Command.Sim && s.cfg.seeds == models.T1Seeds && s.cfg.depth == verify.ExhaustiveDepth && !s.cfg.replay)
    report := ["oct_protosim", "report", "--milestone", "L6", "--tier", "t1"]
    r := ParseArgs(&report) else {
        Assert(false)
        return
    }
    Assert(r.command == Command.Report && r.milestone == 6 && r.cfg.seeds == models.T1Seeds)
    t2 := ["oct_protosim", "report"]
    d := ParseArgs(&t2) else {
        Assert(false)
        return
    }
    Assert(d.cfg.seeds == models.T2Seeds && d.milestone == 8)
    no_work := ["oct_protosim", "sim", "--seeds", "0", "--depth", "0"]
    Assert(!ParseArgs(&no_work).IsSome())
    for entry in &DueProtocols {
        Assert(models.RegisteredIndex(entry.protocol).IsSome())
    }
    replay := ["oct_protosim", "replay", "--protocol", models.Registered[0], "--seed", "42"]
    p := ParseArgs(&replay) else {
        Assert(false)
        return
    }
    Assert(p.command == Command.Replay && p.cfg.replay && p.cfg.first == 42 && p.protocol == models.Registered[0])
    no_seed := ["oct_protosim", "replay", "--protocol", models.Registered[0]]
    unknown := ["oct_protosim", "sim", "--protocol", "no such"]
    bad_tier := ["oct_protosim", "sim", "--tier", "t3"]
    deep := ["oct_protosim", "sim", "--depth", "21"]
    negative := ["oct_protosim", "sim", "--seeds", "-1"]
    dangling := ["oct_protosim", "sim", "--seeds"]
    wrong := ["oct_protosim", "models", "--seeds", "5"]
    Assert(!ParseArgs(&no_seed).IsSome() && !ParseArgs(&unknown).IsSome() && !ParseArgs(&bad_tier).IsSome())
    Assert(!ParseArgs(&deep).IsSome() && !ParseArgs(&negative).IsSome() && !ParseArgs(&dangling).IsSome())
    empty_report := ["oct_protosim", "report", "--seeds", "0"]
    Assert(!ParseArgs(&wrong).IsSome() && !ParseArgs(&empty_report).IsSome())
}

test "a replay's interleaving prints one task per step" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    steps: [4]u8 = [0, 1, 12, 63]
    Assert((try TraceText(&a, &steps)) == "0 1 12 63" && (try TraceText(&a, steps[0..0])) == "")
}
