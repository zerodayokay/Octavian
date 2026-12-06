// Why: Verifies cross-engine voting verdicts (`Agree`, `OctMismatch`, `PeerSplit`, `NoVerdict`) and 1-ulp `NormMarker` math comparison.
// What: `Obs`, `Four`, and three `test` blocks covering `CastVote`, `OutputsAgree`, and `MathAgree`.
// How: Exercises abnormal peer/Octavian exits, constructor-only error comparisons, and floating-point IEEE-754 adjacency around `0.3` and `-0`.

import diff

// Obs is a run that ended as exit, printed out and threw name.
Obs(exit: diff.Exit, out: str, name: str): diff.Observation from out, name {
    code := if exit == diff.Exit.Normal { 0 } else { 1 }
    return diff.Observation(exit: exit, code: code, output: out.AsBytes(), error_name: name.AsBytes(), error_message: b"msg", hash: b"")
}

// Four is Octavian's run then three peers' runs.
Four(octavian: diff.Observation, p1: diff.Observation, p2: diff.Observation, p3: diff.Observation): [4]EngineRun from octavian, p1, p2, p3 {
    return [EngineRun(engine: "octavian", run: octavian), EngineRun(engine: "p1", run: p1), EngineRun(engine: "p2", run: p2), EngineRun(engine: "p3", run: p3)]
}

test "17 5.2's table: agree, octavian-mismatch, peer-split" (sys: &System) {
    ok := Obs(diff.Exit.Normal, "1\n2\n", "")
    other := Obs(diff.Exit.Normal, "1\n3\n", "")
    Assert(CastVote(Four(ok, ok, ok, ok)[..]) == Vote.Agree)
    Assert(CastVote(Four(other, ok, ok, ok)[..]) == Vote.OctMismatch)
    // The peers split: whatever Octavian does, the program goes to review.
    Assert(CastVote(Four(ok, ok, other, ok)[..]) == Vote.PeerSplit)
    Assert(CastVote(Four(other, ok, other, ok)[..]) == Vote.PeerSplit)
    // Errors are compared by constructor name only, never by message.
    te := Obs(diff.Exit.Uncaught, "", "TypeError")
    var te2 := te
    te2.error_message = b"another message"
    re := Obs(diff.Exit.Uncaught, "", "RangeError")
    Assert(CastVote(Four(te, te2, te2, te2)[..]) == Vote.Agree)
    Assert(CastVote(Four(re, te2, te2, te2)[..]) == Vote.OctMismatch)
    Assert(CastVote(Four(ok, te2, te2, te2)[..]) == Vote.OctMismatch)
    Assert(VoteName(Vote.OctMismatch) == "octavian-mismatch" && VoteName(Vote.PeerSplit) == "peer-split")
}

test "a peer at a limit, crashed, unstarted or out of stack gives no verdict, nor does no peer" (sys: &System) {
    ok := Obs(diff.Exit.Normal, "1\n", "")
    Assert(CastVote([EngineRun(engine: "octavian", run: ok)][..]) == Vote.NoVerdict)
    stack := Obs(diff.Exit.Uncaught, "", "RangeError")
    var deep := stack
    deep.error_message = b"Maximum call stack size exceeded"
    for bad in [Obs(diff.Exit.Timeout, "", ""), Obs(diff.Exit.Memory, "", ""), Obs(diff.Exit.Crash, "", ""), Obs(diff.Exit.NoStart, "", ""), deep] {
        Assert(CastVote(Four(ok, ok, bad, ok)[..]) == Vote.NoVerdict)
    }
    // Octavian at its limit against agreeing peers: no verdict either.
    Assert(CastVote(Four(Obs(diff.Exit.Timeout, "", ""), ok, ok, ok)[..]) == Vote.NoVerdict)
    // Octavian that did not start, e.g. a misnamed bin: no verdict.
    Assert(CastVote(Four(Obs(diff.Exit.NoStart, "", ""), ok, ok, ok)[..]) == Vote.NoVerdict)
    // A Octavian crash against agreeing peers is a mismatch to file.
    Assert(CastVote(Four(Obs(diff.Exit.Crash, "", ""), ok, ok, ok)[..]) == Vote.OctMismatch)
}

test "normalize(\"math\") lines agree to 1 ulp, and nothing else is loosened" (sys: &System) {
    // 0.1 + 0.2 and its neighbours: 0.30000000000000004 is 1 ulp above 0.3.
    Assert(MathAgree(b"0.3", b"0.30000000000000004"))
    Assert(!MathAgree(b"0.3", b"0.3000000000000001"))
    Assert(MathAgree(b"-0", b"0") && MathAgree(b"5e-324", b"0") && !MathAgree(b"5e-324", b"-5e-324"))
    Assert(MathAgree(b"NaN", b"NaN") && !MathAgree(b"NaN", b"0") && MathAgree(b"Infinity", b"Infinity"))
    Assert(!MathAgree(b"Infinity", b"1.7976931348623157e+308") && !MathAgree(b"x", b"1"))
    m := NormMarker
    a := sys.arena
    x := a.Fmt("a\n{m}0.3\nb\n", (m)).Must()
    y := a.Fmt("a\n{m}0.30000000000000004\nb\n", (m)).Must()
    z := a.Fmt("a\n{m}0.31\nb\n", (m)).Must()
    Assert(OutputsAgree(x.AsBytes(), y.AsBytes()) && !OutputsAgree(x.AsBytes(), z.AsBytes()))
    // A plain line 1 ulp apart is compared exactly.
    Assert(!OutputsAgree(b"0.3\n", b"0.30000000000000004\n"))
    Assert(!OutputsAgree(b"a\nb\n", b"a\n") && OutputsAgree(b"a\nb\n", b"a\nb\n"))
    ok := Obs(diff.Exit.Normal, x, "")
    near := Obs(diff.Exit.Normal, y, "")
    Assert(CastVote(Four(ok, near, near, ok)[..]) == Vote.Agree)
}
