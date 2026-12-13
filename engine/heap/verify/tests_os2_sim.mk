// Why: verifies that old-space cycle phase transitions and marking helpers synchronize without late marks after the final pause.
// What: protocol simulation tests for `halo.CyclePhases` across 10^4 seeds and exhaustive depth-12 search, plus a negative racy-helper test.
// How: models one collector task and two helper tasks stepping through `SimSync` and `sched`.

test "L2-05 OS2: the cycle's phases with two marking helpers pass 10^4 seeds and every interleaving to depth 12" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewPhaseRace(false)
    swept := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(swept.Passed())
    ex := try Explore(mut race, ExhaustiveDepth, mut trace)
    Assert(ex.outcome.Passed() && ex.runs > 1)
}

test "L2-05 OS2: the simulation finds helpers that read the phase before announcing themselves" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewPhaseRace(true)
    found := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(found.verdict == Verdict.Failed && found.code == 1)
    // The failing seed replays to the same outcome (HV3).
    again := try Run(mut race, found.seed, mut trace)
    Assert(again.verdict == Verdict.Failed && again.steps == found.steps)
}
