// Why: verifies that parallel nursery scavenge claiming copies each live cell exactly once under all interleavings, while catching non-atomic two-step claims.
// What: protocol simulation tests for `halo.Claim` across 10^4 seeded runs and exhaustive depth-12 exploration (with/without `scavenge-delay`), plus a negative `LiteralClaim` witness.
// How: models three scavenger tasks racing on two nursery cells through `SimSync` and `sched`.

test "L2-08 NU5: the scavenge claim passes 10^4 seeds and every interleaving to depth 12, with and without scavenge-delay" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewScavengeRace(0, false)
    swept := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(swept.Passed())
    ex := try Explore(mut race, ExhaustiveDepth, mut trace)
    Assert(ex.outcome.Passed() && ex.runs > 1)
    // scavenge-delay: the winner waits three steps between the claim and the index store; the others spin meanwhile.
    var delayed := NewScavengeRace(3, false)
    swept2 := try Sweep(mut delayed, 1, 10_000, mut trace)
    Assert(swept2.Passed())
    ex2 := try Explore(mut delayed, ExhaustiveDepth, mut trace)
    Assert(ex2.outcome.Passed() && ex2.runs > 1)
}

test "L2-08 NU5: the simulation finds 02 NU5's literal sequence copying a cell twice, and the seed replays" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewScavengeRace(0, true)
    found := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(found.verdict == Verdict.Failed && found.code == 1)
    again := try Run(mut race, found.seed, mut trace)
    Assert(again.verdict == Verdict.Failed && again.steps == found.steps)
}
