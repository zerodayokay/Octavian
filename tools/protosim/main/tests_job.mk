// Why: Tests `models.txt` parsing, due-protocol missing checks, milestone parsing, and TLC/GenMC outcome classification.
// What: Fixture strings and four `test` blocks covering `ParseModels`, `Missing`, `TlcOutcome`, `GenmcOutcome`, `JobStatus`, and `VersionField`.
// How: Plants failing GenMC/TLC outputs and missing protocol rows to verify failure detection at the target milestone.

const GoodTable: str = "# a comment\n\nOS2 phases | tlc | OS2Phases.tla | L3\nNU5 claim | genmc | nu5_claim.c | L3\nBR1 BR3 buffers | genmc | satb_buffers.c | L3\nO5 hash CAS | genmc | o5_hash_cas.c | L3\nT13 S17 order | genmc | t13_s17_order.c | L3\n"

// A planted failing model's run: GenMC's report of an assertion violated (the lost update of a racy counter).
const PlantedGenmcFailure: str = "Error: Safety violation!\nEvent (2, 3) in graph:\nAssertion violation: counter == 2\nNumber of complete executions explored: 3\n"

const GenmcClean: str = "No errors were detected.\nNumber of complete executions explored: 6\nTotal wall-clock time: 0.01s\n"

const TlcClean: str = "TLC2 Version 2.19\nModel checking completed. No error has been found.\n"

const TlcViolation: str = "Error: Invariant MarkingExactlyInMark is violated.\n"

test "the job passes clean runs and fails a planted failing model, a violation, and a checker that did not run" {
    Assert(GenmcOutcome(0, GenmcClean) == Outcome.Pass && TlcOutcome(0, TlcClean) == Outcome.Pass)
    Assert(GenmcOutcome(42, PlantedGenmcFailure) == Outcome.Fail)
    Assert(GenmcOutcome(0, "No errors were detected.") == Outcome.Error)
    Assert(GenmcOutcome(1, GenmcClean) == Outcome.Error)
    Assert(GenmcOutcome(42, "Error: Safety violation!") == Outcome.Fail)
    Assert(GenmcVersionMatches("  GenMC v0.20.0 (commit #unknown)\n", "0.20.0"))
    Assert(!GenmcVersionMatches("GenMC v0.20.10 (commit #unknown)", "0.20.1"))
    Assert(!GenmcVersionMatches("wrong tool GenMC v0.20.0 (commit #unknown)", "0.20.0"))
    Assert(TlcOutcome(12, TlcViolation) == Outcome.Fail)
    Assert(GenmcOutcome(127, "") == Outcome.Error && TlcOutcome(1, "java: command not found") == Outcome.Error)
    pass: [2]Outcome = [Outcome.Pass, Outcome.Pass]
    planted: [2]Outcome = [Outcome.Pass, GenmcOutcome(42, PlantedGenmcFailure)]
    errored: [1]Outcome = [Outcome.Error]
    Assert(JobStatus(&pass, 0) == 0)
    Assert(JobStatus(&planted, 0) == 1)
    Assert(JobStatus(&errored, 0) == 1)
}

test "the job fails a protocol due by the milestone with no model, and not one due later" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    full := ParseModels(&a, GoodTable).Must()
    Assert(full.Len() == 5 && full.Items()[0].checker == Checker.Tlc && full.Items()[0].due == 3)
    Assert(Missing(&a, full.Items(), &DueProtocols, 3).Must().Len() == 0)
    // Drop one required row: the job reports it missing and fails even when remaining models pass.
    short := ParseModels(&a, "OS2 phases | tlc | OS2Phases.tla | L3\n").Must()
    missing := Missing(&a, short.Items(), &DueProtocols, 3).Must()
    Assert(missing.Len() == 4 && DueProtocols[missing.Items()[0]].protocol == "NU5 claim")
    pass: [1]Outcome = [Outcome.Pass]
    Assert(JobStatus(&pass, missing.Len()) == 1)
    // A protocol due at milestone 6 is not reported missing at milestone 3.
    later: [1]Due = [Due(protocol: "PC1 to PC4", milestone: 6)]
    Assert(Missing(&a, short.Items(), &later, 3).Must().Len() == 0)
    Assert(Missing(&a, short.Items(), &later, 6).Must().Len() == 1)
}

test "a malformed row is refused: three columns, an unknown checker, a bad milestone" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    _ = ParseModels(&a, "OS2 phases | tlc | OS2Phases.tla\n") else {
        _ = ParseModels(&a, "x | z3 | f | L3\n") else {
            Assert(ParseMilestone("L3").IsSome() && !ParseMilestone("3").IsSome() && !ParseMilestone("Lx").IsSome())
            return
        }
        Assert(false)
        return
    }
    Assert(false)
}

test "a version pin's field is read past its comments" {
    text := "# version: no\npinned_on: 2026-11-25\nversion: 0.10.1\n"
    v := VersionField(text, "version") else { "" }
    Assert(v == "0.10.1" && !VersionField(text, "sha256").IsSome())
}
