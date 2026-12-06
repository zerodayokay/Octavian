// Why: Verifies gate-log validation (`CheckGateLog`, `CheckGateLogFor`) across G2, G3, and G9 records and planted failures.
// What: `GoodT1Log`, `FindingsOf`, `Planted`, and seven `test` blocks covering passing logs, missing/mismatched G2 configs, zero G3 counters, missing/short G9 fuzz runs, malformed lines, and `lockdown` milestone gating.
// How: Mutates `GoodT1Log` lines with `Planted` to assert each gate failure is caught deterministically.

import std.fs
const GoodT1Log: str = "# T1 gate log\ndiff | diff-tests | ray | 40 | 0 | 1\ndiff | diff-tests | default | 40 | 0 | 1\ndiff | diff-tests | ray-match | 40 | 0 | 0\ndiff | diff-tests | ray-t4 | 40 | 0 | 0\ndiff | diff-tests | ray-t4p | 40 | 0 | 0\ndiff | diff-tests | ray-t6 | 40 | 0 | 0\ndiff | diff-gen | ray | 1000 | 0 | 0\ndiff | diff-gen | default | 1000 | 0 | 0\ndiff | diff-gen | ray-match | 1000 | 0 | 0\ndiff | diff-gen | ray-t4 | 1000 | 0 | 0\ndiff | diff-gen | ray-t4p | 1000 | 0 | 0\ndiff | diff-gen | ray-t6 | 1000 | 0 | 0\nverifier | bytecode | 52311\nverifier | heap | 907\nfuzz | bytecode | T1 | 0 | 0 | on\n"

// The findings of `log` in `tier`, as one string of `check: detail` lines.
FindingsOf(a: &Arena, log: str, tier: str): str from a {
    fs := CheckGateLog(a, log, tier).Must()
    var t := Text.New(a)
    for f in fs.Items() {
        t.Push(a.Fmt("{c}: {d}\n", (c: f.check, d: f.detail)).Must()).Must()
    }
    return a.Fmt("{s}", (s: t.Str())).Must()
}

// `log` with its line `old` replaced by `new`.
Planted(a: &Arena, log: str, old: str, new: str): str from a {
    at := FindSub(log, old, 0)
    Assert(at >= 0)
    return a.Fmt("{p}{n}{s}", (p: log[0..at], n: new, s: log[at + old.Len()..])).Must()
}

test "the L1 gate log passes when every gate holds" (sys: &System) {
    Assert(FindingsOf(sys.arena, GoodT1Log, "T1").Len() == 0)
}

test "G2 fails on a configuration skipped, a mismatch, or an empty run" (sys: &System) {
    a := sys.arena
    skipped := Planted(a, GoodT1Log, "diff | diff-gen | ray-t4p | 1000 | 0 | 0\n", "")
    Assert(ContainsSub(FindingsOf(a, skipped, "T1"), "G2: configuration ray-t4p skipped on corpus diff-gen"))
    mism := Planted(a, GoodT1Log, "diff | diff-tests | default | 40 | 0 | 1", "diff | diff-tests | default | 39 | 1 | 1")
    Assert(ContainsSub(FindingsOf(a, mism, "T1"), "G2: default on diff-tests: 1 mismatch(es) with ray-fallback"))
    empty := Planted(a, GoodT1Log, "diff | diff-tests | ray | 40 | 0 | 1", "diff | diff-tests | ray | 0 | 0 | 41")
    Assert(ContainsSub(FindingsOf(a, empty, "T1"), "G2: ray on diff-tests: no program agreed"))
    // T2 also needs diff-test262, which this log lacks.
    Assert(ContainsSub(FindingsOf(a, GoodT1Log, "T2"), "G2: configuration ray skipped on corpus diff-test262"))
}

test "G3 fails when a verifier's enabled-check counter reads 0 or is missing" (sys: &System) {
    a := sys.arena
    zero := Planted(a, GoodT1Log, "verifier | heap | 907", "verifier | heap | 0")
    Assert(FindingsOf(a, zero, "T1") == "G3: verifier heap: enabled-check counter reads 0\n")
    gone := Planted(a, GoodT1Log, "verifier | bytecode | 52311\n", "")
    Assert(FindingsOf(a, gone, "T1") == "G3: verifier bytecode: no enabled-check counter in the log\n")
}

test "G9 fails when the bytecode target is missing, short, found something, or ran without the heap verifier" (sys: &System) {
    a := sys.arena
    missing := Planted(a, GoodT1Log, "fuzz | bytecode | T1 | 0 | 0 | on\n", "fuzz | parse | T1 | 0 | 0 | on\n")
    Assert(FindingsOf(a, missing, "T1") == "G9: target bytecode missing from the T1 fuzz runs\n")
    t2 := Planted(a, GoodT1Log, "fuzz | bytecode | T1 | 0 | 0 | on", "fuzz | bytecode | T2 | 120 | 0 | off")
    f := FindingsOf(a, t2, "T2")
    Assert(ContainsSub(f, "G9: target bytecode ran 120 s in T2, needs 600 s"))
    Assert(ContainsSub(f, "G9: target bytecode: heap verifier not on (SX20)"))
    found := Planted(a, GoodT1Log, "fuzz | bytecode | T1 | 0 | 0 | on", "fuzz | bytecode | T1 | 0 | 2 | on")
    Assert(FindingsOf(a, found, "T1") == "G9: target bytecode: 2 finding(s)\n")
    Assert(ContainsSub(FindingsOf(a, GoodT1Log, "T9"), "G9: unknown tier 'T9'"))
}

test "a malformed gate log line is a finding, never skipped" (sys: &System) {
    a := sys.arena
    bad := Planted(a, GoodT1Log, "verifier | heap | 907", "verifier | heap")
    f := FindingsOf(a, bad, "T1")
    Assert(ContainsSub(f, "gates: malformed gate log line: verifier | heap"))
    other := Planted(a, GoodT1Log, "verifier | heap | 907", "nonsense | heap | 907")
    Assert(ContainsSub(FindingsOf(a, other, "T1"), "gates: malformed gate log line: nonsense"))
}

test "oct_ci gates reads its log and fails on a finding" (sys: &System) {
    tmp := fs.TempDir(sys.arena, sys.io).Must()
    path := sys.arena.Fmt("{t}/oct_ci_gates_test.log", (t: tmp)).Must()
    fs.WriteAll(sys.io, path, GoodT1Log.AsBytes()).Must()
    Assert(RunGatesLog(sys, ["--log", path, "--tier", "T1"][..]).Must())
    fs.WriteAll(sys.io, path, Planted(sys.arena, GoodT1Log, "verifier | heap | 907", "verifier | heap | 0").AsBytes()).Must()
    Assert(!RunGatesLog(sys, ["--log", path][..]).Must())
    Assert(!RunGatesLog(sys, ["--tier", "T1"][..]).Must())
    fs.Remove(sys.io, path) else {}
}

test "L8-29 G2ConfigsFor includes lockdown at L6/L8 and CheckGateLogFor requires lockdown G2 records" (sys: &System) {
    a := sys.arena
    Assert(G2ConfigsFor(a, "L1").Must().Len() == 6)
    l6 := G2ConfigsFor(a, "L6").Must()
    l8 := G2ConfigsFor(a, "L8").Must()
    Assert(l6.Len() == 7 && l6.Items()[6] == "lockdown")
    Assert(l8.Len() == 7 && l8.Items()[6] == "lockdown")

    // `GoodT1Log` lacks `lockdown`, so CheckGateLogFor at L6 flags lockdown skipped on diff-tests and diff-gen.
    l6_missing := CheckGateLogFor(a, GoodT1Log, "T1", "L6").Must()
    Assert(l6_missing.Len() == 2)
    Assert(ContainsSub(l6_missing[0].detail, "configuration lockdown skipped on corpus diff-tests"))
    Assert(ContainsSub(l6_missing[1].detail, "configuration lockdown skipped on corpus diff-gen"))

    // Adding clean `lockdown` diff records passes at L6; a mismatch in `lockdown` fails G2.
    with_ld := a.Fmt("{g}diff | diff-tests | lockdown | 40 | 0 | 0\ndiff | diff-gen | lockdown | 1000 | 0 | 0\n", (g: GoodT1Log)).Must()
    Assert(CheckGateLogFor(a, with_ld, "T1", "L6").Must().Len() == 0)

    bad_ld := Planted(a, with_ld, "diff | diff-tests | lockdown | 40 | 0 | 0", "diff | diff-tests | lockdown | 39 | 1 | 0")
    Assert(ContainsSub(FindingsOf(a, bad_ld, "T1"), "") && CheckGateLogFor(a, bad_ld, "T1", "L6").Must().Len() == 1)
    Assert(ContainsSub(CheckGateLogFor(a, bad_ld, "T1", "L6").Must()[0].detail, "G2") || ContainsSub(CheckGateLogFor(a, bad_ld, "T1", "L6").Must()[0].detail, "lockdown on diff-tests: 1 mismatch"))
}
