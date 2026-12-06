// Why: the spectrum differential fuzzer and target lookup table must pass sanity checks and expose all expected targets.
// What: testing.Fuzz(FuzzSpectrum) plus tests for CompareOutcome, RunSpectrum across lattice operands, and TargetOf entries.
// How: verifies SameValue number/NaN/sign matching, mismatch detection on planted divergences, and TargetOf resolution.

import oct_exec.rt
import oct_front.spectrum.ops
import oct_heap.word
import std.testing

test "spectrum" {
    testing.Fuzz(FuzzSpectrum)
}

test "CompareOutcome: a planted wrong fast-path result is a mismatch, a stub fallback is never agreement" {
    Assert(Layer() > 0)
    // The planted wrong case: Ray's arm answers 43 where the abstract operation answers 42.
    Assert(CompareOutcome(word.BoxInt32(43), word.BoxInt32(42)) == SpectrumEnd.Mismatch)
    Assert(CompareOutcome(word.BoxInt32(42), word.BoxInt32(42)) == SpectrumEnd.Agree)
    // SameValue on numbers: an int32 and a double of one value agree; +0 and -0 do not; NaN agrees with NaN.
    Assert(CompareOutcome(word.BoxInt32(2), word.Box(2.0)) == SpectrumEnd.Agree)
    Assert(CompareOutcome(word.BoxInt32(0), word.Box(-0.0)) == SpectrumEnd.Mismatch)
    Assert(CompareOutcome(word.Box(0.0 / 0.0), word.Box(0.0 / 0.0)) == SpectrumEnd.Agree)
    // A throw on one side only is a mismatch; on both, agreement.
    Assert(CompareOutcome(word.Exc, word.BoxInt32(1)) == SpectrumEnd.Mismatch)
    Assert(CompareOutcome(word.BoxBool(true), word.Exc) == SpectrumEnd.Mismatch)
    Assert(CompareOutcome(word.Exc, word.Exc) == SpectrumEnd.Agree)
    Assert(CompareOutcome(word.BoxBool(true), word.BoxBool(false)) == SpectrumEnd.Mismatch)
    // Stub fallback compares nothing.
    Assert(CompareOutcome(word.BoxInt32(2), rt.Fallback) == SpectrumEnd.NotComparable)
}

test "spectrum runs each L1 binary operation's Ray arm against its fallback over the lattice" {
    // Ray's int32 Add case answers in its arm.
    add := RunSpectrum(ops.Op.Add, 2, 2).Must()
    Assert(add.ray == word.BoxInt32(2))
    // Every operation over a spread of classes runs without a panic and agrees or is not comparable (OCTAVIAN: stub
    // Stub fallbacks yield NotComparable.
    var runs := 0
    for op in SpectrumOps {
        for k in [0, 3, 5, 6, 7, 12, 15, 17] {
            r := RunSpectrum(op, k, (k + 4) % LatticeSize).Must()
            Assert(r.end == SpectrumEnd.Agree || r.end == SpectrumEnd.NotComparable)
            runs += 1
        }
    }
    Assert(runs == 160)
}

test "the target table holds L1-44's and L1-113's bodies and the magic test target" {
    for name in ["parse", "numconv", "bytecode", "deserialize", "spectrum", "magic"] {
        row := TargetOf(name).Must()
        Assert(row.name == name && row.max_len >= MkFuzzMaxLen)
    }
    Assert(TargetOf("nosuch").IsNone())
    Assert(TargetOf("magic").Must().max_len > 4096)
    Assert(TargetOf("deserialize").Must().max_len >= 16384)
    // magic records one id per compare passed, and stops short of its panic without the full magic.
    var hits := CovHits.New()
    FuzzMagic(mut hits, b"LUQ")
    Assert(hits.n == 2 && hits.Ids()[0] == MagicCovBase && hits.Ids()[1] == MagicCovBase + 1)
    hits.Hit(MagicCovBase)
    Assert(hits.n == 2)
    // spectrum records its run's id.
    var sh := CovHits.New()
    FuzzSpectrumHits(mut sh, b"\x00\x02\x02")
    Assert(sh.n == 1 && sh.Ids()[0] == SpectrumCovId(0, SpectrumEnd.NotComparable, false))
}
