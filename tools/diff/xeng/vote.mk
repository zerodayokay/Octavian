// Why: Computes pure cross-engine differential votes across Octavian and peer JS runs, including 1-ulp `NormMarker` math matching.
// What: `Vote`, `VoteName`, `EngineRun`, `CastVote`, `Agrees`, `OutputsAgree`, and `MathAgree`.
// How: Compares exit status, error constructor names, and line-by-line stdout (using ordered IEEE-754 bit representations for `NormMarker` lines), returning `NoVerdict` when any side hits limits, stack overflow, or startup failure.

import diff
import std.simd

/// A program's cross-engine verdict.
export enum Vote {
    /// Octavian agrees with every peer, and the peers with each other.
    Agree
    /// Octavian differs from peers that all agree: reduced and filed.
    OctMismatch
    /// The peers disagree among themselves: the review list, never the corpus.
    PeerSplit
    /// No verdict: a peer passed a limit, overflowed its stack, crashed or
    /// did not start; Octavian passed a limit, overflowed its stack or did not
    /// start; or no peer ran.
    NoVerdict
}

/// VoteName is the verdict's name as reports print it.
export VoteName(v: Vote): str {
    return match v {
        .Agree { "agree" }
        .OctMismatch { "octavian-mismatch" }
        .PeerSplit { "peer-split" }
        .NoVerdict { "no-verdict" }
    }
}

/// One engine's run of a program: Octavian's or a peer's.
export plain view struct EngineRun {
    /// The configuration's name, e.g. `default` or `qjs`.
    export engine: str
    /// What it did.
    export run: diff.Observation
}

/// CastVote is the verdict of runs[0], Octavian's run, against the peers'
/// runs after it. The peers are the caller's list, so who votes is data.
/// O(peers × output); allocates nothing.
export CastVote(runs: []EngineRun): Vote {
    if runs.Len() < 2 {
        return Vote.NoVerdict
    }
    for i in 1..runs.Len() {
        if Abnormal(&runs[i].run) {
            return Vote.NoVerdict
        }
    }
    first := &runs[1].run
    for i in 2..runs.Len() {
        if !Agrees(first, &runs[i].run) {
            return Vote.PeerSplit
        }
    }
    octavian := &runs[0].run
    if diff.IsLimit(octavian) || diff.IsStackOverflow(octavian) || octavian.exit == diff.Exit.NoStart {
        return Vote.NoVerdict
    }
    return if Agrees(octavian, first) { Vote.Agree } else { Vote.OctMismatch }
}

// Abnormal is a peer run that gives no vote: at a limit, a stack-depth
// RangeError (each engine's own depth), a crash or no start.
Abnormal(o: &diff.Observation): bool {
    return diff.IsLimit(o) || diff.IsBroken(o) || diff.IsStackOverflow(o)
}

/// Agrees reports whether two runs agree on exit, error constructor name, and output.
/// O(output); allocates nothing.
export Agrees(x: &diff.Observation, y: &diff.Observation): bool {
    d := diff.Compare(diff.Kind.Peer, x, y)
    return !d.exit && !d.error_name && (!d.output || OutputsAgree(x.output, y.output))
}

/// OutputsAgree compares two outputs line by line: NormMarker lines to
/// 1 ulp, every other line exactly. O(output); allocates nothing.
export OutputsAgree(x: []u8, y: []u8): bool {
    var i := 0
    var j := 0
    for i < x.Len() && j < y.Len() {
        ex := LineEnd(x, i)
        ey := LineEnd(y, j)
        lx := x[i..ex]
        ly := y[j..ey]
        if !simd.Equal(lx, ly) && !MathLinesAgree(lx, ly) {
            return false
        }
        i = ex + 1
        j = ey + 1
    }
    return i >= x.Len() && j >= y.Len()
}

// LineEnd is the index of the `\n` ending the line at start, or bs.Len().
LineEnd(bs: []u8, start: int): int {
    off := simd.IndexByte(bs[start..], 0xA) else {
        return bs.Len()
    }
    return start + off
}

// MathLinesAgree: both lines are NormMarker lines whose values are within
// 1 ulp.
MathLinesAgree(x: []u8, y: []u8): bool {
    m := NormMarker.AsBytes()
    if x.Len() < m.Len() || y.Len() < m.Len() || !simd.Equal(x[..m.Len()], m) || !simd.Equal(y[..m.Len()], m) {
        return false
    }
    return MathAgree(x[m.Len()..], y[m.Len()..])
}

/// MathAgree reports whether two numbers as JavaScript's String writes them
/// (`-0` for -0) are within 1 ulp: equal text, or both finite, one sign
/// apart at most across zero, and adjacent or equal as doubles. O(text);
/// allocates nothing.
export MathAgree(x: []u8, y: []u8): bool {
    if simd.Equal(x, y) {
        return true
    }
    a := ParseNumber(x) else {
        return false
    }
    b := ParseNumber(y) else {
        return false
    }
    ka := Ordered(a.Bits())
    kb := Ordered(b.Bits())
    gap := if ka > kb { ka - kb } else { kb - ka }
    return gap <= 1
}

// ParseNumber reads a finite number String wrote; none for NaN, the
// infinities, which only equal text matches, or bad text.
ParseNumber(bs: []u8): ?f64 {
    s := str.From(bs) else {
        return none
    }
    if s.Has("Infinity") || s == "NaN" {
        return none
    }
    return some(s.ParseFloat() else { return none })
}

// Ordered maps a double's bits to an integer that grows with the value, so
// adjacent doubles differ by 1, -0 and +0 included.
Ordered(bits: u64): u64 {
    sign: u64 = 0x8000_0000_0000_0000
    return if bits & sign != 0 { ~bits } else { bits | sign }
}
