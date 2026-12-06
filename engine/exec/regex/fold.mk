// Why: Computes ECMA-262 `Canonicalize` equivalence classes and case-folding closures for `i`-flag matching.
// What: Internal `Folds` and methods (`New`, `Empty`, `Canon`, `LowerBound`, `AddOrbit`, `Alone`, `AddClosure`, `Close`, `FoldInto`, `ComplementInto`).
// How: Precomputes sorted `(key, canonical)` pairs from `oct_base.unicode` for both Unicode simple case folding (`u`/`v`) and non-Unicode uppercase mapping so set closure stays O(log n).

import oct_base.unicode

/// Canonicalize's pairs for one mode, sorted by value, each value's keys together.
struct Folds {
    /// Simple case folding (`u` or `v`), else the uppercase mapping of 22.2.2.7.3 steps 3 to 9.
    scf: bool
    keys: []u32
    vals: []u32
    /// The keys as normalized ranges: the units with a pair (the complement of `v`'s AllCharacters with `i`).
    key_ranges: []Range
}

PairLess(x: &Range, y: &Range): bool {
    return x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo)
}

/// Canonicalize's pairs for `scf` (simple case folding) or for code units (the uppercase mapping), in `a`.
Folds.New(a: &Arena, scf: bool): OutOfMemory!Folds from a {
    // A pair is a Range here: `lo` the key, `hi` its canonical value.
    var pairs := List[Range].New(a)
    if scf {
        f := unicode.FoldPairs()
        for i in 0..f.keys.Len() {
            try pairs.Push(Range(lo: f.keys[i], hi: f.vals[i]))
        }
    } else {
        for k in unicode.UpperKeys() {
            if k > MaxUnit {
                break
            }
            v := unicode.CanonicalizeLegacy(k)
            if v != k {
                try pairs.Push(Range(lo: k, hi: v))
            }
        }
    }
    var keys := List[Range].New(a)
    for p in pairs.Items() {
        try keys.Push(Range(lo: p.lo, hi: p.lo))
    }
    NormalizeRanges(mut keys)
    pairs.Sort(PairLess)
    ks := try a.Slice[u32](pairs.Len())
    vs := try a.Slice[u32](pairs.Len())
    for i in 0..pairs.Len() {
        ks[i] = pairs[i].lo
        vs[i] = pairs[i].hi
    }
    return Folds(scf: scf, keys: ks[..], vals: vs[..], key_ranges: keys.Done()[..])
}

/// No pairs: a pattern without `i` never asks for them.
Folds.Empty(a: &Arena): OutOfMemory!Folds from a {
    ks := try a.Slice[u32](0)
    rs := try a.Slice[Range](0)
    return Folds(scf: false, keys: ks[..], vals: ks[..], key_ranges: rs[..])
}

/// Canonicalize(rer, c) (22.2.2.7.3) in this mode.
Folds.Canon(&self, c: u32): u32 {
    return if self.scf { unicode.CanonicalizeUnicode(c) } else { unicode.CanonicalizeLegacy(c) }
}

/// The first index of value `v` in the pairs, or `vals.Len()`.
Folds.LowerBound(&self, v: u32): int {
    var lo := 0
    var hi := self.vals.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if self.vals[mid] < v {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}

/// Adds to `out` the units equivalent to `c`: its canonical form and every key mapping to that.
Folds.AddOrbit(&self, out: mut List[Range], c: u32): OutOfMemory!void {
    v := self.Canon(c)
    try out.Push(Range(lo: v, hi: v))
    var i := self.LowerBound(v)
    for i < self.vals.Len() && self.vals[i] == v {
        try out.Push(Range(lo: self.keys[i], hi: self.keys[i]))
        i += 1
    }
}

/// True when `c` is equivalent to no other unit.
Folds.Alone(&self, c: u32): bool {
    v := self.Canon(c)
    if v != c {
        return false
    }
    i := self.LowerBound(v)
    return i == self.vals.Len() || self.vals[i] != v
}

/// Adds to `out` the closure of normalized `s`: each class (a value and its keys) any of whose units `s` holds.
Folds.AddClosure(&self, out: mut List[Range], s: []Range): OutOfMemory!void {
    for r in s {
        try out.Push(r)
    }
    var i := 0
    for i < self.vals.Len() {
        v := self.vals[i]
        var j := i
        var hit := RangesHave(s, v)
        for j < self.vals.Len() && self.vals[j] == v {
            hit = hit || RangesHave(s, self.keys[j])
            j += 1
        }
        if hit {
            try out.Push(Range(lo: v, hi: v))
            for k in i..j {
                try out.Push(Range(lo: self.keys[k], hi: self.keys[k]))
            }
        }
        i = j
    }
}

/// Replaces normalized `s` with its closure (scratch `tmp`).
Folds.Close(&self, s: mut List[Range], tmp: mut List[Range]): OutOfMemory!void {
    tmp.Clear()
    try self.AddClosure(tmp, s.Items())
    NormalizeRanges(tmp)
    s.Clear()
    for r in tmp.Items() {
        try s.Push(r)
    }
}

/// MaybeSimpleCaseFolding (22.2.2.9.1) of normalized `s` with `v` and `i`: each member replaced by its simple case
/// folding, into `out` (normalized).
// ECMA-262 22.2.2.9.1 MaybeSimpleCaseFolding (sec-maybesimplecasefolding)
Folds.FoldInto(&self, out: mut List[Range], s: []Range, tmp: mut List[Range]): OutOfMemory!void {
    // 3. Let B be a new empty CharSet. 4. For each CharSetElement s of A: ... append scf(cp) to t; add t to B. The
    // members without a pair stay, the keys are replaced by their values.
    tmp.Clear()
    for r in s {
        try tmp.Push(r)
    }
    for i in 0..self.keys.Len() {
        if RangesHave(s, self.keys[i]) {
            try tmp.Push(Range(lo: self.vals[i], hi: self.vals[i]))
        }
    }
    NormalizeRanges(tmp)
    try SubtractRanges(out, tmp.Items(), self.key_ranges)
}

/// CharacterComplement (22.2.2.9.3) of normalized `s` with `v` and `i`, whose AllCharacters are the code points
/// simple case folding leaves alone, into `out` (without `i` it is `ComplementRanges` up to `max`).
// ECMA-262 22.2.2.9.3 CharacterComplement (sec-charactercomplement)
Folds.ComplementInto(&self, out: mut List[Range], s: []Range, max: u32, tmp: mut List[Range]): OutOfMemory!void {
    // 1. Let A be AllCharacters(rer) (22.2.2.9.2 step 1: the code points c with scf(c) = c). 2. Return the CharSet of
    // the elements of A not in S.
    tmp.Clear()
    try ComplementRanges(tmp, s, max)
    try SubtractRanges(out, tmp.Items(), self.key_ranges)
}
