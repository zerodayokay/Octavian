// Why: Implements sorted string sets, `v`-flag set combination, and prefix-trie compilation for multi-character class strings.
// What: Internal `StrRef`, `VSet`, `Comp.{AddStr,SortStrs,Combine,EmitStrings,Trie}`.
// How: Builds a trie walked iteratively via an explicit `TrieWork` stack (zero recursion) so longer strings are tried before shorter ones and single characters per ECMA-262 22.2.2.7.

import oct_front.prism.regexp

/// A string of a `v` class: code points `Comp.cps[start .. start + len]`.
struct StrRef {
    start: u32
    len: u32
}

/// A `v` CharSet (22.2.2.9): its single code points as normalized ranges, and its strings, sorted and distinct.
view struct VSet {
    ranges: List[Range]
    strs: List[StrRef]
}

VSet.New(a: &Arena): VSet from a {
    return VSet(ranges: List[Range].New(a), strs: List[StrRef].New(a))
}

/// Copies `cps` into the pool as a string of `strs`, folded with `i` (MaybeSimpleCaseFolding, 22.2.2.9.1).
Comp.AddStr(mut self, strs: mut List[StrRef], cps: []u32, m: Mods): OutOfMemory!void {
    start := Trunc[u32](self.cps.Len())
    for cp in cps {
        try self.cps.Push(cp)
    }
    try strs.Push(StrRef(start: start, len: Trunc[u32](cps.Len())))
    if !m.icase {
        return
    }
    for i in Cast[int](start)..self.cps.Len() {
        self.cps[i] = self.folds.Canon(self.cps[i])
    }
}

/// -1, 0 or 1 as string `x` sorts before, equal to or after string `y` (code point by code point).
CompareStrs(cps: []u32, x: StrRef, y: StrRef): int {
    n := if x.len < y.len { x.len } else { y.len }
    for i in 0..n {
        a := cps[Cast[int](x.start + i)]
        b := cps[Cast[int](y.start + i)]
        if a != b {
            return if a < b { -1 } else { 1 }
        }
    }
    if x.len == y.len {
        return 0
    }
    return if x.len < y.len { -1 } else { 1 }
}

/// Sorts `strs` and drops repeats.
Comp.SortStrs(&self, strs: mut List[StrRef]) {
    if strs.Len() < 2 {
        return
    }
    cps := self.cps.Items()
    strs.Sort(fn(x: &StrRef, y: &StrRef): bool {
        return CompareStrs(cps, *x, *y) < 0
    })
    var w := 1
    for i in 1..strs.Len() {
        if CompareStrs(cps, strs[i], strs[w - 1]) != 0 {
            strs[w] = strs[i]
            w += 1
        }
    }
    strs.Truncate(w)
}

/// ClassIntersection (`op` ClassIntersection) or ClassSubtraction of two normalized CharSets (22.2.2.9).
Comp.Combine(mut self, a: &Arena, op: u8, x: &VSet, y: &VSet): OutOfMemory!VSet from a {
    var out := VSet.New(a)
    keep_common := op == regexp.ClassIntersection
    if keep_common {
        try IntersectRanges(mut out.ranges, x.ranges.Items(), y.ranges.Items())
    } else {
        try SubtractRanges(mut out.ranges, x.ranges.Items(), y.ranges.Items())
    }
    // The strings: a merge of the two sorted lists, keeping those in both, or those of `x` alone.
    cps := self.cps.Items()
    ys := y.strs.Items()
    var j := 0
    for s in x.strs.Items() {
        for j < ys.Len() && CompareStrs(cps, ys[j], s) < 0 {
            j += 1
        }
        common := j < ys.Len() && CompareStrs(cps, ys[j], s) == 0
        if common == keep_common {
            try out.strs.Push(s)
        }
    }
    return out
}

/// One node of the trie still to emit: strings `lo .. hi` of the sorted list share their first `d` code points;
/// with `unit` the node first matches code point `d` (and moves on to `d + 1`); `patch` is the split or jump whose
/// `x` the node's first pc fills (`FailPc` for the root).
struct TrieWork {
    lo: u32
    hi: u32
    d: u32
    patch: u32
    unit: bool
}

/// Emits a CharSet with strings (22.2.2.7 CompileAtom, Atom :: CharacterClass, steps 5 to 12): its strings of two or
/// more code points as a trie, then its singles (closed already with `i`), then the empty string, each an
/// alternative after the one before.
// ECMA-262 22.2.2.7 CompileAtom (sec-compileatom)
Comp.EmitStrings(mut self, vs: mut VSet, m: Mods): OutOfMemory!void {
    singles := vs.ranges.Len() > 0
    set := if singles { try self.StoreSet(mut vs.ranges) } else { 0 }
    strs := vs.strs.Items()
    // 6. The strings of more than one character, in matching order: backward inside a lookbehind.
    var long := List[StrRef].New(self.a)
    var empty := false
    for s in strs {
        if s.len == 0 {
            empty = true
        } else if m.back {
            try long.Push(try self.Reversed(s))
        } else {
            try long.Push(s)
        }
    }
    if m.back {
        self.SortStrs(mut long)
    }
    var alts := 0
    if long.Len() > 0 {
        alts += 1
    }
    if singles {
        alts += 1
    }
    if empty {
        alts += 1
    }
    var chain := FailPc
    var done := 0
    // 11. MatchTwoAlternatives in order: each alternative but the last behind a split that prefers it.
    if long.Len() > 0 {
        split := try self.SplitIf(done + 1 < alts)
        chain = try self.Trie(long.Items(), m, chain)
        done += 1
        self.EndAlt(split)
    }
    if singles {
        // 8. The single characters.
        split := try self.SplitIf(done + 1 < alts)
        try self.SetOp(set, m)
        chain = try self.Emit(OpJmp, chain, 0, 0)
        done += 1
        self.EndAlt(split)
    }
    // 9. The empty sequence: an EmptyMatcher, which falls through.
    self.PatchChain(chain, self.Pc())
}

/// A split preferring the next pc when `more` alternatives follow, its other branch patched by `EndAlt`.
Comp.SplitIf(mut self, more: bool): OutOfMemory!?u32 {
    if !more {
        return none
    }
    return some(try self.Emit(OpSplit, self.Pc() + 1, 0, 0))
}

/// Points split `split`'s other branch at the next pc.
Comp.EndAlt(mut self, split: ?u32) {
    if s := split {
        self.insts[Cast[int](s)].y = self.Pc()
    }
}

/// A reversed copy of string `s` in the pool.
Comp.Reversed(mut self, s: StrRef): OutOfMemory!StrRef {
    start := Trunc[u32](self.cps.Len())
    var k := s.len
    for k > 0 {
        k -= 1
        cp := self.cps[Cast[int](s.start + k)]
        try self.cps.Push(cp)
    }
    return StrRef(start: start, len: s.len)
}

/// Code point `d` of string `s`.
Comp.CpAt(&self, s: StrRef, d: u32): u32 {
    return self.cps[Cast[int](s.start + d)]
}

/// Emits the trie of sorted, distinct, non-empty strings `long`; each accepting end jumps out through `chain`, which
/// it returns extended.
Comp.Trie(mut self, long: []StrRef, m: Mods, chain0: u32): OutOfMemory!u32 {
    var chain := chain0
    var work := List[TrieWork].New(self.a)
    try work.Push(TrieWork(lo: 0, hi: Trunc[u32](long.Len()), d: 0, patch: FailPc, unit: false))
    for {
        w := work.Pop() else {
            break
        }
        if w.patch != FailPc {
            self.insts[Cast[int](w.patch)].x = self.Pc()
        }
        lo := Cast[int](w.lo)
        hi := Cast[int](w.hi)
        var d := w.d
        if w.unit {
            try self.Unit(self.CpAt(long[lo], d), m)
            d += 1
        }
        for {
            // The shortest string sorts first: it ends here when its length is d.
            terminal := long[lo].len == d
            first := if terminal { lo + 1 } else { lo }
            if first == hi {
                chain = try self.Emit(OpJmp, chain, 0, 0)
                break
            }
            if !terminal && self.CpAt(long[first], d) == self.CpAt(long[hi - 1], d) {
                // One child and no end: its code point, then the node below, in this same loop.
                try self.Unit(self.CpAt(long[first], d), m)
                d += 1
                continue
            }
            // The children, each behind a split that prefers it (or the last one's jump), then the end.
            var g := first
            for g < hi {
                c := self.CpAt(long[g], d)
                var e := g + 1
                for e < hi && self.CpAt(long[e], d) == c {
                    e += 1
                }
                last := e == hi && !terminal
                pc := try self.Emit(if last { OpJmp } else { OpSplit }, 0, self.Pc() + 1, 0)
                try work.Push(TrieWork(lo: Trunc[u32](g), hi: Trunc[u32](e), d: d, patch: pc, unit: true))
                g = e
            }
            if terminal {
                chain = try self.Emit(OpJmp, chain, 0, 0)
            }
            break
        }
    }
    return chain
}
