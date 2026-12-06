// Why: Compiles character classes, class escapes, Unicode property escapes, and `v`-flag nested set expressions to character/string sets.
// What: Internal `Comp.{AddEscape,AddProperty,Class,PropertyAtom,VClass,VOperand,FoldSet,Complement,EmitVSet}` and `PropOf`/`AddPropRanges`.
// How: Follows ECMA-262 22.2.2.9 ordering: without `v`, complements before case-folding closure; with `v`, folds each operand (`MaybeSimpleCaseFolding`) before set algebra and complementation.

import oct_base.unicode
import oct_front.prism.regexp

/// The unicode property of a tree item's kind ordinal (`RegNode.prop_kind`) and id.
PropOf(kind: u32, id: u32): unicode.UnicodeProperty {
    k := match kind {
        0 { unicode.PropKind.GeneralCategory }
        1 { unicode.PropKind.Script }
        2 { unicode.PropKind.ScriptExtensions }
        3 { unicode.PropKind.Binary }
        _ { unicode.PropKind.StringProp }
    }
    return unicode.UnicodeProperty(kind: k, id: Trunc[u16](id))
}

/// Adds the single code points of `prop` (22.2.2.9 UnicodePropertyValueExpression) to `out`.
AddPropRanges(out: mut List[Range], prop: unicode.UnicodeProperty): OutOfMemory!void {
    rs := unicode.PropertyRanges(prop)
    var i := 0
    for i + 1 < rs.Len() {
        try out.Push(Range(lo: rs[i], hi: rs[i + 1]))
        i += 2
    }
}

/// Adds class escape `kind` under `m` to `out` (22.2.2.9 CharacterClassEscape): `\w` with `i` beside `u` or `v` is
/// WordCharacters(rer), the basic word characters and those that canonicalize to one (22.2.2.9.4).
Comp.AddEscape(mut self, out: mut List[Range], kind: u32, m: Mods): OutOfMemory!void {
    negate := kind & 1 != 0
    if kind < 4 || !self.WordFold(m) {
        try AddTableTo(out, EscapeTable(kind), negate, self.max)
        return
    }
    self.tmp2.Clear()
    try self.folds.AddClosure(mut self.tmp2, EscapeTable(kind))
    NormalizeRanges(mut self.tmp2)
    try AddTableTo(out, self.tmp2.Items(), negate, self.max)
}

/// Adds a Property item without `v` to `out`: its code points, or with `\P` their complement (CharacterComplement over
/// every code point, 22.2.2.9).
Comp.AddProperty(mut self, out: mut List[Range], it: regexp.ClassItem): OutOfMemory!void {
    prop := PropOf(it.hi, it.lo)
    if it.flags & 1 == 0 {
        try AddPropRanges(out, prop)
        return
    }
    self.tmp2.Clear()
    try AddPropRanges(mut self.tmp2, prop)
    NormalizeRanges(mut self.tmp2)
    try ComplementRanges(out, self.tmp2.Items(), self.max)
}

/// A `[...]` class (22.2.2.7 Atom :: CharacterClass; CompileCharacterClass).
// ECMA-262 22.2.2.7 CompileAtom, Atom :: CharacterClass (sec-compileatom)
Comp.Class(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    if self.flags.unicode_sets {
        // 1. Let cc be CompileCharacterClass (with `v`, a `[^` is already the complement, step 2.a).
        var vs := try self.VClass(self.a, n.aux_a, n.aux_b, n.flags, m)
        try self.EmitVSet(mut vs, m)
        return
    }
    // CompileToCharSet of the ClassContents: the union of its members.
    var rs := List[Range].New(self.a)
    for k in 0..n.aux_b {
        it := self.items[Cast[int](n.aux_a + k)]
        match it.kind {
            .Range {
                try rs.Push(Range(lo: it.lo, hi: it.hi))
            }
            .Escape {
                try self.AddEscape(mut rs, it.lo, m)
            }
            .Property {
                try self.AddProperty(mut rs, it)
            }
            // Strings and nested classes occur only with `v` (Prism's grammar).
            .Strings | .Nested {}
        }
    }
    NormalizeRanges(mut rs)
    // 3. CharacterSetMatcher(rer, cs, invert): with `i` the set closed under Canonicalize, then inverted.
    if m.icase {
        try self.folds.Close(mut rs, mut self.tmp)
    }
    if n.flags & regexp.ClassNegated != 0 {
        self.tmp.Clear()
        try ComplementRanges(mut self.tmp, rs.Items(), self.max)
        rs.Clear()
        for r in self.tmp.Items() {
            try rs.Push(r)
        }
    }
    try self.SetOp(try self.StoreSet(mut rs), m)
}

/// `\p{...}` or `\P{...}` as an atom (22.2.2.7 Atom :: `\` AtomEscape, CharacterClassEscape).
Comp.PropertyAtom(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    it := regexp.ClassItem(kind: regexp.ClassItemKind.Property, lo: n.val, hi: u32(n.prop_kind), flags: n.flags & 1)
    if self.flags.unicode_sets {
        var vs := try self.VOperand(self.a, it, m)
        try self.EmitVSet(mut vs, m)
        return
    }
    var rs := List[Range].New(self.a)
    try self.AddProperty(mut rs, it)
    NormalizeRanges(mut rs)
    if m.icase {
        try self.folds.Close(mut rs, mut self.tmp)
    }
    try self.SetOp(try self.StoreSet(mut rs), m)
}

/// A `v` class's members `items[first .. first + count]` with CharClass flags `flags` (22.2.2.9 CompileToCharSet of
/// ClassUnion, ClassIntersection and ClassSubtraction; 22.2.2.9 CompileCharacterClass with `[^`).
// ECMA-262 22.2.2.9 CompileToCharSet (sec-compiletocharset)
Comp.VClass(mut self, a: &Arena, first: u32, count: u32, flags: u8, m: Mods): OutOfMemory!VSet from a {
    var acc := VSet.New(a)
    op := flags & regexp.ClassOpMask
    for k in 0..count {
        x := try self.VOperand(a, self.items[Cast[int](first + k)], m)
        if k == 0 {
            acc = x
        } else if op == regexp.ClassUnion {
            // ClassUnion: the union of the operands' CharSets (normalized once, below).
            for r in x.ranges.Items() {
                try acc.ranges.Push(r)
            }
            for s in x.strs.Items() {
                try acc.strs.Push(s)
            }
        } else {
            acc = try self.Combine(a, op, &acc, &x)
        }
    }
    if op == regexp.ClassUnion {
        NormalizeRanges(mut acc.ranges)
        self.SortStrs(mut acc.strs)
    }
    if flags & regexp.ClassNegated != 0 {
        // `[^`: CharacterComplement(rer, A); the early errors leave A without strings.
        try self.Complement(mut acc.ranges, m)
    }
    return acc
}

/// One ClassSetOperand's CharSet, normalized, folded with `i` (MaybeSimpleCaseFolding) where 22.2.2.9 folds it.
Comp.VOperand(mut self, a: &Arena, it: regexp.ClassItem, m: Mods): OutOfMemory!VSet from a {
    if it.kind == regexp.ClassItemKind.Nested {
        return try self.VClass(a, it.lo, it.hi, it.flags, m)
    }
    var out := VSet.New(a)
    match it.kind {
        .Range {
            // ClassSetCharacter, ClassSetRange: MaybeSimpleCaseFolding of the characters i to j.
            try out.ranges.Push(Range(lo: it.lo, hi: it.hi))
            try self.FoldSet(mut out, m)
        }
        .Escape {
            // CharacterClassEscape: \d, \s and \w are not folded.
            try self.AddEscape(mut out.ranges, it.lo, m)
            NormalizeRanges(mut out.ranges)
        }
        .Property {
            prop := PropOf(it.hi, it.lo)
            try AddPropRanges(mut out.ranges, prop)
            if unicode.IsStringProperty(prop) {
                for i in 0..unicode.StringPropertySeqCount(prop.id) {
                    try self.AddStr(mut out.strs, unicode.StringPropertySeqAt(prop.id, i), m)
                }
            }
            NormalizeRanges(mut out.ranges)
            try self.FoldSet(mut out, m)
            if it.flags & 1 != 0 {
                // `\P{...}`: CharacterComplement of the folded set (no property of strings: an early error).
                try self.Complement(mut out.ranges, m)
            }
        }
        .Strings {
            // ClassStringDisjunction: each alternative, a character when it is one long.
            var at := Cast[int](it.lo)
            for _ in 0..it.hi {
                len := Cast[int](self.strings[at])
                cps := self.strings[at + 1..at + 1 + len]
                if len == 1 {
                    try out.ranges.Push(Range(lo: cps[0], hi: cps[0]))
                } else {
                    try self.AddStr(mut out.strs, cps, m)
                }
                at += 1 + len
            }
            try self.FoldSet(mut out, m)
        }
        .Nested {}
    }
    self.SortStrs(mut out.strs)
    return out
}

/// MaybeSimpleCaseFolding (22.2.2.9.1) of `vs`'s single code points with `i` (its strings are folded as `AddStr`
/// copies them); normalizes the ranges.
Comp.FoldSet(mut self, vs: mut VSet, m: Mods): OutOfMemory!void {
    NormalizeRanges(mut vs.ranges)
    if !m.icase {
        return
    }
    self.tmp2.Clear()
    try self.folds.FoldInto(mut self.tmp2, vs.ranges.Items(), mut self.tmp)
    vs.ranges.Clear()
    for r in self.tmp2.Items() {
        try vs.ranges.Push(r)
    }
}

/// Replaces normalized `rs` with CharacterComplement(rer, rs) (22.2.2.9.3) under `m`.
Comp.Complement(mut self, rs: mut List[Range], m: Mods): OutOfMemory!void {
    self.tmp2.Clear()
    if m.icase {
        try self.folds.ComplementInto(mut self.tmp2, rs.Items(), self.max, mut self.tmp)
    } else {
        try ComplementRanges(mut self.tmp2, rs.Items(), self.max)
    }
    rs.Clear()
    for r in self.tmp2.Items() {
        try rs.Push(r)
    }
}

/// Emits the matcher of a `v` CharSet (22.2.2.7 CompileAtom, Atom :: CharacterClass, steps 3 to 12): with `i` its
/// singles closed under Canonicalize; without strings one set, else its strings longest first, then its singles,
/// then the empty string.
Comp.EmitVSet(mut self, vs: mut VSet, m: Mods): OutOfMemory!void {
    if m.icase {
        try self.folds.Close(mut vs.ranges, mut self.tmp)
    }
    if vs.strs.Len() == 0 {
        // 3. Every element a single character: CharacterSetMatcher(rer, cs, false, direction).
        try self.SetOp(try self.StoreSet(mut vs.ranges), m)
        return
    }
    try self.EmitStrings(vs, m)
}
