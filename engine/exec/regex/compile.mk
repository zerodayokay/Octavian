// Why: Compiles Prism `ParsedPattern` ASTs into bytecode `Program`s for either the Pike VM automaton or the backtracker.
// What: `MaxInsts`, `MaxSlab`, `MaxBacktrackInsts`, `TooLarge`, `CompileError`, `Compile`, `CompileWithSource`, `CompileBacktrack`, and `CompileBacktrackWithSource`.
// How: Runs a single compiler walk; if the pattern uses backreferences, lookarounds, or exceeds automaton size bounds (`MaxInsts`/`MaxSlab`), falls back cleanly to the backtracker.

import oct_front.prism.regexp

/// Bounds the automaton's program: the VM's thread lists and capture slab are sized by it, and counted repeats
/// multiply bodies. A larger pattern goes to the backtracker.
export const MaxInsts: int = 16384

/// Bounds a thread list's capture slab (instructions times slots, 4 MiB of u32 per list): a pattern with many
/// groups goes to the backtracker rather than make every matcher that large.
export const MaxSlab: int = 1 << 20

/// Bounds the backtracker's program, whose pcs share a stack frame's word with the frame's kind (`backtrack.mk`). Its
/// size is linear in the pattern's (counted loops are not unrolled), so only a pattern of millions of characters
/// reaches it.
export const MaxBacktrackInsts: int = 1 << 24

/// A program past `MaxBacktrackInsts`: the RegExp constructor's SyntaxError ("regular expression too large").
export error TooLarge

/// What compiling can fail with.
export type CompileError = OutOfMemory | TooLarge

/// The modifiers in force (22.2.2's rer.[[IgnoreCase]], [[Multiline]] and [[DotAll]], which a modifier group
/// changes for its body), and the direction (22.2.2's `direction`, backward inside a lookbehind).
struct Mods {
    icase: bool
    multiline: bool
    dot_all: bool
    back: bool
}

/// Mods with a modifier group's additions and removals applied.
Mods.With(&self, add: u32, sub: u32): Mods {
    return Mods(
        icase: (self.icase || add & ModIgnoreCase != 0) && sub & ModIgnoreCase == 0,
        multiline: (self.multiline || add & ModMultiline != 0) && sub & ModMultiline == 0,
        dot_all: (self.dot_all || add & ModDotAll != 0) && sub & ModDotAll == 0,
        back: self.back,
    )
}

/// Cached set indices: one per class escape (0 to 5), then `.` without and with `s`, then the 26 case-folded
/// letters; 0 means not made yet (set 0 is always the first one made, so the cache stores index + 1). The escapes'
/// sets differ with `i` beside `u` or `v` (22.2.2.9.4's extra word characters), which one compile never mixes with
/// the others' only through a modifier group: the cache then holds the first, and `EscapeSet` checks the mode.
const CacheDot: int = 6
const CacheFold: int = 8
const CacheLen: int = 34

/// Maps a `Backref` AST node whose decimal escape overflowed `u32` (`val == 0xFFFF_FFFF`) back to its digit
/// slice `src[start..start + len]` for Annex B B.1.2 `LegacyOctalEscapeSequence` / `IdentityEscape` compilation.
struct LongEscape {
    node_idx: u32
    start: u32
    len: u32
}

view struct Comp {
    a: &Arena
    insts: List[Inst]
    sets: List[Set]
    ranges: List[Range]
    bytes: List[u8]
    pool: List[u32]
    regs: u32
    /// Quantifier skip branches waiting for their end (`Repeat`).
    pend: List[u32]
    /// Scratch ranges for set operations.
    tmp: List[Range]
    tmp2: List[Range]
    /// The code points of the `v` classes' strings (`classes.mk`).
    cps: List[u32]
    /// Canonicalize's pairs, made when the pattern uses `i` (else empty).
    folds: Folds
    t: Tree
    items: []regexp.ClassItem
    strings: []u32
    named: []regexp.NamedGroup
    captures: u32
    flags: regexp.RegexFlags
    max: u32
    /// Original pattern bytes when compiled via `CompileWithSource` (used to decode >10-digit Annex B escapes).
    src: []u8
    /// Source digit spans paired 1-to-1 with `Backref(val == 0xFFFF_FFFF)` AST nodes.
    long_escapes: []LongEscape
    /// The backtracker's program (else the automaton's).
    bt: bool
    refused: bool
    cache: [CacheLen]u32
    /// `cache`'s escape sets were made with `i` beside `u` or `v`.
    cache_fold: bool
}

/// Compiles parsed pattern `p` for the engine analysis picks: the automaton when it takes the pattern, else
/// the backtracker.
export Compile(a: &Arena, p: &regexp.ParsedPattern): CompileError!Program from a {
    return try CompileWithSource(a, p, "".AsBytes())
}

/// Compiles parsed pattern `p` alongside its original pattern bytes `src` so Annex B `>10`-digit decimal/octal
/// escapes decode accurately instead of saturating at `0xFFFF_FFFF`.
export CompileWithSource(a: &Arena, p: &regexp.ParsedPattern, src: []u8): CompileError!Program from a {
    prog := try CompileFor(a, p, src, false)
    if prog.engine == Engine.Automaton {
        return prog
    }
    return try CompileFor(a, p, src, true)
}

/// Compiles parsed pattern `p` for the backtracker, which takes every pattern (engine equivalence checks and fuzz target).
export CompileBacktrack(a: &Arena, p: &regexp.ParsedPattern): CompileError!Program from a {
    return try CompileFor(a, p, "".AsBytes(), true)
}

/// Compiles parsed pattern `p` alongside `src` for the backtracker.
export CompileBacktrackWithSource(a: &Arena, p: &regexp.ParsedPattern, src: []u8): CompileError!Program from a {
    return try CompileFor(a, p, src, true)
}

/// Scans `src` in Annex B mode to pair every >=10-digit `\1..` decimal escape (which can overflow `u32` or
/// wrap `Trunc[u32]` in `prism/regexp`) 1-to-1 with its `RegNodeKind.Backref` node index in `p.nodes`.
CollectLongEscapes(a: &Arena, p: &regexp.ParsedPattern, src: []u8): OutOfMemory![]LongEscape from a {
    if src.Len() < 11 || p.flags.IsUnicode() {
        empty := try a.Slice[LongEscape](0)
        return empty[..]
    }
    var backrefs := List[u32].New(a)
    for idx in 0..p.nodes.Len() {
        if p.nodes[idx].kind == regexp.RegNodeKind.Backref {
            try backrefs.Push(Trunc[u32](Cast[u64](idx)))
        }
    }
    if backrefs.Len() == 0 {
        empty := try a.Slice[LongEscape](0)
        return empty[..]
    }
    var out := List[LongEscape].New(a)
    var in_class := false
    var i := 0
    var br_i := 0
    for i < src.Len() && br_i < backrefs.Len() {
        c := src[i]
        if c == 0x5C {
            // '\\'
            if i + 1 >= src.Len() {
                break
            }
            nxt := src[i + 1]
            if !in_class && nxt >= 0x31 && nxt <= 0x39 {
                start := i + 1
                var j := start
                for j < src.Len() && src[j] >= 0x30 && src[j] <= 0x39 {
                    j += 1
                }
                if j - start >= 10 {
                    try out.Push(LongEscape(
                        node_idx: backrefs.Items()[br_i],
                        start: Trunc[u32](Cast[u64](start)),
                        len: Trunc[u32](Cast[u64](j - start)),
                    ))
                }
                br_i += 1
                i = j
                continue
            }
            i += 2
            continue
        }
        if c == 0x5B && !in_class {
            in_class = true
        } else if c == 0x5D && in_class {
            in_class = false
        }
        i += 1
    }
    res := try a.Slice[LongEscape](out.Len())
    res.CopyFrom(out.Items())
    return res[..]
}

/// One compile of `p` for the automaton (`bt` false) or the backtracker.
CompileFor(a: &Arena, p: &regexp.ParsedPattern, src: []u8, bt: bool): CompileError!Program from a {
    var scratch := try a.Sub()
    defer scratch.Free()
    long_escapes := try CollectLongEscapes(&scratch, p, src)
    t := Tree(nodes: p.nodes, children: p.children)
    var c := Comp(
        a: &scratch,
        insts: List[Inst].New(&scratch),
        sets: List[Set].New(&scratch),
        ranges: List[Range].New(&scratch),
        bytes: List[u8].New(&scratch),
        pool: List[u32].New(&scratch),
        regs: 0,
        pend: List[u32].New(&scratch),
        tmp: List[Range].New(&scratch),
        tmp2: List[Range].New(&scratch),
        cps: List[u32].New(&scratch),
        folds: if UsesIgnoreCase(p) { try Folds.New(&scratch, p.flags.IsUnicode()) } else { try Folds.Empty(&scratch) },
        t: t,
        items: p.class_items,
        strings: p.class_strings,
        named: p.named_groups,
        captures: p.capture_count,
        flags: p.flags,
        max: if p.flags.IsUnicode() { MaxCodePoint } else { MaxUnit },
        src: src,
        long_escapes: long_escapes,
        bt: bt,
        refused: false,
        cache: [0; CacheLen],
        cache_fold: false,
    )
    _ = try c.Emit(OpFail, 0, 0, 0)
    try c.Next(OpSave, 0, 0)
    try c.Node(p.root, Mods(icase: p.flags.ignore_case, multiline: p.flags.multiline, dot_all: p.flags.dot_all, back: false))
    try c.Next(OpSave, 1, 0)
    _ = try c.Emit(OpMatch, 0, 0, 0)
    if bt && c.insts.Len() > MaxBacktrackInsts {
        fail TooLarge
    }
    // The program is copied out of the scratch arena, where compiling left grown lists behind; a refused one keeps
    // nothing.
    keep := bt || (!c.refused && c.insts.Len() * Cast[int](2 * (p.capture_count + 1)) <= MaxSlab)
    insts := try a.Slice[Inst](if keep { c.insts.Len() } else { 0 })
    sets := try a.Slice[Set](if keep { c.sets.Len() } else { 0 })
    ranges := try a.Slice[Range](if keep { c.ranges.Len() } else { 0 })
    bytes := try a.Slice[u8](if keep { c.bytes.Len() } else { 0 })
    pool := try a.Slice[u32](if keep { c.pool.Len() } else { 0 })
    if keep {
        insts.CopyFrom(c.insts.Items())
        sets.CopyFrom(c.sets.Items())
        ranges.CopyFrom(c.ranges.Items())
        bytes.CopyFrom(c.bytes.Items())
        pool.CopyFrom(c.pool.Items())
    }
    return Program(
        engine: if keep { if bt { Engine.Backtrack } else { Engine.Automaton } } else { Engine.Backtrack },
        flags: p.flags,
        slots: 2 * (p.capture_count + 1),
        insts: insts[..],
        sets: sets[..],
        ranges: ranges[..],
        bytes: bytes[..],
        pool: pool[..],
        regs: c.regs,
        start: 1,
        analysis: try Analyze(a, &t, p.root, p.flags),
    )
}

Comp.Pc(&self): u32 {
    return Trunc[u32](self.insts.Len())
}

/// Appends an instruction and returns its pc; past `MaxInsts` an automaton's pattern is refused.
Comp.Emit(mut self, op: u8, x: u32, y: u32, z: u32): OutOfMemory!u32 {
    pc := self.Pc()
    if !self.bt && self.insts.Len() >= MaxInsts {
        self.refused = true
    }
    try self.insts.Push(Inst(op: op, x: x, y: y, z: z))
    return pc
}

/// Appends an instruction that goes on to the next pc.
Comp.Next(mut self, op: u8, x: u32, z: u32): OutOfMemory!void {
    _ = try self.Emit(op, x, self.Pc() + 1, z)
}

/// A new backtracker register.
Comp.Reg(mut self): u32 {
    r := self.regs
    self.regs += 1
    return r
}

/// Compiles node `i` under modifiers `m`; its exit is the next pc.
// ECMA-262 22.2.2 Pattern Semantics (sec-pattern-semantics): each kind's CompileSubpattern, CompileAtom or
// CompileAssertion as a program fragment.
Comp.Node(mut self, i: u32, m: Mods): OutOfMemory!void {
    if self.refused || (self.bt && self.insts.Len() > MaxBacktrackInsts) {
        return
    }
    n := self.t.nodes[Cast[int](i)]
    match n.kind {
        .Empty {}
        .Sequence {
            try self.Sequence(n, m)
        }
        .Disjunction {
            try self.Alternatives(n, m)
        }
        .Literal {
            try self.Unit(n.val, m)
        }
        .Dot {
            try self.SetOp(try self.DotSet(m.dot_all), m)
        }
        .AnchorStart {
            try self.Next(OpAssert, if m.multiline { AssertBeginLine } else { AssertBegin }, 0)
        }
        .AnchorEnd {
            try self.Next(OpAssert, if m.multiline { AssertEndLine } else { AssertEnd }, 0)
        }
        .WordBoundary {
            try self.Next(OpAssert, if self.WordFold(m) { AssertWordFold } else { AssertWord }, 0)
        }
        .NonWordBoundary {
            try self.Next(OpAssert, if self.WordFold(m) { AssertNotWordFold } else { AssertNotWord }, 0)
        }
        .BuiltinClass {
            try self.SetOp(try self.EscapeSet(n.val, m), m)
        }
        .CharClass {
            try self.Class(n, m)
        }
        .UnicodeProp {
            try self.PropertyAtom(n, m)
        }
        .Quantifier {
            if self.bt {
                try self.Loop(n, m)
            } else {
                try self.Repeat(n, m)
            }
        }
        .CaptureGroup {
            // 22.2.2.7 Atom :: `(` GroupSpecifier Disjunction `)`: the group's start and end in its two slots; in
            // the backward direction the end is reached first (CaptureRange(ye, xe), step 3.b).
            first := if m.back { 2 * n.val + 1 } else { 2 * n.val }
            try self.Next(OpSave, first, 0)
            try self.Node(n.aux_a, m)
            try self.Next(OpSave, first ^ 1, 0)
        }
        .NonCaptureGroup {
            body := if IsModifierGroup(n) { m.With(n.aux_a, n.aux_b) } else { m }
            try self.Node(n.val, body)
        }
        .Lookaround {
            // The automaton takes no lookaround.
            if !self.bt {
                self.refused = true
                return
            }
            try self.Look(n, m)
        }
        .Backref | .NamedBackref {
            try self.Backref(i, n, m)
        }
    }
}

/// 22.2.2.3 Alternative :: Alternative Term: the terms in order, or from the last in the backward direction
/// (CompileSubpattern's MatchSequence with `backward`).
Comp.Sequence(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    if m.back {
        var k := n.aux_b
        for k > 0 {
            k -= 1
            try self.Node(self.t.Child(n, k), m)
        }
        return
    }
    var k: u32 = 0
    for k < n.aux_b {
        // The backtracker compares a run of literals at once (`OpString`).
        k += try self.Run(n, k, m)
    }
}

/// 22.2.2.2 Disjunction :: Alternative `|` Disjunction: each alternative but the last behind a split that prefers
/// it; the jumps out of the alternatives are chained through their `x` and patched to the end.
Comp.Alternatives(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    var chain := FailPc
    for k in 0..n.aux_b {
        child := self.t.Child(n, k)
        if k + 1 == n.aux_b {
            try self.Node(child, m)
            break
        }
        split := try self.Emit(OpSplit, self.Pc() + 1, 0, 0)
        try self.Node(child, m)
        chain = try self.Emit(OpJmp, chain, 0, 0)
        self.insts[Cast[int](split)].y = self.Pc()
    }
    self.PatchChain(chain, self.Pc())
}

/// Points every jump of `chain` (linked through `x`, ending at `FailPc`) at `to`.
Comp.PatchChain(mut self, chain: u32, to: u32) {
    var at := chain
    for at != FailPc {
        next := self.insts[Cast[int](at)].x
        self.insts[Cast[int](at)].x = to
        at = next
    }
}

/// One unit (22.2.2.7.3 CharacterSetMatcher over the one-unit set): with `i` the set of the units that canonicalize
/// as it does.
Comp.Unit(mut self, c: u32, m: Mods): OutOfMemory!void {
    if !m.icase {
        try self.Next(if m.back { OpCharBack } else { OpChar }, c, 0)
        return
    }
    if c < 0x80 && (c | 0x20) >= 0x61 && (c | 0x20) <= 0x7A {
        // An ASCII letter's set is cached; `k` and `s` with `u` or `v` also hold U+212A and U+017F.
        slot := CacheFold + Cast[int]((c | 0x20) - 0x61)
        if self.cache[slot] == 0 {
            var rs := List[Range].New(self.a)
            try self.folds.AddOrbit(mut rs, c)
            self.cache[slot] = try self.StoreSet(mut rs) + 1
        }
        try self.SetOp(self.cache[slot] - 1, m)
        return
    }
    if self.folds.Alone(c) {
        try self.Next(if m.back { OpCharBack } else { OpChar }, c, 0)
        return
    }
    var rs := List[Range].New(self.a)
    try self.folds.AddOrbit(mut rs, c)
    try self.SetOp(try self.StoreSet(mut rs), m)
}

/// True when `i` applies anywhere in `p`: its flags, or a modifier group that adds it.
UsesIgnoreCase(p: &regexp.ParsedPattern): bool {
    if p.flags.ignore_case {
        return true
    }
    for n in p.nodes {
        if IsModifierGroup(n) && n.aux_a & ModIgnoreCase != 0 {
            return true
        }
    }
    return false
}

/// A unit in set `s`, forward or backward.
Comp.SetOp(mut self, s: u32, m: Mods): OutOfMemory!void {
    try self.Next(if m.back { OpSetBack } else { OpSet }, s, 0)
}

/// True when `\b`, `\w` and `\W` take 22.2.2.9.4's extra word characters: `i` with `u` or `v`.
Comp.WordFold(&self, m: Mods): bool {
    return m.icase && self.flags.IsUnicode()
}

/// The set of class escape `kind` (`regexp.ClassEscapeKind`'s ordinal) under `m`.
Comp.EscapeSet(mut self, kind: u32, m: Mods): OutOfMemory!u32 {
    slot := Cast[int](kind)
    fold := kind >= 4 && self.WordFold(m)
    if self.cache[slot] == 0 || (kind >= 4 && fold != self.cache_fold) {
        var rs := List[Range].New(self.a)
        try self.AddEscape(mut rs, kind, m)
        self.cache[slot] = try self.StoreSet(mut rs) + 1
        if kind >= 4 {
            self.cache_fold = fold
        }
    }
    return self.cache[slot] - 1
}

/// The set of `.` (22.2.2.7 Atom :: `.`).
Comp.DotSet(mut self, dot_all: bool): OutOfMemory!u32 {
    slot := if dot_all { CacheDot + 1 } else { CacheDot }
    if self.cache[slot] == 0 {
        var rs := List[Range].New(self.a)
        try AddDotTo(mut rs, dot_all, self.max)
        self.cache[slot] = try self.StoreSet(mut rs) + 1
    }
    return self.cache[slot] - 1
}

/// Stores set `rs` (normalized here) in the program and returns its index.
Comp.StoreSet(mut self, rs: mut List[Range]): OutOfMemory!u32 {
    NormalizeRanges(rs)
    var lo: u64 = 0
    var hi: u64 = 0
    start := Trunc[u32](self.ranges.Len())
    for r in rs.Items() {
        // Units below 0x80 go to the map, the rest to the ranges.
        var c := r.lo
        for c <= r.hi && c < 0x80 {
            if c < 64 {
                lo = lo | (u64(1) << u64(c))
            } else {
                hi = hi | (u64(1) << u64(c - 64))
            }
            c += 1
        }
        if r.hi >= 0x80 {
            try self.ranges.Push(Range(lo: if r.lo < 0x80 { 0x80 } else { r.lo }, hi: r.hi))
        }
    }
    idx := Trunc[u32](self.sets.Len())
    try self.sets.Push(Set(ascii_lo: lo, ascii_hi: hi, start: start, len: Trunc[u32](self.ranges.Len()) - start))
    return idx
}
