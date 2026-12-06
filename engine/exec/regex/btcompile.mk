// Why: Compiles backtracker-specific RegExp fragments: SIMD literal runs, backreferences, lookarounds, and Annex B decimal escapes.
// What: Internal `Comp.Run`, `Comp.LiteralAt`, `Comp.Backref`, `Comp.NamedGroups`, `Comp.LegacyDigits`, `Comp.LegacyDigitBytes`, and `Comp.Look`.
// How: Coalesces adjacent whole-code-point literals into `OpString` runs and emits backward/lookaround/backref instructions only valid in the backtracking VM.

import oct_front.prism.regexp

/// Compiles the term at child `k` of Sequence `n` (forward); returns how many children it took. The backtracker
/// takes a run of two or more literals that are whole code points as one `OpString`, compared with std.simd.
Comp.Run(mut self, n: regexp.RegNode, k: u32, m: Mods): OutOfMemory!u32 {
    child := self.t.Child(n, k)
    if !self.bt || m.icase {
        try self.Node(child, m)
        return 1
    }
    start := self.bytes.Len()
    var j := k
    for j < n.aux_b {
        cp := self.LiteralAt(n, j) else {
            break
        }
        var whole := cp
        var took: u32 = 1
        if cp >= 0xD800 && cp <= 0xDBFF && !self.flags.IsUnicode() {
            // Without `u` a pair is two literals: joined, its four bytes match only where the pair starts.
            lo := self.LiteralAt(n, j + 1) else {
                break
            }
            if lo < 0xDC00 || lo > 0xDFFF {
                break
            }
            whole = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
            took = 2
        } else if cp >= 0xD800 && cp <= 0xDFFF {
            // A lone surrogate can match half of a pair, which no byte comparison finds.
            break
        }
        try PushUtf8(mut self.bytes, whole)
        j += took
    }
    if j - k < 2 {
        self.bytes.Truncate(start)
        try self.Node(child, m)
        return 1
    }
    _ = try self.Emit(OpString, Trunc[u32](start), self.Pc() + 1, Trunc[u32](self.bytes.Len() - start))
    return j - k
}

/// The unit of child `j` of Sequence `n` when it is a Literal.
Comp.LiteralAt(&self, n: regexp.RegNode, j: u32): ?u32 {
    if j >= n.aux_b {
        return none
    }
    c := self.t.nodes[Cast[int](self.t.Child(n, j))]
    if c.kind != regexp.RegNodeKind.Literal {
        return none
    }
    return some(c.val)
}

/// A backreference (22.2.2.7 Atom :: `\` AtomEscape, DecimalEscape and `k` GroupName; BackreferenceMatcher).
// ECMA-262 22.2.2.7.2 BackreferenceMatcher (sec-backreference-matcher)
Comp.Backref(mut self, node_idx: u32, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    if n.kind == regexp.RegNodeKind.Backref && !self.flags.IsUnicode() {
        // Check >=10-digit source escapes first (guards against u32 truncation/wrap in prism/regexp, e.g. \4294967296).
        for esc in self.long_escapes {
            if esc.node_idx == node_idx {
                s := Cast[int](esc.start)
                e := s + Cast[int](esc.len)
                if e <= self.src.Len() && e > s {
                    try self.LegacyDigitBytes(self.src[s..e], m)
                    return
                }
            }
        }
        if n.val > self.captures {
            // B.1.2: a DecimalEscape past the group count is a legacy octal escape or identity escapes.
            try self.LegacyDigits(node_idx, n.val, m)
            return
        }
    }
    // The automaton takes no backreference.
    if !self.bt {
        self.refused = true
        return
    }
    // 1. Let ns be the group numbers the backreference names: one for `\N`, every group of the name for `\k`
    // (duplicate names in alternatives; at most one of them takes part).
    start := Trunc[u32](self.pool.Len())
    if n.kind == regexp.RegNodeKind.Backref {
        try self.pool.Push(n.val)
    } else {
        try self.NamedGroups(n.val)
    }
    count := Trunc[u32](self.pool.Len()) - start
    var flags: u32 = 0
    if m.icase {
        flags = 2
    }
    if m.back {
        flags = flags | 1
    }
    try self.Next(OpBackref, start, (count << 2) | flags)
}

/// Pushes every group sharing group `idx`'s name to the pool, in source order.
Comp.NamedGroups(mut self, idx: u32): OutOfMemory!void {
    var name := ""
    for g in self.named {
        if g.index == idx {
            name = g.name
            break
        }
    }
    for g in self.named {
        if g.name == name {
            try self.pool.Push(g.index)
        }
    }
}

/// B.1.2's reading of `\` followed by the decimal digits of `val` when they name no group: a LegacyOctalEscapeSequence
/// (one to three octal digits, three only from `\0` to `\3`) or, from `8` or `9`, an IdentityEscape, then the rest
/// of the digits as themselves.
// ECMA-262 B.1.2 Regular Expressions Patterns, CharacterEscape (sec-regular-expressions-patterns)
Comp.LegacyDigits(mut self, node_idx: u32, val: u32, m: Mods): OutOfMemory!void {
    if val == 0xFFFF_FFFF {
        // Look up the exact >10-digit source slice recorded by `CompileWithSource`.
        for esc in self.long_escapes {
            if esc.node_idx == node_idx {
                s := Cast[int](esc.start)
                e := s + Cast[int](esc.len)
                if e <= self.src.Len() && e > s {
                    try self.LegacyDigitBytes(self.src[s..e], m)
                    return
                }
            }
        }
        _ = try self.Emit(OpJmp, FailPc, 0, 0)
        return
    }
    var ds: [10]u32 = [0; 10]
    var n := 0
    var v := val
    for v > 0 {
        ds[n] = v % 10
        v /= 10
        n += 1
    }
    // The digits, most significant first.
    var digits: [10]u32 = [0; 10]
    for i in 0..n {
        digits[i] = ds[n - 1 - i]
    }
    var units: [10]u32 = [0; 10]
    var count := 0
    var i := 0
    if digits[0] <= 7 {
        // LegacyOctalEscapeSequence: ZeroToThree OctalDigit OctalDigit, FourToSeven OctalDigit, or one digit.
        most := if digits[0] <= 3 { 3 } else { 2 }
        var o := digits[0]
        i = 1
        for i < most && i < n && digits[i] <= 7 {
            o = o * 8 + digits[i]
            i += 1
        }
        units[0] = o
    } else {
        // IdentityEscape: `8` or `9` itself.
        units[0] = 0x30 + digits[0]
        i = 1
    }
    count = 1
    for i < n {
        units[count] = 0x30 + digits[i]
        count += 1
        i += 1
    }
    // A sequence of atoms: the last first in the backward direction.
    for k in 0..count {
        try self.Unit(if m.back { units[count - 1 - k] } else { units[k] }, m)
    }
}

/// Emits Annex B B.1.2 `LegacyOctalEscapeSequence` / `IdentityEscape` atoms for arbitrarily long (>10-digit)
/// decimal escape byte slices `digits` (`'0'..'9'`).
Comp.LegacyDigitBytes(mut self, digits: []u8, m: Mods): OutOfMemory!void {
    n := digits.Len()
    d0 := u32(digits[0] - 0x30)
    var first_unit: u32 = 0
    var rest_start := 1
    if d0 <= 7 {
        most := if d0 <= 3 { 3 } else { 2 }
        var o := d0
        var i := 1
        for i < most && i < n && digits[i] <= 0x37 {
            o = o * 8 + u32(digits[i] - 0x30)
            i += 1
        }
        first_unit = o
        rest_start = i
    } else {
        first_unit = u32(digits[0])
        rest_start = 1
    }
    if !m.back {
        try self.Unit(first_unit, m)
        for k in rest_start..n {
            try self.Unit(u32(digits[k]), m)
        }
        return
    }
    var k := n
    for k > rest_start {
        k -= 1
        try self.Unit(u32(digits[k]), m)
    }
    try self.Unit(first_unit, m)
}

/// A lookaround (22.2.2.4 Assertion :: `(?=`, `(?!`, `(?<=`, `(?<!`): its body runs forward, or backward for a
/// lookbehind, and once it matched its choices are gone (the body's matcher is called with a continuation that
/// always succeeds); a negative one succeeds where its body fails, with the captures as they were.
// ECMA-262 22.2.2.4 CompileAssertion, lookaround productions (sec-compileassertion)
Comp.Look(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    negative := n.flags & 1 == 0
    behind := n.flags & 2 != 0
    reg := self.Reg()
    info := Trunc[u32](self.pool.Len())
    try self.pool.Push(reg)
    try self.pool.Push(0)
    try self.pool.Push(if negative { 1 } else { 0 })
    try self.Next(OpLook, info, 0)
    body := Mods(icase: m.icase, multiline: m.multiline, dot_all: m.dot_all, back: behind)
    try self.Node(n.val, body)
    _ = try self.Emit(OpLookEnd, info, 0, 0)
    // The continuation, where the lookaround's caller goes on.
    self.pool[Cast[int](info + 1)] = self.Pc()
}
