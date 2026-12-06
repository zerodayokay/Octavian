// Why: Tests `ParsedPattern.class_items` ordering and encoding across legacy, `u`, and `v` character classes.
// What: Unit tests covering class ranges, escapes, Annex B dashes, Unicode properties, and `v`-mode set operators and `\q{...}` string disjunctions.
// How: Parses representative patterns with `ClassOf` and inspects contiguous `ClassItem` slices directly.

/// The one CharClass node of `pattern` parsed with `flags`.
ClassOf(a: &Arena, pattern: str, flags: str): ParseError!(p: ParsedPattern, n: RegNode) from a {
    p := try Parse(a, pattern, flags)
    for n in p.nodes {
        if n.kind == RegNodeKind.CharClass {
            return (p: p, n: n)
        }
    }
    // INVARIANT TEST-CLASS-ONE: each pattern of these tests holds a class; a pattern without one fails the test.
    Assert(false)
    return (p: p, n: p.nodes[0])
}

/// True when item `i` of `p` is the units `lo .. hi`.
IsRange(p: &ParsedPattern, i: u32, lo: u32, hi: u32): bool {
    it := p.class_items[Cast[int](i)]
    return it.kind == ClassItemKind.Range && it.lo == lo && it.hi == hi
}

test "class members: ranges, escapes and Annex B dashes" (sys: &System) {
    a := sys.arena
    r1 := try ClassOf(a, "[a-c\\d_]", "")
    Assert(r1.n.aux_b == 3 && r1.n.flags == 0)
    Assert(IsRange(&r1.p, r1.n.aux_a, 0x61, 0x63))
    e := r1.p.class_items[Cast[int](r1.n.aux_a + 1)]
    Assert(e.kind == ClassItemKind.Escape && e.lo == 0)
    Assert(IsRange(&r1.p, r1.n.aux_a + 2, 0x5F, 0x5F))

    // `[^x-]`: a trailing dash is a member.
    r2 := try ClassOf(a, "[^x-]", "")
    Assert(r2.n.flags == ClassNegated && r2.n.aux_b == 2)
    Assert(IsRange(&r2.p, r2.n.aux_a + 1, 0x2D, 0x2D))

    // Annex B: `[\w-a]` is `\w`, `-` and `a`, each recorded once.
    r3 := try ClassOf(a, "[\\w-a]", "")
    Assert(r3.n.aux_b == 3)
    Assert(r3.p.class_items[Cast[int](r3.n.aux_a)].lo == 4)
    Assert(IsRange(&r3.p, r3.n.aux_a + 1, 0x2D, 0x2D))
    Assert(IsRange(&r3.p, r3.n.aux_a + 2, 0x61, 0x61))

    // Escapes give their values: `\b` is U+0008, `\x41`, octal `\101` without `u`.
    r4 := try ClassOf(a, "[\\b\\x41\\101]", "")
    Assert(IsRange(&r4.p, r4.n.aux_a, 8, 8) && IsRange(&r4.p, r4.n.aux_a + 1, 0x41, 0x41))
    Assert(IsRange(&r4.p, r4.n.aux_a + 2, 0x41, 0x41))

    // With `u` a braced escape and a pair are one code point.
    r5 := try ClassOf(a, "[\\u{1F600}-\\uD83D\\uDE4F]", "u")
    Assert(r5.n.aux_b == 1 && IsRange(&r5.p, r5.n.aux_a, 0x1F600, 0x1F64F))

    // The empty class.
    r6 := try ClassOf(a, "[]", "")
    Assert(r6.n.aux_b == 0)
}

test "class members: properties" (sys: &System) {
    a := sys.arena
    r := try ClassOf(a, "[\\p{Lu}\\P{Script=Greek}]", "u")
    Assert(r.n.aux_b == 2)
    p0 := r.p.class_items[Cast[int](r.n.aux_a)]
    Assert(p0.kind == ClassItemKind.Property && p0.hi == 0 && p0.flags == 0)
    p1 := r.p.class_items[Cast[int](r.n.aux_a + 1)]
    Assert(p1.kind == ClassItemKind.Property && p1.hi == 1 && p1.flags == 1)
}

test "class members: the v grammar's operators, nesting and strings" (sys: &System) {
    a := sys.arena
    r := try ClassOf(a, "[[a-z]--[aeiou]]", "v")
    Assert(r.n.flags & ClassOpMask == ClassSubtraction && r.n.aux_b == 2)
    lhs := r.p.class_items[Cast[int](r.n.aux_a)]
    Assert(lhs.kind == ClassItemKind.Nested && lhs.hi == 1 && IsRange(&r.p, lhs.lo, 0x61, 0x7A))
    rhs := r.p.class_items[Cast[int](r.n.aux_a + 1)]
    Assert(rhs.kind == ClassItemKind.Nested && rhs.hi == 5)

    ri := try ClassOf(a, "[\\w&&\\d]", "v")
    Assert(ri.n.flags & ClassOpMask == ClassIntersection && ri.n.aux_b == 2)

    rs := try ClassOf(a, "[\\q{abc|d|}x]", "v")
    Assert(rs.n.flags == ClassUnion && rs.n.aux_b == 2)
    s := rs.p.class_items[Cast[int](rs.n.aux_a)]
    Assert(s.kind == ClassItemKind.Strings && s.hi == 3)
    // Each alternative: its length, then its code points.
    pool := rs.p.class_strings[Cast[int](s.lo)..]
    Assert(pool[0] == 3 && pool[1] == 0x61 && pool[2] == 0x62 && pool[3] == 0x63)
    Assert(pool[4] == 1 && pool[5] == 0x64 && pool[6] == 0)
    Assert(IsRange(&rs.p, rs.n.aux_a + 1, 0x78, 0x78))

    rn := try ClassOf(a, "[^\\p{ASCII}]", "v")
    Assert(rn.n.flags & ClassNegated != 0 && rn.n.aux_b == 1)
}
