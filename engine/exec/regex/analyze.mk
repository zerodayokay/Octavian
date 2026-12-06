// Why: Extracts static prefilter hints (`^` start anchor, literal prefix, and required byte) from parsed RegExp trees.
// What: Internal `Analyze` and spine traversal helpers (`BeginsAnchored`, `PrefixUnits`, `EncodePrefix`, `Required`).
// How: Walks the mandatory spine of sequences, non-modifier groups, and `min >= 1` quantifiers to guide fast `std.simd` prefiltering in both regex engines.

// What analysis records for the search (13 9.2): a leading `^`, the literal prefix every match starts with, and a
// byte every match contains. Each is read off the tree's mandatory spine: sequences, groups without modifiers, and
// quantifiers with min >= 1. Both engines use them.

import oct_front.prism.regexp

/// The longest prefix recorded, in bytes: enough to skip quickly, short enough to compare cheaply.
const MaxPrefix: int = 64

Analyze(a: &Arena, t: &Tree, root: u32, flags: regexp.RegexFlags): OutOfMemory!Analysis from a {
    var units := List[u32].New(a)
    if !flags.ignore_case {
        _ = try PrefixUnits(t, root, mut units)
    }
    return Analysis(
        anchored_start: !flags.multiline && BeginsAnchored(t, root),
        prefix: try EncodePrefix(a, units.Items(), flags.IsUnicode()),
        required: Required(t, root, flags.ignore_case),
    )
}

/// True when every match of node `i` starts with `^` (without `m`, so at unit 0).
BeginsAnchored(t: &Tree, i: u32): bool {
    n := t.nodes[Cast[int](i)]
    return match n.kind {
        .AnchorStart { true }
        .Sequence { n.aux_b > 0 && BeginsAnchored(t, t.Child(n, 0)) }
        .Disjunction { AllAnchored(t, n) }
        .CaptureGroup { BeginsAnchored(t, n.aux_a) }
        .NonCaptureGroup { !IsModifierGroup(n) && BeginsAnchored(t, n.val) }
        _ { false }
    }
}

AllAnchored(t: &Tree, n: regexp.RegNode): bool {
    for k in 0..n.aux_b {
        if !BeginsAnchored(t, t.Child(n, k)) {
            return false
        }
    }
    return true
}

/// Appends the literal units every match of node `i` starts with; true when the whole node is literal, so what
/// follows it extends the prefix.
PrefixUnits(t: &Tree, i: u32, out: mut List[u32]): OutOfMemory!bool {
    if out.Len() >= MaxPrefix {
        return false
    }
    n := t.nodes[Cast[int](i)]
    match n.kind {
        .Literal {
            try out.Push(n.val)
            return true
        }
        .Sequence {
            for k in 0..n.aux_b {
                if !try PrefixUnits(t, t.Child(n, k), out) {
                    return false
                }
            }
            return true
        }
        .CaptureGroup {
            return try PrefixUnits(t, n.aux_a, out)
        }
        .NonCaptureGroup {
            return !IsModifierGroup(n) && try PrefixUnits(t, n.val, out)
        }
        _ {
            return false
        }
    }
}

/// The prefix units as WTF-8 bytes, up to the first unit that is not a whole code point: a lone surrogate unit can
/// match half of a pair, which no byte search finds. Without `u` a pair's two units join into its code point.
EncodePrefix(a: &Arena, units: []u32, unicode: bool): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    var k := 0
    for k < units.Len() && out.Len() < MaxPrefix {
        var cp := units[k]
        k += 1
        if !unicode && cp >= 0xD800 && cp <= 0xDBFF && k < units.Len() && units[k] >= 0xDC00 && units[k] <= 0xDFFF {
            cp = 0x10000 + ((cp - 0xD800) << 10) + (units[k] - 0xDC00)
            k += 1
        } else if cp >= 0xD800 && cp <= 0xDFFF {
            break
        }
        try PushUtf8(mut out, cp)
    }
    return out.Done()[..]
}

PushUtf8(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

/// Ranks ASCII bytes by inverse frequency in typical JS/text subjects so `Required` picks the most selective
/// mandatory-spine literal (e.g. `@` beats `.` in email patterns, while `/` ties `:` so the rightmost `/` wins in URLs).
ByteRarity(b: u8): u8 {
    // Whitespace and very common English letters.
    if b == 0x20 || b == 0x65 || b == 0x74 || b == 0x61 || b == 0x6F || b == 0x69 || b == 0x6E || b == 0x73 || b == 0x72 {
        return 1
    }
    // Remaining lowercase letters.
    if b >= 0x61 && b <= 0x7A {
        return 2
    }
    // Digits and uppercase letters.
    if (b >= 0x30 && b <= 0x39) || (b >= 0x41 && b <= 0x5A) {
        return 3
    }
    // Common path/separator punctuation (`.`, `-`, `_`, `,`).
    if b == 0x2E || b == 0x2D || b == 0x5F || b == 0x2C {
        return 4
    }
    // Structured punctuation (`/`, `:`, `;`, `?`, `=`, `&`, `+`, `(`, `)`, `[`, `]`, `"`, `'`).
    if b == 0x2F || b == 0x3A || b == 0x3B || b == 0x3F || b == 0x3D || b == 0x26 || b == 0x2B ||
        b == 0x28 || b == 0x29 || b == 0x5B || b == 0x5D || b == 0x22 || b == 0x27 {
        return 5
    }
    // Rare symbols (`@`, `#`, `$`, `%`, `^`, `*`, `~`, `` ` ``, `{`, `}`, `|`, `\`, `<`, `>`, `!`, control chars).
    return 6
}

/// An ASCII byte every match of node `i` contains, picking the rarest byte on its mandatory spine (ties broken in favor
/// of the rightmost literal so failing searches are decided quickly), or none. With `icase` letters are skipped.
Required(t: &Tree, i: u32, icase: bool): ?u8 {
    n := t.nodes[Cast[int](i)]
    return match n.kind {
        .Literal { if n.val < 0x80 && !(icase && IsAsciiLetter(n.val)) { some(Trunc[u8](n.val)) } else { none } }
        .Sequence { BestRequired(t, n, icase) }
        .CaptureGroup { Required(t, n.aux_a, icase) }
        .NonCaptureGroup { if IsModifierGroup(n) { none } else { Required(t, n.val, icase) } }
        .Quantifier { if n.aux_a > 0 { Required(t, n.val, icase) } else { none } }
        _ { none }
    }
}

BestRequired(t: &Tree, n: regexp.RegNode, icase: bool): ?u8 {
    var best: ?u8 = none
    var best_rank: u8 = 0
    var k := n.aux_b
    for k > 0 {
        k -= 1
        if b := Required(t, t.Child(n, k), icase) {
            r := ByteRarity(b)
            if r > best_rank {
                best = some(b)
                best_rank = r
                if r == 6 {
                    return best
                }
            }
        }
    }
    return best
}

/// Computes the required mandatory-spine ASCII byte directly from parsed pattern `p` without compiling bytecode.
export RequiredByte(p: &regexp.ParsedPattern): ?u8 {
    t := Tree(nodes: p.nodes, children: p.children)
    return Required(&t, p.root, p.flags.ignore_case)
}

IsAsciiLetter(c: u32): bool {
    return (c | 0x20) >= 0x61 && (c | 0x20) <= 0x7A
}
