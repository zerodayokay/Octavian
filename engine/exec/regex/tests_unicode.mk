// Why: Verifies Unicode property tables, `Canonicalize` case-folding idempotence, and `v`-flag set/string compilation.
// What: Eight `test` blocks checking UCD `General_Category`, binary properties, `Script`/`Script_Extensions` against `std.text`, `Canonicalize`, and `v`-mode sets/strings.
// How: Scans all assigned Unicode code points against `std.text` and exercises both engines on compiled property and string-set patterns.

import oct_base.unicode
import std.text
/// General_Category values: the UCD short name and std.text's variant.
struct CatPair {
    name: str
    cat: text.Category
}

const Cats: [30]CatPair = [
    CatPair(name: "Lu", cat: text.Category.UppercaseLetter),
    CatPair(name: "Ll", cat: text.Category.LowercaseLetter),
    CatPair(name: "Lt", cat: text.Category.TitlecaseLetter),
    CatPair(name: "Lm", cat: text.Category.ModifierLetter),
    CatPair(name: "Lo", cat: text.Category.OtherLetter),
    CatPair(name: "Mn", cat: text.Category.NonspacingMark),
    CatPair(name: "Mc", cat: text.Category.SpacingMark),
    CatPair(name: "Me", cat: text.Category.EnclosingMark),
    CatPair(name: "Nd", cat: text.Category.DecimalNumber),
    CatPair(name: "Nl", cat: text.Category.LetterNumber),
    CatPair(name: "No", cat: text.Category.OtherNumber),
    CatPair(name: "Pc", cat: text.Category.ConnectorPunctuation),
    CatPair(name: "Pd", cat: text.Category.DashPunctuation),
    CatPair(name: "Ps", cat: text.Category.OpenPunctuation),
    CatPair(name: "Pe", cat: text.Category.ClosePunctuation),
    CatPair(name: "Pi", cat: text.Category.InitialPunctuation),
    CatPair(name: "Pf", cat: text.Category.FinalPunctuation),
    CatPair(name: "Po", cat: text.Category.OtherPunctuation),
    CatPair(name: "Sm", cat: text.Category.MathSymbol),
    CatPair(name: "Sc", cat: text.Category.CurrencySymbol),
    CatPair(name: "Sk", cat: text.Category.ModifierSymbol),
    CatPair(name: "So", cat: text.Category.OtherSymbol),
    CatPair(name: "Zs", cat: text.Category.SpaceSeparator),
    CatPair(name: "Zl", cat: text.Category.LineSeparator),
    CatPair(name: "Zp", cat: text.Category.ParagraphSeparator),
    CatPair(name: "Cc", cat: text.Category.Control),
    CatPair(name: "Cf", cat: text.Category.Format),
    CatPair(name: "Cs", cat: text.Category.Surrogate),
    CatPair(name: "Co", cat: text.Category.PrivateUse),
    CatPair(name: "Cn", cat: text.Category.Unassigned),
]

/// ECMA-262 Table 66's binary properties: the UCD name and std.text's variant.
struct PropPair {
    name: str
    prop: text.Property
}

const Props: [53]PropPair = [
    PropPair(name: "ASCII", prop: text.Property.Ascii),
    PropPair(name: "ASCII_Hex_Digit", prop: text.Property.AsciiHexDigit),
    PropPair(name: "Alphabetic", prop: text.Property.Alphabetic),
    PropPair(name: "Any", prop: text.Property.Any),
    PropPair(name: "Assigned", prop: text.Property.Assigned),
    PropPair(name: "Bidi_Control", prop: text.Property.BidiControl),
    PropPair(name: "Bidi_Mirrored", prop: text.Property.BidiMirrored),
    PropPair(name: "Case_Ignorable", prop: text.Property.CaseIgnorable),
    PropPair(name: "Cased", prop: text.Property.Cased),
    PropPair(name: "Changes_When_Casefolded", prop: text.Property.ChangesWhenCasefolded),
    PropPair(name: "Changes_When_Casemapped", prop: text.Property.ChangesWhenCasemapped),
    PropPair(name: "Changes_When_Lowercased", prop: text.Property.ChangesWhenLowercased),
    PropPair(name: "Changes_When_NFKC_Casefolded", prop: text.Property.ChangesWhenNfkcCasefolded),
    PropPair(name: "Changes_When_Titlecased", prop: text.Property.ChangesWhenTitlecased),
    PropPair(name: "Changes_When_Uppercased", prop: text.Property.ChangesWhenUppercased),
    PropPair(name: "Dash", prop: text.Property.Dash),
    PropPair(name: "Default_Ignorable_Code_Point", prop: text.Property.DefaultIgnorableCodePoint),
    PropPair(name: "Deprecated", prop: text.Property.Deprecated),
    PropPair(name: "Diacritic", prop: text.Property.Diacritic),
    PropPair(name: "Emoji", prop: text.Property.Emoji),
    PropPair(name: "Emoji_Component", prop: text.Property.EmojiComponent),
    PropPair(name: "Emoji_Modifier", prop: text.Property.EmojiModifier),
    PropPair(name: "Emoji_Modifier_Base", prop: text.Property.EmojiModifierBase),
    PropPair(name: "Emoji_Presentation", prop: text.Property.EmojiPresentation),
    PropPair(name: "Extended_Pictographic", prop: text.Property.ExtendedPictographic),
    PropPair(name: "Extender", prop: text.Property.Extender),
    PropPair(name: "Grapheme_Base", prop: text.Property.GraphemeBase),
    PropPair(name: "Grapheme_Extend", prop: text.Property.GraphemeExtend),
    PropPair(name: "Hex_Digit", prop: text.Property.HexDigit),
    PropPair(name: "IDS_Binary_Operator", prop: text.Property.IdsBinaryOperator),
    PropPair(name: "IDS_Trinary_Operator", prop: text.Property.IdsTrinaryOperator),
    PropPair(name: "ID_Continue", prop: text.Property.IdContinue),
    PropPair(name: "ID_Start", prop: text.Property.IdStart),
    PropPair(name: "Ideographic", prop: text.Property.Ideographic),
    PropPair(name: "Join_Control", prop: text.Property.JoinControl),
    PropPair(name: "Logical_Order_Exception", prop: text.Property.LogicalOrderException),
    PropPair(name: "Lowercase", prop: text.Property.Lowercase),
    PropPair(name: "Math", prop: text.Property.Math),
    PropPair(name: "Noncharacter_Code_Point", prop: text.Property.NoncharacterCodePoint),
    PropPair(name: "Pattern_Syntax", prop: text.Property.PatternSyntax),
    PropPair(name: "Pattern_White_Space", prop: text.Property.PatternWhiteSpace),
    PropPair(name: "Quotation_Mark", prop: text.Property.QuotationMark),
    PropPair(name: "Radical", prop: text.Property.Radical),
    PropPair(name: "Regional_Indicator", prop: text.Property.RegionalIndicator),
    PropPair(name: "Sentence_Terminal", prop: text.Property.SentenceTerminal),
    PropPair(name: "Soft_Dotted", prop: text.Property.SoftDotted),
    PropPair(name: "Terminal_Punctuation", prop: text.Property.TerminalPunctuation),
    PropPair(name: "Unified_Ideograph", prop: text.Property.UnifiedIdeograph),
    PropPair(name: "Uppercase", prop: text.Property.Uppercase),
    PropPair(name: "Variation_Selector", prop: text.Property.VariationSelector),
    PropPair(name: "White_Space", prop: text.Property.WhiteSpace),
    PropPair(name: "XID_Continue", prop: text.Property.XidContinue),
    PropPair(name: "XID_Start", prop: text.Property.XidStart),
]

/// Scripts sampled against std.text: Unicode 17's long names and std.text's variants.
struct ScriptPair {
    name: str
    sc: text.Script
}

const Scripts: [13]ScriptPair = [
    ScriptPair(name: "Latin", sc: text.Script.Latin),
    ScriptPair(name: "Greek", sc: text.Script.Greek),
    ScriptPair(name: "Cyrillic", sc: text.Script.Cyrillic),
    ScriptPair(name: "Han", sc: text.Script.Han),
    ScriptPair(name: "Arabic", sc: text.Script.Arabic),
    ScriptPair(name: "Common", sc: text.Script.Common),
    ScriptPair(name: "Inherited", sc: text.Script.Inherited),
    ScriptPair(name: "Hebrew", sc: text.Script.Hebrew),
    ScriptPair(name: "Devanagari", sc: text.Script.Devanagari),
    ScriptPair(name: "Hiragana", sc: text.Script.Hiragana),
    ScriptPair(name: "Katakana", sc: text.Script.Katakana),
    ScriptPair(name: "Thai", sc: text.Script.Thai),
    ScriptPair(name: "Unknown", sc: text.Script.Unknown),
]

/// The code points both versions compare on: Unicode 17 assigns them (std.text is Unicode 18, which only adds to
/// them, and they are scalars.
Compared(cn: u16, cp: u32): bool {
    return (cp < 0xD800 || cp > 0xDFFF) && !unicode.InGeneralCategory(cn, cp)
}

/// Where Unicode 18 (std.text) changed a property of a code point Unicode 17 assigns (measured by this test's
/// comparison, 2026-11-26): U+0277, U+027C, U+AB4B and U+AB4C gain uppercase mappings; U+0656, U+06E2 and U+08D3
/// become Diacritic; U+1CF5 and U+1CF6 gain Devanagari in Script_Extensions. Any other difference fails the test.
VersionChange(name: str, cp: u32): bool {
    if name == "Changes_When_Casemapped" || name == "Changes_When_Titlecased" || name == "Changes_When_Uppercased" {
        return cp == 0x277 || cp == 0x27C || cp == 0xAB4B || cp == 0xAB4C
    }
    if name == "Diacritic" {
        return cp == 0x656 || cp == 0x6E2 || cp == 0x8D3
    }
    if name == "Devanagari" {
        return cp == 0x1CF5 || cp == 0x1CF6
    }
    return false
}

/// The id of a name the tables must know.
Known(id: ?u16): u16 {
    v := id else {
        // INVARIANT TEST-REGEX-NAMES: the tests name only properties Unicode 17 has; an unknown one fails the test.
        Assert(false)
        return 0
    }
    return v
}

test "General_Category agrees with std.text on every code point Unicode 17 assigns (13 9.3)" {
    cn := Known(unicode.LookupGeneralCategory("Cn"))
    var ids: [30]u16 = [0; 30]
    for k in 0..Cats.Len() {
        ids[k] = Known(unicode.LookupGeneralCategory(Cats[k].name))
    }
    var differ := 0
    for cp in 0..0x110000 {
        u := Trunc[u32](cp)
        if !Compared(cn, u) {
            continue
        }
        tc := text.CategoryOf(Cast[char](u))
        var k := 0
        for k < Cats.Len() && Cats[k].cat != tc {
            k += 1
        }
        if k == Cats.Len() || !unicode.InGeneralCategory(ids[k], u) {
            differ += 1
        }
    }
    Assert(differ == 0)
}

test "the binary properties agree with std.text on every code point Unicode 17 assigns (13 9.3)" {
    cn := Known(unicode.LookupGeneralCategory("Cn"))
    for pp in Props {
        id := Known(unicode.LookupBinaryProperty(pp.name))
        var differ := 0
        for cp in 0..0x110000 {
            u := Trunc[u32](cp)
            if Compared(cn, u) && unicode.HasBinaryProperty(id, u) != text.Has(Cast[char](u), pp.prop) && !VersionChange(pp.name, u) {
                differ += 1
            }
        }
        Assert(differ == 0)
    }
}

test "Script and Script_Extensions agree with std.text on sampled scripts (13 9.3)" {
    cn := Known(unicode.LookupGeneralCategory("Cn"))
    for sp in Scripts {
        id := Known(unicode.LookupScript(sp.name))
        var differ := 0
        for cp in 0..0x110000 {
            u := Trunc[u32](cp)
            if !Compared(cn, u) {
                continue
            }
            c := Cast[char](u)
            if unicode.InScript(id, u) != (text.ScriptOf(c) == sp.sc) {
                differ += 1
            }
            var listed := false
            for s in text.ScriptExtensions(c) {
                listed = listed || s == sp.sc
            }
            if unicode.InScriptExtension(id, u) != listed && !VersionChange(sp.name, u) {
                differ += 1
            }
        }
        Assert(differ == 0)
    }
}

/// True when set `s` of program `p` holds exactly the ranges `rs` (`[lo, hi, ...]`, sorted, disjoint), checked at
/// every range's ends and the units just outside them.
SetIs(p: &Program, s: u32, rs: []u32): bool {
    var i := 0
    for i + 1 < rs.Len() {
        lo := rs[i]
        hi := rs[i + 1]
        if !p.InSet(s, lo) || !p.InSet(s, hi) {
            return false
        }
        if lo > 0 && (i == 0 || rs[i - 1] + 1 < lo) && p.InSet(s, lo - 1) {
            return false
        }
        if hi < MaxCodePoint && (i + 2 >= rs.Len() || rs[i + 2] > hi + 1) && p.InSet(s, hi + 1) {
            return false
        }
        i += 2
    }
    return true
}

/// The set of the first OpSet of `pattern`'s program with `flags`.
FirstSet(p: &Program): u32 {
    for ins in p.insts {
        if ins.op == OpSet {
            return ins.x
        }
    }
    // INVARIANT TEST-REGEX-SET: the tests ask only patterns that compile to a set; another fails the test.
    Assert(false)
    return 0
}

test "the engines compile each kind of property to its table (13 9.3)" (sys: &System) {
    a := sys.arena
    for t in ["\\p{Lu}", "\\p{gc=Nd}", "\\p{L}", "\\p{Script=Greek}", "\\p{scx=Grek}", "\\p{Alphabetic}", "\\p{Any}"] {
        p := try CompileText(a, t, "u")
        Assert(p.engine == Engine.Automaton)
    }
    lu := try CompileText(a, "\\p{Lu}", "u")
    Assert(SetIs(&lu, FirstSet(&lu), unicode.GeneralCategoryRanges(Known(unicode.LookupGeneralCategory("Lu")))))
    gr := try CompileText(a, "\\p{Script=Greek}", "u")
    Assert(SetIs(&gr, FirstSet(&gr), unicode.ScriptRanges(Known(unicode.LookupScript("Greek")))))
    gx := try CompileText(a, "\\p{scx=Grek}", "u")
    Assert(SetIs(&gx, FirstSet(&gx), unicode.ScriptExtensionRanges(Known(unicode.LookupScript("Greek")))))
    al := try CompileText(a, "[\\p{Alphabetic}]", "u")
    Assert(SetIs(&al, FirstSet(&al), unicode.BinaryPropertyRanges(Known(unicode.LookupBinaryProperty("Alphabetic")))))
    Assert(try Bt(a, "\\p{Lu}+", "u", "ab\u{c9}CD\u{3c3}", [2, 5][..]))
    Assert(try Bt(a, "\\P{L}", "u", "ab1", [2, 3][..]))
    Assert(try Bt(a, "[^\\p{N}\\s]+", "u", "\u{661} x2", [2, 3][..]))
    Assert(try Bt(a, "\\p{Script=Han}", "u", "a\u{4e2d}", [1, 2][..]))
    Assert(try Bt(a, "\\p{scx=Hira}", "u", "a\u{30fc}", [1, 2][..]))
}

test "Canonicalize: simple case folding with u, the uppercase mapping without (22.2.2.7.3)" (sys: &System) {
    a := sys.arena
    // C (common) folds, both ways and in classes.
    Assert(try Bt(a, "\u{e9}", "i", "\u{c9}", [0, 1][..]))
    Assert(try Bt(a, "[\u{c0}-\u{c5}]", "iu", "\u{e3}", [0, 1][..]))
    // S (simple) folds hold with `u`: U+1E9E folds to U+00DF; without `u` neither's uppercase is the other.
    Assert(try Bt(a, "\u{df}", "iu", "\u{1e9e}", [0, 1][..]))
    Assert(try Bt(a, "\u{df}", "i", "\u{1e9e}", Miss[..]))
    // F (full) folds are not taken: U+00DF never matches "ss".
    Assert(try Bt(a, "\u{df}", "iu", "ss", Miss[..]))
    // T (Turkic) folds are not taken.
    Assert(try Bt(a, "i", "iu", "\u{130}", Miss[..]))
    Assert(try Bt(a, "I", "iu", "\u{131}", Miss[..]))
    // U+017F and U+212A fold to ASCII with `u`; without it no non-ASCII unit canonicalizes to an ASCII one.
    Assert(try Bt(a, "s", "iu", "\u{17f}", [0, 1][..]))
    Assert(try Bt(a, "[a-z]", "iu", "\u{212a}", [0, 1][..]))
    Assert(try Bt(a, "s", "i", "\u{17f}", Miss[..]))
    Assert(try Bt(a, "k", "i", "\u{212a}", Miss[..]))
    // A one-to-many uppercase mapping leaves the unit alone without `u`: U+1F80's is U+1F08 U+0399.
    Assert(try Bt(a, "\u{1f80}", "i", "\u{1f88}", Miss[..]))
    Assert(try Bt(a, "\u{1f80}", "iu", "\u{1f88}", [0, 1][..]))
    // Titlecase and final sigma.
    Assert(try Bt(a, "\u{1c5}", "i", "\u{1c4}\u{1c6}", [0, 1][..]))
    Assert(try Bt(a, "\u{1c5}+", "iu", "\u{1c4}\u{1c6}", [0, 2][..]))
    Assert(try Bt(a, "\u{3c3}", "i", "\u{3c2}", [0, 1][..]))
    Assert(try Bt(a, "\u{3a3}", "iu", "\u{3c2}", [0, 1][..]))
    // Negated classes invert after the closure; `\P` without `v` complements before it.
    Assert(try Bt(a, "[^k]", "iu", "\u{212a}", Miss[..]))
    Assert(try Bt(a, "\\P{Ll}", "iu", "a", [0, 1][..]))
    Assert(try Bt(a, "\\P{Ll}", "iv", "aA", Miss[..]))
    // `\w` and `\b` with `i` beside `u` take U+017F and U+212A.
    Assert(try Bt(a, "\\w", "iu", "\u{17f}", [0, 1][..]))
    Assert(try Bt(a, "\\W", "iu", "\u{17f}", Miss[..]))
    Assert(try Bt(a, "\\w", "u", "\u{17f}", Miss[..]))
    Assert(try Bt(a, "a\\b", "iu", "a\u{212a}", Miss[..]))
    Assert(try Bt(a, "a\\b", "u", "a\u{212a}", [0, 1][..]))
}

test "Canonicalize is idempotent, and the extra word characters are U+017F and U+212A (22.2.2.9.4)" (sys: &System) {
    a := sys.arena
    for scf in [true, false] {
        f := try Folds.New(a, scf)
        for i in 0..f.keys.Len() {
            v := f.vals[i]
            Assert(f.Canon(f.keys[i]) == v && f.Canon(v) == v && !RangesHave(f.key_ranges, v))
        }
        var closed := List[Range].New(a)
        try f.AddClosure(mut closed, EscapeTable(4))
        NormalizeRanges(mut closed)
        var extra := List[Range].New(a)
        try SubtractRanges(mut extra, closed.Items(), EscapeTable(4))
        if scf {
            Assert(extra.Len() == 2 && extra[0].lo == 0x17F && extra[0].hi == 0x17F)
            Assert(extra[1].lo == 0x212A && extra[1].hi == 0x212A)
            Assert(IsWordFold(0x17F) && IsWordFold(0x212A) && !IsWordUnit(0x17F))
        } else {
            Assert(extra.Len() == 0)
        }
    }
}

test "the v flag's set operations, nesting and complements (22.2.2.9)" (sys: &System) {
    a := sys.arena
    Assert(try Bt(a, "[\\p{L}--[a-z]]+", "v", "ab\u{e9}C1", [2, 4][..]))
    Assert(try Bt(a, "[\\p{ASCII}&&\\p{L}]+", "v", "1ab\u{e9}", [1, 3][..]))
    Assert(try Bt(a, "[[a-z]--[aeiou]]+", "v", "aehllo", [2, 5][..]))
    Assert(try Bt(a, "[[a-z]&&[^aeiou]&&[^h]]", "v", "ahm", [2, 3][..]))
    Assert(try Bt(a, "[^[a-z]--[x]]", "v", "abx", [2, 3][..]))
    Assert(try Bt(a, "[\\d\\q{}]", "v", "a", [0, 0][..]))
    Assert(try Bt(a, "[]", "v", "a", Miss[..]))
    Assert(try Bt(a, "[^]", "v", "\n", [0, 1][..]))
    // With `i` the operands fold first and complements are within the code points that fold to themselves.
    Assert(try Bt(a, "[^a]", "iv", "A", Miss[..]))
    Assert(try Bt(a, "[\\p{Lu}--[A-Z]]", "iv", "aZ\u{e9}", [2, 3][..]))
    Assert(try Bt(a, "[\\w&&[^\\d]]+", "iv", "1\u{17f}K", [1, 3][..]))
}

test "the v flag's strings: longest first, then singles, then the empty string (22.2.2.7)" (sys: &System) {
    a := sys.arena
    Assert(try Bt(a, "[\\q{abc|ab}d]", "v", "abcx", [0, 3][..]))
    Assert(try Bt(a, "[\\q{abc|ab}d]", "v", "abx", [0, 2][..]))
    Assert(try Bt(a, "[\\q{abc|ab}d]", "v", "dab", [0, 1][..]))
    Assert(try Bt(a, "[\\q{abc|ab}--\\q{abc}]", "v", "abc", [0, 2][..]))
    Assert(try Bt(a, "[\\q{ab|cd}&&\\q{cd|ef}]", "v", "abcd", [2, 4][..]))
    Assert(try Bt(a, "[\\q{ab|cd}&&\\q{cd|ef}]", "v", "ab", Miss[..]))
    Assert(try Bt(a, "[\\q{AB|x}]+", "iv", "abXab", [0, 5][..]))
    Assert(try Bt(a, "(?<=[\\q{ab|b}])c", "v", "abc", [2, 3][..]))
    // Properties of strings: an RGI emoji ZWJ sequence is one element; a lone emoji is one too.
    Assert(try Bt(a, "^\\p{RGI_Emoji}$", "v", "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}", [0, 8][..]))
    Assert(try Bt(a, "\\p{RGI_Emoji}", "v", "x\u{1f600}", [1, 3][..]))
    Assert(try Bt(a, "[\\p{Emoji_Keycap_Sequence}--\\q{1\u{fe0f}\u{20e3}}]", "v", "1\u{fe0f}\u{20e3}#\u{fe0f}\u{20e3}", [3, 6][..]))
}
