// Why: Tests RegExp flag validation, ECMA-262 / Annex B grammar productions, Unicode property escapes, and static early errors.
// What: `CheckRegexErr` and unit tests for `Layer`, `ParseFlags`, valid grammar productions, and planted invalid-pattern error kinds.
// How: Asserts exact `RegexErrorKind` matches for each early-error rule without panicking.

CheckRegexErr(a: &Arena, pattern: str, flags: str, want: RegexErrorKind): bool {
    _ = Parse(a, pattern, flags) else e {
        match e {
            RegexParseError(kind: k, pos: _) {
                return k == want
            }
            _ {
                return false
            }
        }
    }
    return false
}

test "regexp layer and flag parsing" {
    Assert(Layer() >= 2)
    f := ParseFlags("dgimsuy").Must()
    Assert(f.has_indices && f.global && f.ignore_case && f.multiline && f.dot_all && f.unicode && !f.unicode_sets && f.sticky)
    fv := ParseFlags("dgimsvy").Must()
    Assert(fv.unicode_sets && !fv.unicode && fv.IsUnicode())

    // Flag early errors: unknown, duplicate, incompatible u+v
    _ = ParseFlags("z") else e {
        match e {
            RegexParseError(kind: k, pos: _) { Assert(k == RegexErrorKind.InvalidFlag) }
        }
        RegexFlags.Empty()
    }
    _ = ParseFlags("gg") else e {
        match e {
            RegexParseError(kind: k, pos: _) { Assert(k == RegexErrorKind.DuplicateFlag) }
        }
        RegexFlags.Empty()
    }
    _ = ParseFlags("uv") else e {
        match e {
            RegexParseError(kind: k, pos: _) { Assert(k == RegexErrorKind.IncompatibleFlags) }
        }
        RegexFlags.Empty()
    }
}

test "regexp 13 9.1 grammar productions valid cases" (sys: &System) {
    a := sys.arena

    // Empty, disjunction, anchors, boundaries, quantifiers, lazy quantifiers
    _ = try Parse(a, "", "")
    _ = try Parse(a, "^foo|bar$|^\\b\\B$", "gms")
    _ = try Parse(a, "a*b+?c??d{3}e{2,}f{2,5}g{0,0}?", "")
    _ = try Parse(a, "a{100000000000000000000,100000000000000000001}", "u")

    // Groups, lookahead, lookbehind, backreferences
    p1 := try Parse(a, "(a)(?:b)(?<name>c)(?=d)(?!e)(?<=f)(?<!g)\\1\\k<name>", "u")
    Assert(p1.capture_count == 2)
    Assert(p1.named_groups.Len() == 1)
    Assert(p1.named_groups[0].name == "name")
    Assert(p1.named_groups[0].index == 2)

    // Forward backreference in u/v mode
    _ = try Parse(a, "\\1(a)", "u")
    _ = try Parse(a, "\\k<x>(?<x>a)", "u")

    // Duplicate named capture groups in disjoint alternatives (including nested & escaped names)
    p2 := try Parse(a, "(?<a>x)|(?<\\u0061>y)", "u")
    Assert(p2.capture_count == 2)
    _ = try Parse(a, "(?:(?<a>x)|(?<a>y))(?<b>z)", "v")
    _ = try Parse(a, "(?<a>(?<b>1)|(?<c>2))|(?<a>(?<c>3))", "u")
    _ = try Parse(a, "(?<\\uD835\\uDC00>x)", "u")

    // Pattern modifiers (?ims-ims:...)
    _ = try Parse(a, "(?i:abc)(?-i:DEF)(?ms-i:^.$)", "i")
    _ = try Parse(a, "(?-ims:foo)", "ims")

    // Unicode escapes, surrogate pairs, character classes in u mode
    _ = try Parse(a, "\\u{1F600}\\uD83D\\uDE00\\x41\\cA\\0", "u")
    _ = try Parse(a, "[\\uD800\\uDC00-\\uD800\\uDFFF]", "u")
    _ = try Parse(a, "[]", "u")
    _ = try Parse(a, "[a-z\\d\\w\\s\\-\\/]", "u")
    _ = try Parse(a, "[^]", "u")

    // Unicode property escapes against `oct_base.unicode`
    _ = try Parse(a, "\\p{Letter}\\P{gc=Decimal_Number}\\p{sc=Greek}\\p{Script_Extensions=Latin}\\p{ASCII}", "u")
    _ = try Parse(a, "[\\p{Alphabetic}&&\\p{ASCII}]", "v")

    // v mode: set operations (--, &&), nested [...], \q{...}, properties of strings
    _ = try Parse(a, "[[a-z]--[aeiou]]", "v")
    _ = try Parse(a, "[a-z--m--n]", "v")
    _ = try Parse(a, "[\\p{Decimal_Number}&&[0-5]&&[2-9]]", "v")
    _ = try Parse(a, "[\\p{Basic_Emoji}\\p{RGI_Emoji}\\q{abc|def|}]", "v")
    _ = try Parse(a, "[^\\q{a}]", "v")
    _ = try Parse(a, "[^\\p{Basic_Emoji}&&\\p{ASCII}]", "v")
    _ = try Parse(a, "[\\-\\(\\)\\[\\]\\{\\}\\/\\\\\\|\\&\\!\\^\\~]", "v")
    _ = try Parse(a, "[^^]", "v")
    _ = try Parse(a, "[\\--a]", "v")
    _ = try Parse(a, "[\\---a]", "v")

    // Annex B legacy mode allowances
    _ = try Parse(a, "{a}{1, 2}[]a", "")
    _ = try Parse(a, "(?=a)+", "")
    _ = try Parse(a, "\\a\\p\\P\\k\\k<none>\\c1\\x1\\u1\\u{3}\\077\\377\\99", "")
    _ = try Parse(a, "[a-\\d][\\c1][\\07][a-]", "")
    _ = try Parse(a, "[--a]", "")
}

test "regexp early errors: one planted invalid pattern per rule" (sys: &System) {
    a := sys.arena

    // Flags
    Assert(CheckRegexErr(a, "a", "q", RegexErrorKind.InvalidFlag))
    Assert(CheckRegexErr(a, "a", "ii", RegexErrorKind.DuplicateFlag))
    Assert(CheckRegexErr(a, "a", "uv", RegexErrorKind.IncompatibleFlags))

    // Group names & duplicates
    Assert(CheckRegexErr(a, "(?<>a)", "u", RegexErrorKind.EmptyGroupName))
    Assert(CheckRegexErr(a, "(?<1a>a)", "u", RegexErrorKind.InvalidGroupName))
    Assert(CheckRegexErr(a, "(?<a>x)(?<a>y)", "u", RegexErrorKind.DuplicateGroupName))
    Assert(CheckRegexErr(a, "(?<a>(?<a>x))", "u", RegexErrorKind.DuplicateGroupName))
    Assert(CheckRegexErr(a, "((?<a>x)|b)(?<a>y)", "v", RegexErrorKind.DuplicateGroupName))
    Assert(CheckRegexErr(a, "(?<a>x)(?<\\u0061>y)", "", RegexErrorKind.DuplicateGroupName))

    // Modifiers
    Assert(CheckRegexErr(a, "(?g:a)", "u", RegexErrorKind.InvalidModifierFlags))
    Assert(CheckRegexErr(a, "(?-:a)", "u", RegexErrorKind.InvalidModifierFlags))
    Assert(CheckRegexErr(a, "(?ii:a)", "u", RegexErrorKind.InvalidModifierFlags))
    Assert(CheckRegexErr(a, "(?i-i:a)", "u", RegexErrorKind.InvalidModifierFlags))
    Assert(CheckRegexErr(a, "(?i-m-s:a)", "u", RegexErrorKind.InvalidModifierFlags))
    Assert(CheckRegexErr(a, "(?i)", "u", RegexErrorKind.InvalidModifierFlags))

    // Parens & classes termination
    Assert(CheckRegexErr(a, "a)", "", RegexErrorKind.UnmatchedCloseParen))
    Assert(CheckRegexErr(a, "(a", "", RegexErrorKind.UnterminatedGroup))
    Assert(CheckRegexErr(a, "[abc", "", RegexErrorKind.UnterminatedClass))

    // Quantifiers & assertions
    Assert(CheckRegexErr(a, "*a", "", RegexErrorKind.QuantifierWithoutAtom))
    Assert(CheckRegexErr(a, "{2}", "", RegexErrorKind.QuantifierWithoutAtom))
    Assert(CheckRegexErr(a, "a**", "", RegexErrorKind.NestedQuantifier))
    Assert(CheckRegexErr(a, "a{1}{2}", "", RegexErrorKind.NestedQuantifier))
    Assert(CheckRegexErr(a, "a{5,2}", "u", RegexErrorKind.InvalidQuantifierRange))
    Assert(CheckRegexErr(a, "a{100000000000000000001,100000000000000000000}", "u", RegexErrorKind.InvalidQuantifierRange))
    Assert(CheckRegexErr(a, "(?=a)+", "u", RegexErrorKind.UnquantifiableAssertion))
    Assert(CheckRegexErr(a, "(?<=a)+", "", RegexErrorKind.UnquantifiableAssertion))
    Assert(CheckRegexErr(a, "^+", "", RegexErrorKind.UnquantifiableAssertion))

    // Lone syntax chars in u/v mode
    Assert(CheckRegexErr(a, "{a}", "u", RegexErrorKind.LoneQuantifierBracket))
    Assert(CheckRegexErr(a, "}", "u", RegexErrorKind.LoneQuantifierBracket))
    Assert(CheckRegexErr(a, "]", "u", RegexErrorKind.LoneCloseBracket))

    // Escapes & backreferences
    Assert(CheckRegexErr(a, "a\\", "", RegexErrorKind.TrailingBackslash))
    Assert(CheckRegexErr(a, "\\a", "u", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\01", "u", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\c1", "u", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\x4", "u", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\u{110000}", "u", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\k(?<a>x)", "", RegexErrorKind.InvalidEscape))
    Assert(CheckRegexErr(a, "\\2(a)", "u", RegexErrorKind.InvalidBackreference))
    Assert(CheckRegexErr(a, "\\k<missing>(?<a>a)", "", RegexErrorKind.InvalidBackreference))
    Assert(CheckRegexErr(a, "\\k<missing>", "u", RegexErrorKind.InvalidBackreference))

    // Unicode properties & v-mode set rules
    Assert(CheckRegexErr(a, "\\p{Not_A_Property}", "u", RegexErrorKind.InvalidUnicodeProperty))
    Assert(CheckRegexErr(a, "\\p{gc=Not_A_GC}", "u", RegexErrorKind.InvalidUnicodeProperty))
    Assert(CheckRegexErr(a, "\\p{Basic_Emoji}", "u", RegexErrorKind.StringPropInUnicodeMode))
    Assert(CheckRegexErr(a, "\\P{Basic_Emoji}", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[^\\p{RGI_Emoji}]", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[^\\q{ab}]", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[^\\q{}]", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[^[\\p{Basic_Emoji}]]", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[z-a]", "u", RegexErrorKind.InvalidClassRange))
    Assert(CheckRegexErr(a, "[a-\\d]", "u", RegexErrorKind.InvalidClassRange))
    Assert(CheckRegexErr(a, "[😀-😃]", "", RegexErrorKind.InvalidClassRange))
    Assert(CheckRegexErr(a, "[a&&b--c]", "v", RegexErrorKind.MixedClassOperators))
    Assert(CheckRegexErr(a, "[a[b]&&c]", "v", RegexErrorKind.MixedClassOperators))
    Assert(CheckRegexErr(a, "[a&&bc]", "v", RegexErrorKind.MixedClassOperators))
    Assert(CheckRegexErr(a, "[!!]", "v", RegexErrorKind.DoublePunctuatorInClass))
    Assert(CheckRegexErr(a, "[a^^b]", "v", RegexErrorKind.DoublePunctuatorInClass))
    Assert(CheckRegexErr(a, "[a(b)]", "v", RegexErrorKind.UnescapedSyntaxCharInClass))
    Assert(CheckRegexErr(a, "[a-]", "v", RegexErrorKind.InvalidClassRange))
    Assert(CheckRegexErr(a, "[--a]", "v", RegexErrorKind.InvalidClassSetOperand))
    Assert(CheckRegexErr(a, "[a&&]", "v", RegexErrorKind.InvalidClassSetOperand))
    Assert(CheckRegexErr(a, "[\\q{unclosed", "v", RegexErrorKind.InvalidStringDisjunction))
    Assert(CheckRegexErr(a, "[\\q{unclosed]", "v", RegexErrorKind.UnescapedSyntaxCharInClass))

    // Deep nesting guard (G1: PatternTooDeep without stack overflow)
    var deep := List[u8].New(a)
    for _ in 0..1030 {
        try deep.Push(0x28) // '('
    }
    for _ in 0..1030 {
        try deep.Push(0x29) // ')'
    }
    deep_str := str.From(deep.Done()[..]).Must()
    Assert(CheckRegexErr(a, deep_str, "", RegexErrorKind.PatternTooDeep))

    // Validate helper & v-mode string disjunction single-char vs multi-char negation
    try Validate(a, "(?<a_1>x)(?<b$2>y)\\k<a_1>\\k<b$2>", "u")
    try Validate(a, "[^\\q{a|b}]", "v")
    try Validate(a, "[\\_\\q{\\_}]", "v")
    try Validate(a, "[a--&]", "v")
    Assert(CheckRegexErr(a, "[^\\q{a|ab}]", "v", RegexErrorKind.NegatedStringProp))
    Assert(CheckRegexErr(a, "[a&&&]", "v", RegexErrorKind.InvalidClassSetOperand))
    Assert(CheckRegexErr(a, "[a&&&b]", "v", RegexErrorKind.InvalidClassSetOperand))
    Assert(CheckRegexErr(a, "(?<=a){2}", "", RegexErrorKind.UnquantifiableAssertion))
    Assert(CheckRegexErr(a, "a{2,1}", "", RegexErrorKind.InvalidQuantifierRange))

    // WTF-8 raw bytes with lone surrogate validate cleanly via ParseBytesWithFlags
    lone_surr: [3]u8 = [0xED, 0xA0, 0x80]
    _ = try ParseBytesWithFlags(a, lone_surr[..], ParseFlags("u").Must())
}
