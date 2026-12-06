// Why: Tests the Pike VM automaton and static analysis against ECMA-262 22.2.2 matching semantics.
// What: Eleven `test` blocks covering layer witness, disjunction priorities, captures, quantifiers, `RepeatMatcher` empty checks, assertions, classes, case folding, UTF-16/Unicode input, sticky mode, and prefilters.
// How: Runs patterns through `tests_fixture.mk` helpers and asserts automaton selection where expected.

test "regex layer" {
    Assert(Layer() >= 3)
}

test "automaton literals, alternation priority and captures (22.2.2.2, 22.2.2.3)" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "abc", "", "xxabcx", [2, 5][..]))
    Assert(try Finds(a, "abd", "", "xxabcx", Miss[..]))
    // Disjunction tries its left alternative first.
    Assert(try Finds(a, "a|ab", "", "abc", [0, 1][..]))
    // ECMA-262 22.2.2.2's note: /((a)|(ab))((c)|(bc))/ on "abc".
    Assert(try Finds(a, "((a)|(ab))((c)|(bc))", "", "abc", [0, 3, 0, 1, 0, 1, U, U, 1, 3, U, U, 1, 3][..]))
    Assert(try Finds(a, "(a|ab)(c|bcd)(d*)", "", "abcd", [0, 4, 0, 1, 1, 4, 4, 4][..]))
}

test "automaton greedy and lazy quantifiers, counted repeats" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "a*", "", "aaab", [0, 3][..]))
    Assert(try Finds(a, "a+?", "", "aaa", [0, 1][..]))
    Assert(try Finds(a, "a*?b", "", "aaab", [0, 4][..]))
    Assert(try Finds(a, "a{2,3}", "", "aaaa", [0, 3][..]))
    Assert(try Finds(a, "a{2,3}?", "", "aaaa", [0, 2][..]))
    Assert(try Finds(a, "(?:ab){2}", "", "xababab", [1, 5][..]))
    Assert(try Finds(a, "a{3}", "", "aab", Miss[..]))
    Assert(try Finds(a, "x(a{0,2})y", "", "xaay", [0, 4, 1, 3][..]))
    // ECMA-262 22.2.2.3.1's notes: /a[a-z]{2,4}/ and /a[a-z]{2,4}?/ on "abcdefghi"; /(aa|aabaac|ba|b|c)*/.
    Assert(try Finds(a, "a[a-z]{2,4}", "", "abcdefghi", [0, 5][..]))
    Assert(try Finds(a, "a[a-z]{2,4}?", "", "abcdefghi", [0, 3][..]))
    Assert(try Finds(a, "(aa|aabaac|ba|b|c)*", "", "aabaac", [0, 4, 2, 4][..]))
}

test "automaton RepeatMatcher: captures cleared per iteration, empty iterations fail (22.2.2.3.1)" (sys: &System) {
    a := sys.arena
    // The note's /(z)((a+)?(b+)?(c))*/ on "zaacbbbcac": ["zaacbbbcac", "z", "ac", "a", undefined, "c"].
    Assert(try Finds(a, "(z)((a+)?(b+)?(c))*", "", "zaacbbbcac", [0, 10, 0, 1, 8, 10, 8, 9, U, U, 9, 10][..]))
    // The note's /(a*)*/ on "b": ["", undefined]; an iteration matching empty fails, so the group stays undefined.
    Assert(try Finds(a, "(a*)*", "", "b", [0, 0, U, U][..]))
    Assert(try Finds(a, "(?:(a)|b)*", "", "ab", [0, 2, U, U][..]))
    Assert(try Finds(a, "(a?)?", "", "", [0, 0, U, U][..]))
    Assert(try Finds(a, "(a*)+", "", "b", [0, 0, 0, 0][..]))
    Assert(try Finds(a, "(?:a*)*b", "", "aab", [0, 3][..]))
    Assert(try Finds(a, "(a|)*b", "", "aab", [0, 3, 1, 2][..]))
    Assert(try Finds(a, "(?:a|())*?b", "", "ab", [0, 2, U, U][..]))
    Assert(try Finds(a, "((a*)*)*c", "", "aac", [0, 3, 0, 2, 0, 2][..]))
}

test "automaton assertions (22.2.2.6)" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "^b", "", "a\nb", Miss[..]))
    Assert(try Finds(a, "^b", "m", "a\nb", [2, 3][..]))
    Assert(try Finds(a, "a$", "", "a\nb", Miss[..]))
    Assert(try Finds(a, "a$", "m", "a\nb", [0, 1][..]))
    Assert(try Finds(a, "b$", "", "a\nb", [2, 3][..]))
    Assert(try Finds(a, "\\bfoo\\b", "", "afoo foo", [5, 8][..]))
    Assert(try Finds(a, "\\Boo", "", "foo", [1, 3][..]))
    Assert(try Finds(a, "^", "", "abc", [0, 0][..]))
    Assert(try Finds(a, "$", "", "abc", [3, 3][..]))
    // A leading `^` decides a search that does not start at 0.
    Assert(try Matches(a, "^a", "", "aa", 1, Miss[..]))
    Assert(try Matches(a, "^a", "m", "a\na", 1, [2, 3][..]))
}

test "automaton classes and escapes (22.2.2.9)" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "[a-c]+", "", "xxbcay", [2, 5][..]))
    Assert(try Finds(a, "[^a-c]", "", "abcd", [3, 4][..]))
    Assert(try Finds(a, "\\d+", "", "ab123c", [2, 5][..]))
    Assert(try Finds(a, "\\w+", "", "  a_1-", [2, 5][..]))
    Assert(try Finds(a, "\\s", "", "a\u{3000}b", [1, 2][..]))
    Assert(try Finds(a, "\\S+", "", " ab ", [1, 3][..]))
    // Annex B: a `-` beside a class escape is a member.
    Assert(try Finds(a, "[\\d-x]", "", "a-", [1, 2][..]))
    Assert(try Finds(a, "[a-]", "", "x-", [1, 2][..]))
    Assert(try Finds(a, "[\\x41-\\x43]", "", "zB", [1, 2][..]))
    Assert(try Finds(a, "[\\101]", "", "zA", [1, 2][..]))
    Assert(try Finds(a, "[\\cJ]", "", "a\nb", [1, 2][..]))
    Assert(try Finds(a, "[\\b]", "", "a\u{8}", [1, 2][..]))
    Assert(try Finds(a, "[\\u{1F600}]", "u", "x\u{1F600}", [1, 3][..]))
    Assert(try Finds(a, "[\\uD83D\\uDE00]", "u", "x\u{1F600}", [1, 3][..]))
    Assert(try Finds(a, "a.b", "", "a\nb", Miss[..]))
    Assert(try Finds(a, "a.b", "s", "a\nb", [0, 3][..]))
    Assert(try Finds(a, "[^]", "", "\n", [0, 1][..]))
}

test "automaton case folding without u (22.2.2.7.3 Canonicalize, ASCII)" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "ABC", "i", "xabc", [1, 4][..]))
    Assert(try Finds(a, "[a-z]+", "i", "1ABc", [1, 4][..]))
    Assert(try Finds(a, "[^a]", "i", "Ab", [1, 2][..]))
    Assert(try Finds(a, "a(?i:b)c", "", "aBc", [0, 3][..]))
    Assert(try Finds(a, "a(?i:b)c", "", "ABc", Miss[..]))
    Assert(try Finds(a, "(?-i:a)b", "i", "aB", [0, 2][..]))
    Assert(try Finds(a, "(?-i:a)b", "i", "AB", Miss[..]))
}

test "automaton units without and with u (22.2.2 Input)" (sys: &System) {
    a := sys.arena
    // Without `u` a pair is two units, and each half can be matched alone, the low half at an odd position.
    Assert(try Finds(a, ".", "", "\u{1F600}", [0, 1][..]))
    Assert(try Finds(a, "^.$", "", "\u{1F600}", Miss[..]))
    Assert(try Finds(a, "\\uDE00", "", "a\u{1F600}", [2, 3][..]))
    Assert(try Finds(a, "\\uD83D", "", "a\u{1F600}", [1, 2][..]))
    Assert(try Finds(a, "\u{1F600}", "", "a\u{1F600}", [1, 3][..]))
    // With `u` it is one code point, two indices wide.
    Assert(try Finds(a, "^.$", "u", "\u{1F600}", [0, 2][..]))
    Assert(try Finds(a, "\\uDE00", "u", "a\u{1F600}", Miss[..]))
    Assert(try Finds(a, "b", "u", "\u{1F600}\u{e9}b", [3, 4][..]))
    // A search from inside a pair.
    Assert(try Matches(a, ".", "", "\u{1F600}", 1, [1, 2][..]))
    Assert(try Finds(a, "\u{e9}+", "", "x\u{e9}\u{e9}y", [1, 3][..]))
}

test "automaton sticky and start positions" (sys: &System) {
    a := sys.arena
    Assert(try Matches(a, "b", "y", "ab", 0, Miss[..]))
    Assert(try Matches(a, "b", "y", "ab", 1, [1, 2][..]))
    Assert(try Matches(a, "a", "", "aXa", 1, [2, 3][..]))
    Assert(try Matches(a, "b", "", "ab", 2, Miss[..]))
}

test "analysis: engine choice, prefix, anchor and required byte (13 9.2)" (sys: &System) {
    a := sys.arena
    Assert(try EngineOf(a, "(a)\\1", "") == Engine.Backtrack)
    Assert(try EngineOf(a, "a(?=b)", "") == Engine.Backtrack)
    Assert(try EngineOf(a, "(?<=a)b", "") == Engine.Backtrack)
    // Unicode properties, `v` classes (strings too) and case folding are sets the automaton takes.
    Assert(try EngineOf(a, "\\p{L}", "u") == Engine.Automaton)
    Assert(try EngineOf(a, "[a\\q{bc}]", "v") == Engine.Automaton)
    Assert(try EngineOf(a, "\u{e9}", "i") == Engine.Automaton)
    Assert(try EngineOf(a, "a", "iu") == Engine.Automaton)
    Assert(try EngineOf(a, "a{1000000}", "") == Engine.Backtrack)
    Assert(try EngineOf(a, "(a+)+b", "") == Engine.Automaton)
    Assert(try EngineOf(a, "a{0,4294967295}", "") == Engine.Backtrack)
    Assert(try EngineOf(a, "(?:){100000000}x", "") == Engine.Automaton)
    Assert(try EngineOf(a, "(?i:k)", "u") == Engine.Automaton)
    Assert(try EngineOf(a, "(?i:k)", "") == Engine.Automaton)
    // Nested nullable loops copy their bodies; past the bound compiling stops at once.
    Assert(try EngineOf(a, try Repeated(a, "(?:", 40, "a*", ")*"), "") == Engine.Backtrack)
    Assert(try EngineOf(a, try Repeated(a, "(?:", 4, "a*", ")*"), "") == Engine.Automaton)
    // Thousands of groups would make every matcher's capture slab huge.
    // (Flat groups: Prism refuses nesting past MaxRegexDepth, 1,024.)
    Assert(try EngineOf(a, try Repeated(a, "(a)", 3000, "", ""), "") == Engine.Backtrack)
    Assert(try EngineOf(a, try Repeated(a, "(a)", 30, "", ""), "") == Engine.Automaton)
    p := try CompileText(a, "hel(l)o\\d", "")
    Assert(SameBytes(p.analysis.prefix, "hello"))
    Assert(!p.analysis.anchored_start)
    Assert((try CompileText(a, "^ab|^c", "")).analysis.anchored_start)
    Assert(!(try CompileText(a, "^ab|c", "")).analysis.anchored_start)
    Assert(!(try CompileText(a, "^ab", "m")).analysis.anchored_start)
    q := try CompileText(a, "(a+)+b", "")
    Assert((q.analysis.required else { 0 }) == 0x62)
    Assert(q.analysis.prefix.Len() == 0)
    // The prefix joins a pair's units into its code point, and stops at a lone surrogate.
    Assert(SameBytes((try CompileText(a, "\u{1F600}x", "")).analysis.prefix, "\u{1F600}x"))
    Assert(SameBytes((try CompileText(a, "x\\uD83D", "")).analysis.prefix, "x"))
    Assert((try CompileText(a, "ab", "i")).analysis.prefix.Len() == 0)
}

test "automaton prefix and required-byte searches" (sys: &System) {
    a := sys.arena
    Assert(try Finds(a, "hello\\d", "", "hello hellx \u{e9}\u{1F600}hello7", [15, 21][..]))
    Assert(try Finds(a, "hello\\d", "", "hello hello", Miss[..]))
    Assert(try Matches(a, "lo", "", "\u{1F600}lo", 1, [2, 4][..]))
    Assert(try Finds(a, "(a+)+b", "", "aaaa", Miss[..]))
    Assert(try Finds(a, "(a+)+b", "", "aaab", [0, 4, 0, 3][..]))
}
