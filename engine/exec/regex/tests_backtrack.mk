// The backtracker against ECMA-262 22.2.2's semantics where the automaton does not go: backreferences, lookaround
// in both directions, counted loops, Annex B's decimal escapes, and the automaton's patterns run again (BI10, through
// `Bt`, which also runs the automaton when analysis picks it).

test "backtracker backreferences (22.2.2.7.2)" (sys: &System) {
    a := sys.arena
    Assert(try Bt(a, "(a+)b\\1", "", "xaabaa", [1, 6, 1, 3][..]))
    Assert(try Bt(a, "(a+)b\\1", "", "xaaba", [2, 5, 2, 3][..]))
    // A group that took no part matches the empty string.
    Assert(try Bt(a, "(x)?y\\1", "", "y", [0, 1, U, U][..]))
    // A forward reference is to a group not yet set: empty.
    Assert(try Bt(a, "\\1(a)", "", "a", [0, 1, 0, 1][..]))
    // With `i`, compared as Canonicalize gives them.
    Assert(try Bt(a, "(ab)\\1", "i", "abAB", [0, 4, 0, 2][..]))
    Assert(try Bt(a, "(ab)\\1", "", "abAB", Miss[..]))
    Assert(try Bt(a, "(\u{3c3})\\1", "iu", "\u{3c3}\u{3a3}", [0, 2, 0, 1][..]))
    // Named, and duplicate names in alternatives: the one that took part.
    Assert(try Bt(a, "(?<n>a|b)\\k<n>", "", "abb", [1, 3, 1, 2][..]))
    Assert(try Bt(a, "(?:(?<n>a)|(?<n>b))\\k<n>", "", "bb", [0, 2, U, U, 0, 1][..]))
    // Without `u` a pair's halves are units; with it the reference compares code points.
    Assert(try Bt(a, "(.)\\1", "", "\u{1F600}\u{1F600}", Miss[..]))
    Assert(try Bt(a, "(.)\\1", "u", "\u{1F600}\u{1F600}", [0, 4, 0, 2][..]))
    Assert(try Bt(a, "(\u{1F600}+)-\\1", "u", "\u{1F600}\u{1F600}-\u{1F600}\u{1F600}", [0, 9, 0, 4][..]))
}

test "backtracker lookahead (22.2.2.4)" (sys: &System) {
    a := sys.arena
    Assert(try Bt(a, "a(?=b)", "", "acab", [2, 3][..]))
    Assert(try Bt(a, "a(?!b)", "", "abac", [2, 3][..]))
    // The captures of a positive lookahead stay; of a negative one never.
    Assert(try Bt(a, "(?=(a+))a*b\\1", "", "baaabac", [3, 6, 3, 4][..]))
    Assert(try Bt(a, "(?!(a)b)a", "", "aba", [2, 3, U, U][..]))
    // A failure after the lookahead undoes its captures before the next alternative.
    Assert(try Bt(a, "(?=(a))ab|a", "", "ac", [0, 1, U, U][..]))
    // Its choices are gone once it matched: the lookahead keeps its first answer.
    Assert(try Bt(a, "(?=(a+?))(\\1)", "", "aaa", [0, 1, 0, 1, 0, 1][..]))
    Assert(try Bt(a, "(?=(a+))a*b", "", "aaab", [0, 4, 0, 3][..]))
    // Annex B: a quantified lookahead.
    Assert(try Bt(a, "(?=a)*b", "", "b", [0, 1][..]))
}

test "backtracker lookbehind matches backward (22.2.2.4, 22.2.2.3 direction)" (sys: &System) {
    a := sys.arena
    Assert(try Bt(a, "(?<=\\$)\\d+", "", "cost $42", [6, 8][..]))
    Assert(try Bt(a, "(?<!\\$)\\b\\d+", "", "$4 7", [3, 4][..]))
    // Captures inside a lookbehind are taken backward: greedy from the right.
    Assert(try Bt(a, "(?<=(\\d+)(\\d+))$", "", "1053", [4, 4, 0, 1, 1, 4][..]))
    Assert(try Bt(a, "(?<=(\\d+?)(\\d+))$", "", "1053", [4, 4, 0, 1, 1, 4][..]))
    // A backreference inside a lookbehind refers to a group to its right, already matched.
    Assert(try Bt(a, "(?<=\\1(a))b", "", "aab", [2, 3, 1, 2][..]))
    // Backward over pairs: without `u` units, with it code points.
    Assert(try Bt(a, "(?<=\u{1F600})x", "", "\u{1F600}x", [2, 3][..]))
    Assert(try Bt(a, "(?<=^.)x", "u", "\u{1F600}x", [2, 3][..]))
    Assert(try Bt(a, "(?<=^.)x", "", "\u{1F600}x", Miss[..]))
    // A literal string, a class, and `i` backward.
    Assert(try Bt(a, "(?<=ab[cd])e", "i", "ABDe", [3, 4][..]))
    Assert(try Bt(a, "(?<![a-z]{2})1", "", "ab1c1", [4, 5][..]))
}

test "backtracker counted loops and the empty check (22.2.2.3.1)" (sys: &System) {
    a := sys.arena
    // Not unrolled: a thousand iterations in one body.
    var big := Text.New(a)
    for _ in 0..1000 {
        try big.Push("ab")
    }
    subject := big.Done()
    Assert(try Bt(a, "(?:ab){1000}", "", subject, [0, 2000][..]))
    Assert(try Bt(a, "(?:ab){1001}", "", subject, Miss[..]))
    Assert(try Bt(a, "(ab){2,3}?b", "", "abababb", [0, 7, 4, 6][..]))
    Assert(try Bt(a, "(?:(a)|b){3}", "", "aba", [0, 3, 2, 3][..]))
    // Lazy and greedy single units, with min and max.
    Assert(try Bt(a, "a{2,}?", "", "aaaa", [0, 2][..]))
    Assert(try Bt(a, "\\d{2,3}", "", "12345", [0, 3][..]))
    Assert(try Bt(a, ".*x", "", "axbxc", [0, 4][..]))
    Assert(try Bt(a, "[a-z]*?x", "", "abx", [0, 3][..]))
    Assert(try Bt(a, "a*a*b", "", "aaab", [0, 4][..]))
    // Empty iterations fail past min; captures cleared per iteration.
    Assert(try Bt(a, "(a*)*b", "", "b", [0, 1, U, U][..]))
    Assert(try Bt(a, "(a*)+b", "", "b", [0, 1, 0, 0][..]))
    Assert(try Bt(a, "(?:a|())*?b", "", "ab", [0, 2, U, U][..]))
    Assert(try Bt(a, "(z)((a+)?(b+)?(c))*", "", "zaacbbbcac", [0, 10, 0, 1, 8, 10, 8, 9, U, U, 9, 10][..]))
    Assert(try Bt(a, "(a|\\1b)+", "", "aab", [0, 3, 2, 3][..]))
    // A greedy unit loop gives back units one at a time, pairs as one with `u`.
    Assert(try Bt(a, "^.*\u{1F600}$", "u", "a\u{1F600}\u{1F600}", [0, 5][..]))
    Assert(try Bt(a, ".+\\uDE00", "", "a\u{1F600}", [0, 3][..]))
}

test "backtracker Annex B decimal escapes and modifiers (B.1.2, 22.2.2)" (sys: &System) {
    a := sys.arena
    // A decimal escape past the group count is an octal escape, or `8` and `9` themselves.
    Assert(try Bt(a, "\\1", "", "\u{1}", [0, 1][..]))
    Assert(try Bt(a, "\\12", "", "\n", [0, 1][..]))
    Assert(try Bt(a, "\\400", "", " 0", [0, 2][..]))
    Assert(try Bt(a, "\\81", "", "81", [0, 2][..]))
    Assert(try Bt(a, "(a)\\18", "", "aa8", Miss[..]))
    Assert(try Bt(a, "(a)\\18", "", "a\u{1}8", [0, 3, 0, 1][..]))
    // Modifier groups with backreferences.
    Assert(try Bt(a, "(a)(?i:\\1)", "", "aA", [0, 2, 0, 1][..]))
    Assert(try Bt(a, "(?i:(a))(?-i:\\1)", "", "Aa", Miss[..]))
    Assert(try Bt(a, "^(?m:a$)\\nb", "", "a\nb", [0, 3][..]))
}

test "W3B: optional non-nullable {0,1} groups lower to OpSplit without counters/marks and preserve ES2025 semantics" (sys: &System) {
    a := sys.arena
    // 1. URL regex `re2` (`(?::(\d+))?` and `(\/[^\s]*)?`): both optional groups are non-nullable -> 0 registers,
    // 0 `OpCntInit`/`OpMark`/`OpLoop`/`OpLoopEnd` instructions!
    p_url := try CompileParsed(a, &try ParseText(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", ""), true)
    Assert(p_url.regs == 0)
    for ins in p_url.insts {
        Assert(ins.op != OpCntInit && ins.op != OpMark && ins.op != OpLoop && ins.op != OpLoopEnd)
    }

    // Matching & non-matching optional groups.
    Assert(try Bt(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "", "https://api.io:8443/v1", [0, 22, 8, 14, 15, 19, 19, 22][..]))
    Assert(try Bt(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "", "http://localhost/index.html", [0, 27, 7, 16, U, U, 16, 27][..]))
    Assert(try Bt(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "", "ftp://files.net", [0, 15, 6, 15, U, U, U, U][..]))

    // Lazy `??`: skips optional group when continuation succeeds, takes it when needed.
    Assert(try Bt(a, "(?::(\\d+))??", "", ":12", [0, 0, U, U][..]))
    Assert(try Bt(a, "(?::(\\d+))??a", "", ":12a", [0, 4, 1, 3][..]))

    // Capture reset on backtrack out of optional group: `(?::(\d+))?:` on `":12"` tries `:12` then backtracks ->
    // matches `:` at 0..1 with group 1 restored to `undefined`!
    Assert(try Bt(a, "(?::(\\d+))?:", "", ":12", [0, 1, U, U][..]))

    // Nested inside outer `+`: second iteration MUST reset inner capture to `undefined`!
    Assert(try Bt(a, "(?:(?:(\\d))?x)+", "", "1xx", [0, 3, U, U][..]))
    Assert(try Bt(a, "(?:(?:(\\d))?x){2}", "", "1xx", [0, 3, U, U][..]))

    // Nullable `{0,1}` (`(?:(a*))?` on `""`): RepeatMatcher step 2.a MUST reject empty match so group 1 stays `undefined`!
    p_null := try CompileParsed(a, &try ParseText(a, "(?:(a*))?", ""), true)
    var saw_mark := false
    for ins in p_null.insts {
        if ins.op == OpMark {
            saw_mark = true
        }
    }
    Assert(saw_mark)
    Assert(try Bt(a, "(?:(a*))?", "", "", [0, 0, U, U][..]))
    Assert(try Bt(a, "(?:(a*))?", "", "aa", [0, 2, 0, 2][..]))

    // `/v` (`unicode_sets`) empty class string `[\q{}]?` MUST NOT skip empty-match guard!
    Assert(try Bt(a, "([\\q{}])?", "v", "", [0, 0, U, U][..]))
}
