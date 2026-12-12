// Why: Differentially tests `oct_exec.regex` (both engines and `ProgramCache`) against Mk's `ecmaregex` reference kit.
// What: Three `test` blocks covering general patterns/flags/backrefs/lookarounds, WTF-8 lone surrogates/empty-match stepping, and `ProgramCache` LRU + `regex_step_limit`.
// How: Executes identical cases through `Runner.Exec` and `ecmaregex` and asserts matching indices and capture slices.

import ecmaregex
import oct_front.prism.regexp
import oct_object.string
import wtf8 = std.text.wtf8

view struct DiffHost {
    bytes: []u8
}

impl Host for DiffHost {
    Subject(&self): []u8 {
        return self.bytes
    }

    Poll(mut self): Interrupted!void {}
}

struct DiffCase {
    pattern: str
    flags: str
    input: str
    start_unit: int
}

/// Locates UTF-16 code-unit index `unit` in canonical WTF-8 bytes `b`.
LocateUnitPos(b: []u8, unit: u64): string.Pos {
    return string.Advance(b, string.Pos(byte: 0, odd: false), unit)
}

test "O07A diff oracle: literals, alternations, quantifiers, flags, modifiers, backrefs, lookarounds, and u/v vs ecmaregex" (sys: &System) {
    a := sys.arena
    cases := [
        // Literals, alternations, quantifiers, empty-body repeats
        DiffCase(pattern: "abc", flags: "", input: "xxabcyy", start_unit: 0),
        DiffCase(pattern: "a|ab|abc", flags: "", input: "abc", start_unit: 0),
        DiffCase(pattern: "abc|ab|a", flags: "", input: "abc", start_unit: 0),
        DiffCase(pattern: "(a+)(a+)", flags: "", input: "aaaaa", start_unit: 0),
        DiffCase(pattern: "(a+?)(a+)", flags: "", input: "aaaaa", start_unit: 0),
        DiffCase(pattern: "(a*)*b", flags: "", input: "aaab", start_unit: 0),
        DiffCase(pattern: "(a?){0,3}b", flags: "", input: "aab", start_unit: 0),
        DiffCase(pattern: "(a|)*", flags: "", input: "aaa", start_unit: 0),
        DiffCase(pattern: "(?:(a)|b)*", flags: "", input: "abaa", start_unit: 0),
        DiffCase(pattern: "((a?)*)?", flags: "", input: "a", start_unit: 0),
        DiffCase(pattern: "x{2,4}y", flags: "", input: "xxxxxy", start_unit: 0),
        DiffCase(pattern: "x{2,4}?y", flags: "", input: "xxxxxy", start_unit: 0),
        DiffCase(pattern: "(z)((a+)?(b+)?(c))*", flags: "", input: "zaacbbbcac", start_unit: 0),
        // Flags i/m/s/y/d, anchors, word boundaries, modifiers
        DiffCase(pattern: "^foo$", flags: "m", input: "bar\nfoo\nbaz", start_unit: 0),
        DiffCase(pattern: "^foo$", flags: "", input: "bar\nfoo\nbaz", start_unit: 0),
        DiffCase(pattern: "a.b", flags: "", input: "a\nb", start_unit: 0),
        DiffCase(pattern: "a.b", flags: "s", input: "a\nb", start_unit: 0),
        DiffCase(pattern: "\\bword\\b", flags: "", input: "a word! end", start_unit: 0),
        DiffCase(pattern: "\\Bword\\B", flags: "", input: "swordfish", start_unit: 0),
        DiffCase(pattern: "abc", flags: "i", input: "xxAbCyy", start_unit: 0),
        DiffCase(pattern: "\\w+", flags: "iu", input: "\u{017F}\u{212A}abc", start_unit: 0),
        DiffCase(pattern: "\\b\\w+\\b", flags: "iu", input: "-\u{017F}\u{212A}-", start_unit: 0),
        DiffCase(pattern: "abc", flags: "y", input: "xxabc", start_unit: 0),
        DiffCase(pattern: "abc", flags: "y", input: "xxabc", start_unit: 2),
        DiffCase(pattern: "(?i:abc)def", flags: "", input: "ABCdef", start_unit: 0),
        DiffCase(pattern: "(?i:abc)def", flags: "", input: "ABCDEF", start_unit: 0),
        DiffCase(pattern: "(?-i:abc)def", flags: "i", input: "abcDEF", start_unit: 0),
        DiffCase(pattern: "(?-i:abc)def", flags: "i", input: "ABCdef", start_unit: 0),
        DiffCase(pattern: "(?s:a.b).c", flags: "", input: "a\nb\nc", start_unit: 0),
        DiffCase(pattern: "(?s:a.b).c", flags: "", input: "a\nbxc", start_unit: 0),
        DiffCase(pattern: "(?m:^foo$)", flags: "", input: "a\nfoo\nb", start_unit: 0),
        // Backreferences, lookahead, lookbehind, named & duplicate captures
        DiffCase(pattern: "([a-z]+)-\\1", flags: "", input: "foo-bar baz-baz", start_unit: 0),
        DiffCase(pattern: "([a-z]+)-\\1", flags: "i", input: "Foo-fOO", start_unit: 0),
        DiffCase(pattern: "(?<word>[a-z]+)=\\k<word>", flags: "", input: "key=key", start_unit: 0),
        DiffCase(pattern: "(?:(?<x>a)|(?<x>b))\\k<x>", flags: "", input: "bb", start_unit: 0),
        DiffCase(pattern: "(?:(?<x>a)|(?<x>b))\\k<x>", flags: "", input: "ab", start_unit: 0),
        DiffCase(pattern: "foo(?=bar)", flags: "", input: "foobaz foobar", start_unit: 0),
        DiffCase(pattern: "foo(?!bar)", flags: "", input: "foobar foobaz", start_unit: 0),
        DiffCase(pattern: "(?<=foo)bar", flags: "", input: "bazbar foobar", start_unit: 0),
        DiffCase(pattern: "(?<!foo)bar", flags: "", input: "foobar bazbar", start_unit: 0),
        DiffCase(pattern: "(?<=(\\d+))x", flags: "", input: "12345x", start_unit: 0),
        DiffCase(pattern: "(?<=(\\d+?))x", flags: "", input: "12345x", start_unit: 0),
        DiffCase(pattern: "(?<=([a-z]+)-\\1)!", flags: "", input: "ab-ab!", start_unit: 0),
        DiffCase(pattern: "(?=(a+))\\1b", flags: "", input: "aaab", start_unit: 0),
        DiffCase(pattern: "((?!(a))b)+", flags: "", input: "bbb", start_unit: 0),
        // Unicode u/v property escapes, supplementary plane, v-mode set ops
        DiffCase(pattern: "\\p{Script=Greek}+", flags: "u", input: "123\u{03B1}\u{03B2}\u{03B3}456", start_unit: 0),
        DiffCase(pattern: "\\P{ASCII}+", flags: "u", input: "abc\u{1F600}\u{00E9}xyz", start_unit: 0),
        DiffCase(pattern: ".", flags: "u", input: "\u{1F600}a", start_unit: 0),
        DiffCase(pattern: ".", flags: "", input: "\u{1F600}a", start_unit: 0),
        DiffCase(pattern: "[\\p{ASCII}--[0-9]]+", flags: "v", input: "123abc456", start_unit: 0),
        DiffCase(pattern: "[\\p{ASCII}&&\\p{Decimal_Number}]+", flags: "v", input: "abc123def", start_unit: 0),
        DiffCase(pattern: "[\\q{ab|cd|e}]+", flags: "v", input: "xxabecdyy", start_unit: 0),
        // Annex B >=10-digit octal/decimal escapes (including 2^32 wrap boundary `\4294967296`)
        DiffCase(pattern: "\\12345678901", flags: "", input: "S45678901", start_unit: 0),
        DiffCase(pattern: "\\12345678901", flags: "", input: "X45678901", start_unit: 0),
        DiffCase(pattern: "\\89012345678", flags: "", input: "89012345678", start_unit: 0),
        DiffCase(pattern: "\\47890123456", flags: "", input: "'890123456", start_unit: 0),
        DiffCase(pattern: "\\4294967296", flags: "", input: "\"94967296", start_unit: 0),
        DiffCase(pattern: "(?<=\\12345678901)!", flags: "", input: "S45678901!", start_unit: 0),
        DiffCase(pattern: "[\\12345678901]\\12345678901", flags: "", input: "SS45678901", start_unit: 0),
    ]

    for tc in cases {
        var sc := a.Sub().Must()
        defer sc.Free()
        input := tc.input.AsBytes()
        ora_re := ecmaregex.Compile(&sc, tc.pattern, tc.flags).Must()
        w_in := wtf8.Wtf8.From(input).Must()
        ora_m := ora_re.ExecWtf8(&sc, w_in, tc.start_unit).Must()

        flags := regexp.ParseFlags(tc.flags).Must()
        parsed := regexp.ParseBytesWithFlags(&sc, tc.pattern.AsBytes(), flags).Must()
        Assert(Cast[int](parsed.capture_count) == ora_re.CaptureCount())

        prog_auto := CompileWithSource(&sc, &parsed, tc.pattern.AsBytes()).Must()
        prog_bt := CompileBacktrackWithSource(&sc, &parsed, tc.pattern.AsBytes()).Must()
        from := LocateUnitPos(input, Cast[u64](tc.start_unit))

        for pass in 0..2 {
            prog := if pass == 0 { &prog_auto } else { &prog_bt }
            var runner := Runner.New(&sc, prog).Must()
            var host := DiffHost(bytes: input)
            got := runner.Exec(prog, mut host, from, Cast[u64](tc.start_unit), flags.sticky, 0).Must()
            if om := &ora_m {
                Assert(got)
                caps := runner.Captures()
                Assert(caps.Len() == om.captures.Len() * 2)
                for i in 0..om.captures.Len() {
                    sp := om.captures[i]
                    cs := caps[2 * i]
                    ce := caps[2 * i + 1]
                    if sp.valid {
                        Assert(cs != NoPos && ce != NoPos)
                        Assert(Cast[int](cs) == sp.start && Cast[int](ce) == sp.end)
                    } else {
                        Assert(cs == NoPos && ce == NoPos)
                    }
                }
            } else {
                Assert(!got)
            }
        }
    }
}

test "O07A diff oracle: WTF-8 lone surrogates and global empty-match stepping vs ecmaregex" (sys: &System) {
    a := sys.arena
    // 1. Lone surrogates in WTF-8 (`U+D800` = ED A0 80)
    lone_hi: [5]u8 = [b'a', 0xED, 0xA0, 0x80, b'b']
    for pat_flags in [["a.b", ""], ["a\\ud800b", ""], ["a\\ud800b", "u"]] {
        var sc := a.Sub().Must()
        defer sc.Free()
        pat := pat_flags[0]
        fl := pat_flags[1]
        ora_re := ecmaregex.Compile(&sc, pat, fl).Must()
        w_in := wtf8.Wtf8.From(&lone_hi).Must()
        ora_m := ora_re.ExecWtf8(&sc, w_in, 0).Must()

        flags := regexp.ParseFlags(fl).Must()
        parsed := regexp.ParseBytesWithFlags(&sc, pat.AsBytes(), flags).Must()
        prog := CompileWithSource(&sc, &parsed, pat.AsBytes()).Must()
        var runner := Runner.New(&sc, &prog).Must()
        var host := DiffHost(bytes: &lone_hi)
        got := runner.Exec(&prog, mut host, LocateUnitPos(&lone_hi, 0), 0, false, 0).Must()
        if om := &ora_m {
            Assert(got)
            caps := runner.Captures()
            Assert(Cast[int](caps[0]) == om.start && Cast[int](caps[1]) == om.end)
        } else {
            Assert(!got)
        }
    }

    // 2. Global non-overlapping empty-match & surrogate-pair stepping vs `ecmaregex.ExecAllWtf8`
    global_cases := [
        ["a*", "g", "aba"],
        ["", "gu", "a\u{1F600}b"],
        ["", "g", "a\u{1F600}b"],
        ["\\p{ASCII}", "gu", "\u{1F600}x\u{1F601}y"],
    ]
    for gc in global_cases {
        var sc := a.Sub().Must()
        defer sc.Free()
        pat := gc[0]
        fl := gc[1]
        input := gc[2].AsBytes()
        ora_re := ecmaregex.Compile(&sc, pat, fl).Must()
        w_in := wtf8.Wtf8.From(input).Must()
        ora_all := ora_re.ExecAllWtf8(&sc, w_in, 1_000_000).Must()

        flags := regexp.ParseFlags(fl).Must()
        parsed := regexp.ParseBytesWithFlags(&sc, pat.AsBytes(), flags).Must()
        prog := CompileWithSource(&sc, &parsed, pat.AsBytes()).Must()
        var runner := Runner.New(&sc, &prog).Must()
        units := wtf8.ToUtf16(&sc, w_in).Must()
        n_units := Cast[u64](units.Len())
        var idx: u64 = 0
        var match_i := 0
        for idx <= n_units {
            var host := DiffHost(bytes: input)
            ok := runner.Exec(&prog, mut host, LocateUnitPos(input, idx), idx, false, 0).Must()
            if !ok {
                break
            }
            Assert(match_i < ora_all.Len())
            om := ora_all[match_i]
            caps := runner.Captures()
            Assert(Cast[int](caps[0]) == om.start && Cast[int](caps[1]) == om.end)
            match_i += 1
            end_u := u64(caps[1])
            if end_u > u64(caps[0]) {
                idx = end_u
            } else if flags.IsUnicode() && end_u + 1 < n_units {
                hi := units[Cast[int](end_u)]
                lo := units[Cast[int](end_u + 1)]
                idx = if hi >= 0xD800 && hi <= 0xDBFF && lo >= 0xDC00 && lo <= 0xDFFF { end_u + 2 } else { end_u + 1 }
            } else {
                idx = end_u + 1
            }
        }
        Assert(match_i == ora_all.Len())
    }
}

test "O07A regex: ProgramCache LRU hit/miss/eviction and regex_step_limit enforcement" (sys: &System) {
    a := sys.arena
    // 1. ProgramCache LRU hit, miss, eviction, and byte-bounded heap reclamation
    var cache := ProgramCache.NewWithAlloc(a, sys.heap.Alloc(), 2, DefaultCacheMaxBytes)
    defer cache.Close()
    f_none := regexp.ParseFlags("").Must()
    f_i := regexp.ParseFlags("i").Must()
    p1 := cache.GetOrCompile("([a-z]+)".AsBytes(), f_none).Must()
    Assert(p1.capture_count == 1 && cache.Misses() == 1 && cache.Hits() == 0 && cache.Len() == 1)
    p1_hit := cache.GetOrCompile("([a-z]+)".AsBytes(), f_none).Must()
    Assert(p1_hit.capture_count == 1 && cache.Hits() == 1 && cache.Misses() == 1)
    _ = cache.GetOrCompile("([a-z]+)".AsBytes(), f_i).Must()
    Assert(cache.Misses() == 2 && cache.Len() == 2)
    _ = cache.GetOrCompile("([a-z]+)".AsBytes(), f_none).Must()
    Assert(cache.Hits() == 2)
    _ = cache.GetOrCompile("(?<num>\\d+)".AsBytes(), f_none).Must()
    Assert(cache.Misses() == 3 && cache.Len() == 2 && cache.Evictions() == 1)
    _ = cache.GetOrCompile("([a-z]+)".AsBytes(), f_none).Must()
    Assert(cache.Hits() == 3)
    p3 := cache.GetOrCompile("(?<num>\\d+)".AsBytes(), f_none).Must()
    Assert(p3.NamedCount() == 1 && p3.NamedGroupAt(0).name == "num" && cache.Hits() == 4)
    Assert(cache.ResidentBytes() > 0 && cache.ResidentBytes() <= DefaultCacheMaxBytes)

    // 2. regex_step_limit enforcement on backtracking pattern (`^(a+)+$` avoids required-byte prefilter)
    cat_parsed := regexp.ParseBytesWithFlags(a, "^(a+)+$".AsBytes(), f_none).Must()
    cat_prog := CompileBacktrackWithSource(a, &cat_parsed, "^(a+)+$".AsBytes()).Must()
    var cat_runner := Runner.New(a, &cat_prog).Must()
    var cat_host := DiffHost(bytes: "aaaaaaaaaaaaaaaaaaaaaaaaaac".AsBytes())
    var hit_limit := false
    _ = cat_runner.Exec(&cat_prog, mut cat_host, string.Pos(byte: 0, odd: false), 0, false, 5000) else err {
        match err {
            StepLimit(limit: lim) {
                hit_limit = lim == 5000
            }
            _ {}
        }
    }
    Assert(hit_limit)
}
