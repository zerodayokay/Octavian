// Why: All String constructor, static, prototype, iterator, and Annex B HTML builtins must conform to ECMA-262 over real call frames.
//
// What: Test suite covering access/slicing, search, repeat/pad, charCode/codePoint/well-formedness, case/trim/normalize/localeCompare, constructor, multi-chunk Builder, and StringIterator.
//
// How: Invokes registered natives through runtime.Call and runtime.Construct via the family test fixture.

import oct_heap.word
import oct_object.string
import oct_object.tuning
import runtime
import std.math

const TestNatives: [37]runtime.NativeFn = [
    StringProtoAt,
    StringProtoCharAt,
    StringProtoCharCodeAt,
    StringProtoCodePointAt,
    StringProtoConcat,
    StringProtoSlice,
    StringProtoSubstring,
    StringProtoSubstr,
    StringProtoIndexOf,
    StringProtoLastIndexOf,
    StringProtoIncludes,
    StringProtoStartsWith,
    StringProtoEndsWith,
    StringProtoRepeat,
    StringProtoPadStart,
    StringProtoPadEnd,
    StringFromCharCode,
    StringFromCodePoint,
    StringProtoIsWellFormed,
    StringProtoToWellFormed,
    StringProtoToLowerCase,
    StringProtoToUpperCase,
    StringProtoTrim,
    StringProtoTrimStart,
    StringProtoTrimEnd,
    StringProtoNormalize,
    StringProtoLocaleCompare,
    StringConstructor,
    StringProtoValueOf,
    StringRaw,
    StringProtoToString,
    Mover,
    StringProtoSymbolIterator,
    StringIteratorNext,
    StringProtoAnchor,
    StringProtoBold,
    StringProtoLink,
]
const NSymIter: u32 = 32
const NIterNext: u32 = 33
const NAnchor: u32 = 34
const NBold: u32 = 35
const NLink: u32 = 36
const NAt: u32 = 0
const NCharAt: u32 = 1
const NCharCodeAt: u32 = 2
const NCodePointAt: u32 = 3
const NConcat: u32 = 4
const NSlice: u32 = 5
const NSubstring: u32 = 6
const NSubstr: u32 = 7
const NIndexOf: u32 = 8
const NLastIndexOf: u32 = 9
const NIncludes: u32 = 10
const NStartsWith: u32 = 11
const NEndsWith: u32 = 12
const NRepeat: u32 = 13
const NPadStart: u32 = 14
const NPadEnd: u32 = 15
const NFromCharCode: u32 = 16
const NFromCodePoint: u32 = 17
const NIsWellFormed: u32 = 18
const NToWellFormed: u32 = 19
const NLower: u32 = 20
const NUpper: u32 = 21
const NTrim: u32 = 22
const NTrimStart: u32 = 23
const NTrimEnd: u32 = 24
const NNormalize: u32 = 25
const NLocaleCompare: u32 = 26
const NCtor: u32 = 27
const NValueOf: u32 = 28

const NoArgs: [0]word.Value = []

/// "héllo\u{1F600}!": units h é l l o, the pair (2 units) and !, 8 in all.
const Mixed: str = "h\u{E9}llo\u{1F600}!"

/// Units, slices and code points over ASCII and non-ASCII strings, a pair included.
AccessBody(env: mut runtime.Env, ck: mut string.Checks) {
    m := Str(env, Mixed)
    ck.That(StrIs(env, CallNative(env, NAt, m, &[word.BoxInt32(-1)]), "!"))
    ck.That(CallNative(env, NAt, m, &[word.BoxInt32(8)]) == word.Undefined)
    ck.That(StrIs(env, CallNative(env, NCharAt, m, &[word.BoxInt32(1)]), "\u{E9}"))
    ck.That(StrIs(env, CallNative(env, NCharAt, m, &[word.BoxInt32(99)]), ""))
    ck.That(NumIs(CallNative(env, NCharCodeAt, m, &[word.BoxInt32(5)]), 55357.0))
    ck.That(NumIs(CallNative(env, NCharCodeAt, m, &[word.BoxInt32(6)]), 56832.0))
    ck.That(NumIs(CallNative(env, NCharCodeAt, m, &[word.BoxInt32(-1)]), math.Nan))
    ck.That(NumIs(CallNative(env, NCodePointAt, m, &[word.BoxInt32(5)]), 128512.0))
    ck.That(NumIs(CallNative(env, NCodePointAt, m, &[word.BoxInt32(6)]), 56832.0))
    ck.That(StrIs(env, CallNative(env, NSlice, m, &[word.BoxInt32(1), word.BoxInt32(-3)]), "\u{E9}llo"))
    ck.That(StrIs(env, CallNative(env, NSlice, m, &[word.BoxInt32(-3)]), "\u{1F600}!"))
    ck.That(StrIs(env, CallNative(env, NSubstring, m, &[word.BoxInt32(4), word.BoxInt32(1)]), "\u{E9}ll"))
    ck.That(StrIs(env, CallNative(env, NSubstr, m, &[word.BoxInt32(-3), word.BoxInt32(2)]), "\u{1F600}"))
    ck.That(StrIs(env, CallNative(env, NConcat, Str(env, "a"), &[Str(env, "b"), word.BoxInt32(1), word.True]), "ab1true"))
    // A number `this` converts with ToString; undefined throws.
    ck.That(StrIs(env, CallNative(env, NCharAt, word.BoxInt32(42), &[word.BoxInt32(1)]), "2"))
    ck.That(Threw(&*env, CallNative(env, NCharAt, word.Undefined, &NoArgs)))
}

test "L1-74 String access and slicing methods over UTF-16 units" (sys: &System) {
    Assert(try WithEnv(sys, AccessBody))
}

/// The searches, over ASCII, non-ASCII and a lone surrogate's search string.
SearchBody(env: mut runtime.Env, ck: mut string.Checks) {
    m := Str(env, "ab\u{E9}ab\u{1F600}ab")
    ab := Str(env, "ab")
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[ab]), 0.0))
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[ab, word.BoxInt32(1)]), 3.0))
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[ab, word.BoxInt32(4)]), 7.0))
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[Str(env, "zz")]), -1.0))
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[Str(env, ""), word.BoxInt32(99)]), 9.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[ab]), 7.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[ab, word.BoxInt32(6)]), 3.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[ab, word.BoxInt32(-5)]), 0.0))
    // A bound on the low surrogate of 😀 includes its high half but not the next "ab".
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[Str(env, "😀"), word.BoxInt32(6)]), 5.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[Str(env, "a"), word.BoxInt32(6)]), 3.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, m, &[Str(env, "😀"), word.BoxInt32(4)]), -1.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, Str(env, "aaaa"), &[Str(env, "aa"), word.BoxInt32(1)]), 1.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, Str(env, "ababaca"), &[Str(env, "aba")]), 2.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, Str(env, "abc"), &[Str(env, "雨雨")]), -1.0))
    // A lone high surrogate matches the first half of the pair at unit 5.
    hi := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(0xD83D)])
    ck.That(NumIs(CallNative(env, NIndexOf, m, &[hi]), 5.0))
    ck.That(CallNative(env, NIncludes, m, &[Str(env, "\u{E9}a")]) == word.True)
    ck.That(CallNative(env, NStartsWith, m, &[Str(env, "ab\u{E9}")]) == word.True)
    ck.That(CallNative(env, NStartsWith, m, &[ab, word.BoxInt32(3)]) == word.True)
    ck.That(CallNative(env, NStartsWith, m, &[hi, word.BoxInt32(5)]) == word.True)
    ck.That(CallNative(env, NEndsWith, m, &[Str(env, "\u{1F600}ab")]) == word.True)
    ck.That(CallNative(env, NEndsWith, m, &[ab, word.BoxInt32(5)]) == word.True)
    ck.That(CallNative(env, NEndsWith, m, &[Str(env, "x")]) == word.False)
}

test "L1-74 String searches: indexOf, lastIndexOf, includes, startsWith, endsWith" (sys: &System) {
    Assert(try WithEnv(sys, SearchBody))
}

/// repeat and the pads, their RangeErrors, and the max string length limit before anything is built.
ComposeBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(StrIs(env, CallNative(env, NRepeat, Str(env, "ab"), &[word.BoxInt32(3)]), "ababab"))
    ck.That(StrIs(env, CallNative(env, NRepeat, Str(env, "ab"), &[word.BoxInt32(0)]), ""))
    ck.That(Threw(&*env, CallNative(env, NRepeat, Str(env, "ab"), &[word.BoxInt32(-1)])))
    ck.That(Threw(&*env, CallNative(env, NRepeat, Str(env, "ab"), &[word.Box(math.Inf)])))
    // A result one unit past the max string length limit is a RangeError.
    over := Cast[f64](tuning.StringMaxUnits / 2 + 1)
    ck.That(Threw(&*env, CallNative(env, NRepeat, Str(env, "ab"), &[word.Box(over)])))
    ck.That(Threw(&*env, CallNative(env, NPadStart, Str(env, "ab"), &[word.Box(Cast[f64](tuning.StringMaxUnits) + 1.0)])))
    // A long repeat is a rope, its length exact.
    long := CallNative(env, NRepeat, Str(env, "0123456789"), &[word.BoxInt32(100000)])
    ck.That(word.IsString(long) && Units(&*env, long) == 1000000)
    ck.That(StrIs(env, CallNative(env, NPadStart, Str(env, "5"), &[word.BoxInt32(4), Str(env, "ab")]), "aba5"))
    ck.That(StrIs(env, CallNative(env, NPadEnd, Str(env, "5"), &[word.BoxInt32(3)]), "5  "))
    ck.That(StrIs(env, CallNative(env, NPadEnd, Str(env, "5"), &[word.BoxInt32(3), Str(env, "")]), "5"))
}

test "L1-74 repeat and the pads, with T10's limit" (sys: &System) {
    Assert(try WithEnv(sys, ComposeBody))
}

/// fromCharCode joins a pair from its units; fromCodePoint refuses a non-integral or out-of-range code point; the
/// well-formed methods find and replace a lone surrogate.
CodeBody(env: mut runtime.Env, ck: mut string.Checks) {
    pair := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(0xD83D), word.BoxInt32(0xDE00), word.BoxInt32(65 + 65536)])
    ck.That(StrIs(env, pair, "\u{1F600}A"))
    ck.That(StrIs(env, CallNative(env, NFromCodePoint, word.Undefined, &[word.BoxInt32(0x1F600), word.BoxInt32(97)]), "\u{1F600}a"))
    ck.That(Threw(&*env, CallNative(env, NFromCodePoint, word.Undefined, &[word.Box(1.5)])))
    ck.That(Threw(&*env, CallNative(env, NFromCodePoint, word.Undefined, &[word.BoxInt32(0x110000)])))
    lone := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(97), word.BoxInt32(0xDC00), word.BoxInt32(98)])
    ck.That(Units(&*env, lone) == 3)
    ck.That(CallNative(env, NIsWellFormed, lone, &NoArgs) == word.False)
    ck.That(CallNative(env, NIsWellFormed, pair, &NoArgs) == word.True)
    ck.That(StrIs(env, CallNative(env, NToWellFormed, lone, &NoArgs), "a\u{FFFD}b"))
    ck.That(CallNative(env, NToWellFormed, pair, &NoArgs) == pair)
}

test "L1-74 fromCharCode, fromCodePoint, isWellFormed and toWellFormed" (sys: &System) {
    Assert(try WithEnv(sys, CodeBody))
}

/// Case maps of ASCII (the same String when nothing changes), trims of every white space form, normalize's form
/// check, localeCompare's order.
TransformBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(StrIs(env, CallNative(env, NUpper, Str(env, "abC-z1"), &NoArgs), "ABC-Z1"))
    ck.That(StrIs(env, CallNative(env, NLower, Str(env, "AbC-Z1"), &NoArgs), "abc-z1"))
    same := Str(env, "abc")
    ck.That(CallNative(env, NLower, same, &NoArgs) == same)
    ck.That(StrIs(env, CallNative(env, NTrim, Str(env, " \t\u{A0}\u{3000}a b\u{FEFF}\u{2028}\n"), &NoArgs), "a b"))
    ck.That(StrIs(env, CallNative(env, NTrimStart, Str(env, "\u{2009} a "), &NoArgs), "a "))
    ck.That(StrIs(env, CallNative(env, NTrimEnd, Str(env, " a \u{205F}"), &NoArgs), " a"))
    ck.That(StrIs(env, CallNative(env, NTrim, Str(env, "   "), &NoArgs), ""))
    ck.That(CallNative(env, NNormalize, same, &NoArgs) == same)
    ck.That(CallNative(env, NNormalize, same, &[Str(env, "NFKD")]) == same)
    ck.That(Threw(&*env, CallNative(env, NNormalize, same, &[Str(env, "nfc")])))
    ck.That(NumIs(CallNative(env, NLocaleCompare, Str(env, "a"), &[Str(env, "b")]), -1.0))
    ck.That(NumIs(CallNative(env, NLocaleCompare, Str(env, "b"), &[Str(env, "a")]), 1.0))
    ck.That(NumIs(CallNative(env, NLocaleCompare, Str(env, "ab"), &[Str(env, "ab")]), 0.0))
    ck.That(NumIs(CallNative(env, NLocaleCompare, Str(env, "Å"), &[Str(env, "A\u{030A}")]), 0.0))
    ck.That(NumIs(CallNative(env, NLocaleCompare, Str(env, "q\u{0307}\u{0323}"), &[Str(env, "q\u{0323}\u{0307}")]), 0.0))
}

test "L1-74 case maps, trims, normalize's forms and localeCompare" (sys: &System) {
    Assert(try WithEnv(sys, TransformBody))
}

/// String(value) converts; String(symbol) describes it; new String makes a wrapper whose valueOf is the String.
CtorBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(StrIs(env, CallNative(env, NCtor, word.Undefined, &NoArgs), ""))
    ck.That(StrIs(env, CallNative(env, NCtor, word.Undefined, &[word.Box(1.5)]), "1.5"))
    ck.That(StrIs(env, CallNative(env, NCtor, word.Undefined, &[word.Null]), "null"))
    o := ConstructNative(env, NCtor, &[Str(env, "xy")])
    ck.That(word.IsObject(o) && StrIs(env, CallNative(env, NValueOf, o, &NoArgs), "xy"))
    ck.That(Threw(&*env, CallNative(env, NValueOf, word.BoxInt32(1), &NoArgs)))
}

test "L1-74 the String constructor and valueOf" (sys: &System) {
    Assert(try WithEnv(sys, CtorBody))
}

/// A String built over many chunks: pairs whose units fall on every side of a chunk's end stay pairs, and a long
/// String's lone surrogates are all replaced across toWellFormed's windows.
ChunksBody(env: mut runtime.Env, ck: mut string.Checks) {
    var units: [4101]word.Value = [word.BoxInt32(0xDE00); 4101]
    units[0] = word.BoxInt32(120)
    for i in 0..2050 {
        units[1 + 2 * i] = word.BoxInt32(0xD83D)
    }
    s := CallNative(env, NFromCharCode, word.Undefined, &units)
    ck.That(word.IsString(s) && Units(&*env, s) == 4101)
    ck.That(CallNative(env, NIsWellFormed, s, &NoArgs) == word.True)
    ck.That(NumIs(CallNative(env, NCodePointAt, s, &[word.BoxInt32(4099)]), 128512.0))
}

/// 1,500 lone low surrogates between ASCII letters: 6,000 bytes, three of toWellFormed's windows.
WindowsBody(env: mut runtime.Env, ck: mut string.Checks) {
    var lone: [3000]word.Value = [word.BoxInt32(0xDC00); 3000]
    for i in 0..1500 {
        lone[2 * i] = word.BoxInt32(97)
    }
    t := CallNative(env, NFromCharCode, word.Undefined, &lone)
    w := CallNative(env, NToWellFormed, t, &NoArgs)
    ck.That(Units(&*env, w) == 3000 && CallNative(env, NIsWellFormed, w, &NoArgs) == word.True)
    ck.That(NumIs(CallNative(env, NCharCodeAt, w, &[word.BoxInt32(2999)]), 65533.0))
}

test "L1-74 a String built over many chunks keeps its pairs and is made well-formed across windows" (sys: &System) {
    Assert(try WithEnv(sys, ChunksBody))
    Assert(try WithEnv(sys, WindowsBody))
}

O07AStringBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. WTF-8 Normalize preserves lone surrogates while normalizing adjacent combining sequences (std.text.wtf8).
    // Build "\uD800e\u0301" -> NFC should produce "\uD800\u00E9" (2 UTF-16 units: 0xD800, 0x00E9).
    s_decomp := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(0xD800), word.BoxInt32(0x0065), word.BoxInt32(0x0301)])
    s_nfc := CallNative(env, NNormalize, s_decomp, &[Str(env, "NFC")])
    ck.That(Units(&*env, s_nfc) == 2)
    ck.That(NumIs(CallNative(env, NCharCodeAt, s_nfc, &[word.BoxInt32(0)]), 55296.0))
    ck.That(NumIs(CallNative(env, NCharCodeAt, s_nfc, &[word.BoxInt32(1)]), 233.0))

    // 2. SIMD 16-bit indexOf / lastIndexOf / includes on astral + lone-surrogate strings.
    hay := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(0x00E9), word.BoxInt32(0xD83D), word.BoxInt32(0xDE00), word.BoxInt32(0xDC00), word.BoxInt32(0x00E9), word.BoxInt32(0xD83D), word.BoxInt32(0xDE00)])
    needle := CallNative(env, NFromCharCode, word.Undefined, &[word.BoxInt32(0xDC00), word.BoxInt32(0x00E9)])
    ck.That(NumIs(CallNative(env, NIndexOf, hay, &[needle]), 3.0))
    ck.That(NumIs(CallNative(env, NLastIndexOf, hay, &[Str(env, "\u{1F600}")]), 5.0))
    ck.That(CallNative(env, NIncludes, hay, &[needle]) == word.True)

    // 3. String.prototype[@@iterator] + %StringIteratorPrototype%.next yields astral pairs as single 2-unit strings.
    it := CallNative(env, NSymIter, Str(env, "A\u{1F600}B"), &NoArgs)
    ck.That(word.IsObject(it))
    val_atom := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        ck.That(false)
        return
    }
    done_atom := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        ck.That(false)
        return
    }
    r1 := CallNative(env, NIterNext, it, &NoArgs)
    ck.That(StrIs(env, runtime.GenericGetNamed(env, r1, val_atom), "A") && runtime.GenericGetNamed(env, r1, done_atom) == word.False)
    r2 := CallNative(env, NIterNext, it, &NoArgs)
    ck.That(StrIs(env, runtime.GenericGetNamed(env, r2, val_atom), "\u{1F600}") && runtime.GenericGetNamed(env, r2, done_atom) == word.False)
    r3 := CallNative(env, NIterNext, it, &NoArgs)
    ck.That(StrIs(env, runtime.GenericGetNamed(env, r3, val_atom), "B") && runtime.GenericGetNamed(env, r3, done_atom) == word.False)
    r4 := CallNative(env, NIterNext, it, &NoArgs)
    ck.That(runtime.GenericGetNamed(env, r4, val_atom) == word.Undefined && runtime.GenericGetNamed(env, r4, done_atom) == word.True)

    // 4. Annex B HTML methods escape `"` as `&quot;` in attributes.
    ck.That(StrIs(env, CallNative(env, NAnchor, Str(env, "hi"), &[Str(env, "a\"b")]), "<a name=\"a&quot;b\">hi</a>"))
    ck.That(StrIs(env, CallNative(env, NBold, Str(env, "hi"), &NoArgs), "<b>hi</b>"))
    ck.That(StrIs(env, CallNative(env, NLink, Str(env, "go"), &[Str(env, "https://x?\"y")]), "<a href=\"https://x?&quot;y\">go</a>"))
}

test "O07A String WTF-8 normalize, SIMD 16-bit indexOf/lastIndexOf, StringIterator, and Annex B HTML" (sys: &System) {
    Assert(try WithEnv(sys, O07AStringBody))
}
