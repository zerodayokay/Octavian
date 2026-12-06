// Why: Tests `JSON.parse`, reviver source text access, `JSON.rawJSON`/`isRawJSON`, `JSON.stringify`, limits, and interrupts.
// What: Eight `test` blocks covering JSON parsing, surrogate runs, syntax/stack errors, reviver walking, raw JSON, serialization, TERM interrupts, and large dictionary-key objects.
// How: Exercises `JsonParse`, `JsonRawJson`, `JsonIsRawJson`, and `JsonStringify` through the JSON test fixture.

import builtins.array
import oct_heap.word
import oct_object.realm
import oct_object.string
import oct_object.value
import runtime

/// No arguments.
const None: [0]word.Value = []

/// Parse: objects, arrays, literals, numbers, escapes and surrogates.
ParseBody(env: mut runtime.Env, ck: mut string.Checks) {
    o := CallJ(env, "parse", [T(env, " {\"a\": [1, 2.5, -0, \"x\\u0041\\n\", true, null], \"b\": {}, \"a2\": 7} ")][..])
    a := Prop(env, o, "a")
    // The array widened to Doubles: its elements compare as Numbers.
    ck.That(array.IsArray(env, a) && value.NumberValue(array.GetIndex(env, a, 0)) == 1.0 && value.NumberValue(array.GetIndex(env, a, 1)) == 2.5)
    ck.That(value.IsNegZero(array.GetIndex(env, a, 2)) && IsText(env, array.GetIndex(env, a, 3), "xA\n".AsBytes()))
    ck.That(array.GetIndex(env, a, 4) == word.True && array.GetIndex(env, a, 5) == word.Null && Prop(env, o, "a2") == word.BoxInt32(7))
    ck.That(word.IsObject(Prop(env, o, "b")))
    // The last of a repeated key wins; an index-like key is an element.
    d := CallJ(env, "parse", [T(env, "{\"a\":1,\"a\":2,\"0\":3}")][..])
    ck.That(Prop(env, d, "a") == word.BoxInt32(2) && array.GetIndex(env, d, 0) == word.BoxInt32(3))
    // A surrogate pair in escapes is one code point; a lone one stays lone.
    ck.That(IsText(env, CallJ(env, "parse", [T(env, "\"\\ud83d\\ude00\"")][..]), [u8(0xF0), 0x9F, 0x98, 0x80][..]))
    ck.That(IsText(env, CallJ(env, "parse", [T(env, "\"\\uD800x\"")][..]), [u8(0xED), 0xA0, 0x80, 0x78][..]))
    // Numbers: big, small, exponents, -0, a long integer.
    ck.That(value.NumberValue(CallJ(env, "parse", [T(env, "1e400")][..])) == 1.0 / 0.0)
    ck.That(value.NumberValue(CallJ(env, "parse", [T(env, "123456789012")][..])) == 123456789012.0)
    ck.That(value.NumberValue(CallJ(env, "parse", [T(env, "-1.5E-2")][..])) == -0.015)
    ck.That(CallJ(env, "parse", [T(env, "-12")][..]) == word.BoxInt32(-12))
    // A string longer than the input window, with an escape past it.
    long := Repeated(env, "\"".AsBytes(), "abcdefghij".AsBytes(), 600, "\\t\"".AsBytes())
    lv := CallJ(env, "parse", [long][..])
    ck.That(word.IsString(lv) && env.s.Cells().Units(word.RefIndex(lv)) == 6001)
    // A number token longer than the parser's buffer: 1 then 200 zeros is 1e200.
    ck.That(value.NumberValue(CallJ(env, "parse", [Repeated(env, "1".AsBytes(), "0000000000".AsBytes(), 20, "".AsBytes())][..])) == 1e200)
}

test "L1-77 JSON.parse: values, escapes, surrogates, numbers and long strings" (sys: &System) {
    Assert(try WithEnv(sys, ParseBody))
}

/// Parse: runs of lone surrogates longer than the slow path's run buffer, and a pair split at its flush.
SurrogateRunBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 100 escaped lone high surrogates: 100 code units, 300 bytes.
    lone := CallJ(env, "parse", [Repeated(env, "\"".AsBytes(), "\\ud800".AsBytes(), 100, "\"".AsBytes())][..])
    ck.That(word.IsString(lone) && env.s.Cells().Units(word.RefIndex(lone)) == 100)
    // 83 highs fill the run past its flush mark, so the low after them meets the last high across a flush: they
    // join into one pair.
    want := Repeated(env, "".AsBytes(), [u8(0xED), 0xA0, 0x80][..], 82, [u8(0xF0), 0x90, 0x80, 0x80][..])
    got := CallJ(env, "parse", [Repeated(env, "\"".AsBytes(), "\\ud800".AsBytes(), 83, "\\udc00\"".AsBytes())][..])
    ck.That(runtime.SameValueZero(env, got, want) == word.True && env.s.Cells().Units(word.RefIndex(got)) == 84)
}

test "L1-77 JSON.parse: long runs of lone surrogates, and a pair split across the run's flush" (sys: &System) {
    Assert(try WithEnv(sys, SurrogateRunBody))
}

/// Parse: each malformed text is a SyntaxError at its first bad character; deep nesting is a RangeError.
ErrorBody(env: mut runtime.Env, ck: mut string.Checks) {
    for text in ["", "{", "[1,]", "01", "1.", "-", "\"\\x\"", "{\"a\" 1}", "tru", "1 2", "[1}", "\"\\u12\"", "{\"a\":1,}", "nul"] {
        ck.That(Threw(env, CallJ(env, "parse", [T(env, text)][..]), realm.IntrinsicId.SyntaxErrorProto))
    }
    // A raw control character inside a string.
    ck.That(Threw(env, CallJ(env, "parse", [array.NewString(env, [u8(0x22), 0x01, 0x22][..])][..]), realm.IntrinsicId.SyntaxErrorProto))
    // 2^20 nested arrays (a rope of `[`, flattened by the parse): RangeError, never exit 101.
    var s := T(env, "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[")
    for _ in 0..15 {
        s = word.EncodeStringUnchecked(env.s.Concat(word.RefIndex(s), word.RefIndex(s)) else { 0 })
    }
    ck.That(Threw(env, CallJ(env, "parse", [s][..]), realm.IntrinsicId.RangeErrorProto))
}

test "L1-77 JSON.parse: SyntaxError at the first bad character, RangeError for deep nesting" (sys: &System) {
    Assert(try WithEnv(sys, ErrorBody))
}

/// The reviver: source text access for primitives, deletion by undefined.
ReviverBody(env: mut runtime.Env, ck: mut string.Checks) {
    o := CallJ(env, "parse", [T(env, "{\"n\": 1.50, \"s\": \"a\\u0062\", \"arr\": [1e2, true]}"), Callback(env, 0)][..])
    ck.That(IsText(env, Prop(env, o, "n"), "1.50".AsBytes()) && IsText(env, Prop(env, o, "s"), "\"a\\u0062\"".AsBytes()))
    arr := Prop(env, o, "arr")
    ck.That(IsText(env, array.GetIndex(env, arr, 0), "1e2".AsBytes()) && IsText(env, array.GetIndex(env, arr, 1), "true".AsBytes()))
    // A top-level primitive gets its source too.
    ck.That(IsText(env, CallJ(env, "parse", [T(env, " -0.0 "), Callback(env, 0)][..]), "-0.0".AsBytes()))
    // Undefined from the reviver deletes the property (a hole in an array).
    r := CallJ(env, "parse", [T(env, "[1,2,3]"), Callback(env, 1)][..])
    ck.That(array.GetIndex(env, r, 0) == word.BoxInt32(1) && array.HasIndex(env, r, 1) == word.False && array.GetIndex(env, r, 2) == word.BoxInt32(3))
    q := CallJ(env, "parse", [T(env, "{\"a\":2,\"b\":3}"), Callback(env, 1)][..])
    ck.That(Prop(env, q, "a") == word.Undefined && Prop(env, q, "b") == word.BoxInt32(3))
}

test "L1-77 JSON.parse's reviver: source text access and deletion" (sys: &System) {
    Assert(try WithEnv(sys, ReviverBody))
}

/// JSON.rawJSON and JSON.isRawJSON, and a raw value in stringify.
RawBody(env: mut runtime.Env, ck: mut string.Checks) {
    raw := CallJ(env, "rawJSON", [T(env, "1e1000")][..])
    ck.That(word.IsObject(raw) && CallJ(env, "isRawJSON", [raw][..]) == word.True && IsText(env, Prop(env, raw, "rawJSON"), "1e1000".AsBytes()))
    ck.That(CallJ(env, "isRawJSON", [CallJ(env, "parse", [T(env, "{}")][..])][..]) == word.False && CallJ(env, "isRawJSON", [word.BoxInt32(1)][..]) == word.False)
    for text in ["", "{}", " 1", "1 ", "[1]", "-", "\"a"] {
        ck.That(Threw(env, CallJ(env, "rawJSON", [T(env, text)][..]), realm.IntrinsicId.SyntaxErrorProto))
    }
    arr := array.NewArray(env, 0)
    _ = array.StoreElement(env, word.RefIndex(arr), 0, raw)
    ck.That(IsText(env, CallJ(env, "stringify", [arr][..]), "[1e1000]".AsBytes()))
}

test "L1-77 JSON.rawJSON and JSON.isRawJSON" (sys: &System) {
    Assert(try WithEnv(sys, RawBody))
}

/// Stringify: a round trip, omitted and null values, well-formed strings, gaps, replacers, toJSON, cycles.
StringifyBody(env: mut runtime.Env, ck: mut string.Checks) {
    text := "{\"a\":[1,\"x\\n\\\"\",null,true,false],\"b\":{\"c\":0},\"d\":1.5,\"0\":\"e\"}"
    canonical := "{\"0\":\"e\",\"a\":[1,\"x\\n\\\"\",null,true,false],\"b\":{\"c\":0},\"d\":1.5}"
    v := CallJ(env, "parse", [T(env, text)][..])
    ck.That(IsText(env, CallJ(env, "stringify", [v][..]), canonical.AsBytes()))
    // A function member is left out; a function element is null; NaN and infinities are null; -0 is 0.
    o := CallJ(env, "parse", [T(env, "{\"f\":1,\"g\":[1,2]}")][..])
    _ = runtime.GenericSetNamed(env, o, array.Atom(env, "f") else { 0 }, Callback(env, 0), true)
    g := Prop(env, o, "g")
    _ = array.SetIndex(env, g, 0, Callback(env, 0))
    _ = array.SetIndex(env, g, 1, word.Box(0.0 / 0.0))
    ck.That(IsText(env, CallJ(env, "stringify", [o][..]), "{\"g\":[null,null]}".AsBytes()))
    ck.That(IsText(env, CallJ(env, "stringify", [word.Box(-0.0)][..]), "0".AsBytes()) && CallJ(env, "stringify", [Callback(env, 0)][..]) == word.Undefined)
    // Well-formed: a lone surrogate is escaped, a pair kept, a control character escaped.
    ck.That(IsText(env, CallJ(env, "stringify", [array.NewString(env, [u8(0xED), 0xA0, 0x80, 0x01][..])][..]), "\"\\ud800\\u0001\"".AsBytes()))
    ck.That(IsText(env, CallJ(env, "stringify", [array.NewString(env, [u8(0xF0), 0x9F, 0x98, 0x80][..])][..]), [u8(0x22), 0xF0, 0x9F, 0x98, 0x80, 0x22][..]))
    // A gap: a Number of spaces, at most 10; a String's first 10 code units.
    n := CallJ(env, "parse", [T(env, "{\"a\":[1],\"b\":{}}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [n, word.Null, word.BoxInt32(2)][..]), "{\n  \"a\": [\n    1\n  ],\n  \"b\": {}\n}".AsBytes()))
    ck.That(IsText(env, CallJ(env, "stringify", [n, word.Null, T(env, "------------")][..]), "{\n----------\"a\": [\n--------------------1\n----------],\n----------\"b\": {}\n}".AsBytes()))
    // A replacer function and a replacer array.
    r := CallJ(env, "parse", [T(env, "{\"a\":1,\"b\":2,\"c\":3}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [r, Callback(env, 2)][..]), "{\"a\":1,\"c\":3}".AsBytes()))
    keys := CallJ(env, "parse", [T(env, "[\"c\",\"a\",\"c\",1]")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [r, keys][..]), "{\"c\":3,\"a\":1}".AsBytes()))
    // toJSON.
    t := CallJ(env, "parse", [T(env, "{\"x\":{}}")][..])
    _ = runtime.GenericSetNamed(env, Prop(env, t, "x"), array.Atom(env, "toJSON") else { 0 }, Callback(env, 3), true)
    ck.That(IsText(env, CallJ(env, "stringify", [t][..]), "{\"x\":\"X\"}".AsBytes()))
    // A cycle is a TypeError; a Boolean wrapper serializes as its [[BooleanData]].
    c := CallJ(env, "parse", [T(env, "{\"self\":null}")][..])
    _ = runtime.GenericSetNamed(env, c, array.Atom(env, "self") else { 0 }, c, true)
    ck.That(Threw(env, CallJ(env, "stringify", [c][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(IsText(env, CallJ(env, "stringify", [runtime.ToObject(env, word.True)][..]), "true".AsBytes()))
}

test "L1-77 JSON.stringify: round trip, omissions, well-formed strings, gap, replacers, toJSON, cycles" (sys: &System) {
    Assert(try WithEnv(sys, StringifyBody))
}

/// Stringify of 100,000 nested arrays is a RangeError; with TERM raised, parse and stringify of 10,000
/// elements stop at a poll.
LimitsBody(env: mut runtime.Env, ck: mut string.Checks) {
    var nest := array.NewArray(env, 0)
    for _ in 0..100000 {
        outer := array.NewArray(env, 0)
        _ = array.StoreElement(env, word.RefIndex(outer), 0, nest)
        nest = outer
    }
    ck.That(Threw(env, CallJ(env, "stringify", [nest][..]), realm.IntrinsicId.RangeErrorProto))
    big := array.NewArray(env, 0)
    for i in 0..10000 {
        _ = array.StoreElement(env, word.RefIndex(big), Trunc[u32](Cast[u64](i)), word.BoxInt32(1))
    }
    input := Repeated(env, "[".AsBytes(), "1,".AsBytes(), 5000, "1]".AsBytes())
    ck.That(array.IsArray(env, CallJ(env, "parse", [input][..])))
    // The poll reads the agent's poke record; TERM is raised by the poke's own protocol and stays pending to
    // the end of the fixture, so the run-to-completion check comes first.
    runtime.RaiseTermForTest(&*env)
    ck.That(CallJ(env, "stringify", [big][..]) == word.Term && CallJ(env, "parse", [input][..]) == word.Term)
}

test "L1-77 deep nesting is a RangeError; BI3: parse and stringify stop at TERM" (sys: &System) {
    Assert(try WithEnv(sys, LimitsBody))
}

/// `JSON.stringify` over a dictionary-mode object with 10,050 own keys (past the old 32 KiB scratch cap)
/// plus Moving Nursery GC safety via `env.root_scope` + `coll.SmallList[u32, 64]`.
ManyKeysBody(env: mut runtime.Env, ck: mut string.Checks) {
    o := CallJ(env, "parse", [T(env, "{}")][..])
    t := runtime.ReserveTopWith(env, [o][..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    var kbuf: [16]u8 = [0; 16]
    kbuf[0] = b'k'
    for i in 0..10050 {
        var n := 15
        var x := i
        for {
            kbuf[n] = 0x30 + Trunc[u8](Cast[u64](x % 10))
            x = x / 10
            if x == 0 {
                break
            }
            n -= 1
        }
        kbuf[n - 1] = b'k'
        atom := env.s.InternBytes(env.atoms, kbuf[n - 1..16]) else {
            ck.That(false)
            return
        }
        r := runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), atom, word.BoxInt32(Trunc[i32](i)))
        if word.IsSentinel(r) {
            ck.That(false)
            return
        }
    }
    // Force a collection right before stringifying 10,050 keys.
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    s := CallJ(env, "stringify", [t.Load(&*env.vs, 0)][..])
    ck.That(word.IsString(s) && env.s.Cells().Units(word.RefIndex(s)) > 100000)
}

test "O07A JSON.stringify scales cleanly to 10,050+ dictionary keys via env.scratch.Sub and SmallList" (sys: &System) {
    Assert(try WithEnv(sys, ManyKeysBody))
}
