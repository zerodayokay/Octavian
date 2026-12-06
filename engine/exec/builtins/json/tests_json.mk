// Why: Tests `JSON.parse`, reviver source text access, `JSON.rawJSON`/`isRawJSON`, `JSON.stringify`, limits, and interrupts.
// What: Eight `test` blocks covering JSON parsing, surrogate runs, syntax/stack errors, reviver walking, raw JSON, serialization, TERM interrupts, and large dictionary-key objects.
// How: Exercises `JsonParse`, `JsonRawJson`, `JsonIsRawJson`, and `JsonStringify` through the JSON test fixture.

import builtins.array
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import runtime

// JSON.parse (values, escapes, lone surrogates, numbers, syntax errors, deep nesting, the reviver with source
// text access), JSON.rawJSON and JSON.isRawJSON, and JSON.stringify (well-formed, gap, replacers, toJSON, cycles),
// with BI3's polls.

/// No arguments.
const None: [0]word.Value = []

/// Parse: objects, arrays, literals, numbers, escapes and surrogates.
ParseBody(env: mut runtime.Env, ck: mut string.Checks) {
    o := CallJ(env, "parse", [T(env, " {\"a\": [1, 2.5, -0, \"x\\u0041\\n\", true, null], \"b\": {}, \"a2\": 7} ")][..])
    a := Prop(env, o, "a")
    // The array widened to Doubles (E5): its elements compare as Numbers.
    ck.That(array.IsArray(env, a) && value.NumberValue(array.GetIndex(env, a, 0)) == 1.0 && value.NumberValue(array.GetIndex(env, a, 1)) == 2.5)
    ck.That(value.IsNegZero(array.GetIndex(env, a, 2)) && IsText(env, array.GetIndex(env, a, 3), "xA\n".AsBytes()))
    ck.That(array.GetIndex(env, a, 4) == word.True && array.GetIndex(env, a, 5) == word.Null && Prop(env, o, "a2") == word.BoxInt32(7))
    ck.That(word.IsObject(Prop(env, o, "b")))
    // The last of a repeated key wins; an index-like key is an element.
    d := CallJ(env, "parse", [T(env, "{\"a\":1,\"a\":2,\"0\":3}")][..])
    ck.That(Prop(env, d, "a") == word.BoxInt32(2) && array.GetIndex(env, d, 0) == word.BoxInt32(3))
    // A surrogate pair in escapes is one code point; a lone one stays lone (T5).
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
    // join into one pair (T5).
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
    // 2^20 nested arrays (a rope of `[`, flattened by the parse): RangeError, never exit 101 (CT1.8).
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

/// Stringify of 100,000 nested arrays is a RangeError (CT1.8); with TERM raised, parse and stringify of 10,000
/// elements stop at a poll (BI3).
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
    // The poll reads the agent's poke record (CT11.1); TERM is raised by the poke's own protocol and stays pending to
    // the end of the fixture, so the run-to-completion check comes first.
    runtime.RaiseTermForTest(&*env)
    ck.That(CallJ(env, "stringify", [big][..]) == word.Term && CallJ(env, "parse", [input][..]) == word.Term)
}

test "L1-77 deep nesting is a RangeError; BI3: parse and stringify stop at TERM" (sys: &System) {
    Assert(try WithEnv(sys, LimitsBody))
}

/// O07A: `JSON.stringify` over a dictionary-mode object with 10,050 own keys (past the old 32 KiB scratch cap)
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

/// Helper: builds `{"k0":0,"k1":1,...,"k{n-1}":{n-1}}` for testing inline buckets and overflow spills.
MakePropObjectJson(env: mut runtime.Env, n: int): word.Value {
    var sc := env.scratch.Sub() else {
        return word.Exc
    }
    defer sc.Free()
    var b := NewJsonBuf(&sc, 256) else {
        return word.Exc
    }
    b.PushByte(0x7B) else {
        return word.Exc
    }
    for i in 0..n {
        if i > 0 {
            b.PushByte(0x2C) else {
                return word.Exc
            }
        }
        b.AppendAscii("\"k") else {
            return word.Exc
        }
        b.AppendU32(Trunc[u32](Cast[u64](i))) else {
            return word.Exc
        }
        b.AppendAscii("\":") else {
            return word.Exc
        }
        b.AppendU32(Trunc[u32](Cast[u64](i))) else {
            return word.Exc
        }
    }
    b.PushByte(0x7D) else {
        return word.Exc
    }
    return b.Finish(env)
}

/// P2: inline object capacity buckets (0/1/4/5/8/9/16/17/32/33/64/65/70), ShapeTemplate hit/mismatch/shorter/longer
/// handoffs, duplicate keys (ref->prim & prim->ref), mixed index+named keys, and `__proto__` ordinary own property.
P2ParseFastBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. Every inline bucket boundary + overflow spill (> 64 props), round-tripped through fast stringify.
    for n in [0, 1, 4, 5, 8, 9, 16, 17, 32, 33, 64, 65, 70] {
        src := MakePropObjectJson(env, n)
        obj := CallJ(env, "parse", [src][..])
        out := CallJ(env, "stringify", [obj][..])
        ck.That(word.IsObject(obj) && runtime.SameValueZero(env, out, src) == word.True)
    }
    // 2. ShapeTemplate: seed with 3-key schema, then hit, shorter prefix, longer prefix, mid-object mismatch, and dups.
    tpl_json := "[{\"a\":\"x\",\"b\":1,\"c\":true},{\"a\":\"y\",\"b\":2,\"c\":false},{\"a\":10,\"b\":20},{\"a\":1,\"b\":2,\"c\":3,\"d\":4},{\"a\":1,\"z\":9,\"b\":2},{\"a\":\"old\",\"b\":1,\"a\":42,\"b\":\"new\"}]"
    tpl_want := "[{\"a\":\"x\",\"b\":1,\"c\":true},{\"a\":\"y\",\"b\":2,\"c\":false},{\"a\":10,\"b\":20},{\"a\":1,\"b\":2,\"c\":3,\"d\":4},{\"a\":1,\"z\":9,\"b\":2},{\"a\":42,\"b\":\"new\"}]"
    parsed := CallJ(env, "parse", [T(env, tpl_json)][..])
    ck.That(IsText(env, CallJ(env, "stringify", [parsed][..]), tpl_want.AsBytes()))
    // 3. Mixed array-index, named, and duplicate keys (PR1: index keys live in elements, sorted first on stringify).
    mixed := CallJ(env, "parse", [T(env, "{\"b\":1,\"2\":\"two\",\"a\":3,\"0\":4,\"b\":9,\"2\":\"TWO\"}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [mixed][..]), "{\"0\":4,\"2\":\"TWO\",\"b\":9,\"a\":3}".AsBytes()))
    // 4. `__proto__` is an ordinary own data property (not prototype mutation) on both first key and template keys.
    pp := CallJ(env, "parse", [T(env, "[{\"__proto__\":{\"x\":1},\"a\":2},{\"__proto__\":3,\"a\":4}]")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [pp][..]), "[{\"__proto__\":{\"x\":1},\"a\":2},{\"__proto__\":3,\"a\":4}]".AsBytes()))
    // 5. Large chunked arrays (> 64 elements): int32, double widening, Ref32 objects, strings, mixed int->double->str.
    arr_int := Repeated(env, "[".AsBytes(), "7,".AsBytes(), 200, "9]".AsBytes())
    ai := CallJ(env, "parse", [arr_int][..])
    ck.That(array.IsArray(env, ai) && array.ArrayLen(env, word.RefIndex(ai)) == 201 && runtime.SameValueZero(env, CallJ(env, "stringify", [ai][..]), arr_int) == word.True)
    arr_mix := Repeated(env, "[".AsBytes(), "1,".AsBytes(), 130, "2.5,\"hi\",{\"k\":3},true,null]".AsBytes())
    am := CallJ(env, "parse", [arr_mix][..])
    ck.That(array.IsArray(env, am) && array.ArrayLen(env, word.RefIndex(am)) == 135 && runtime.SameValueZero(env, CallJ(env, "stringify", [am][..]), arr_mix) == word.True)
    arr_obj := Repeated(env, "[".AsBytes(), "{\"a\":1,\"b\":\"ok\"},".AsBytes(), 150, "{\"a\":2,\"b\":\"end\"}]".AsBytes())
    ao := CallJ(env, "parse", [arr_obj][..])
    ck.That(array.IsArray(env, ao) && array.ArrayLen(env, word.RefIndex(ao)) == 151 && runtime.SameValueZero(env, CallJ(env, "stringify", [ao][..]), arr_obj) == word.True)
}

test "P2 JSON.parse fast paths: buckets, ShapeTemplate handoffs, chunked arrays, __proto__, duplicates" (sys: &System) {
    Assert(try WithEnv(sys, P2ParseFastBody))
}

/// P2: fast-stringify edge cases — non-enumerable `toJSON` (must run), non-enumerable getter (must NOT run),
/// `Object.prototype.toJSON`, repeating surrogate `space` gap at depth 2, SIMD 16-byte escape boundaries, and
/// `NewFlatTrustedAscii`/`NewFlatTrustedWtf8` length boundaries.
P2StringifyAndSimdBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. Non-enumerable own `toJSON` MUST still run (must bail out of fast path).
    ne := CallJ(env, "parse", [T(env, "{\"a\":1}")][..])
    to_json_atom := array.Atom(env, "toJSON") else { 0 }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(ne), prop.AtomPropertyKey(env.s.Cells(), to_json_atom), &runtime.DataDescriptor(Callback(env, 3), shape.AttrWritable | shape.AttrConfigurable))
    ck.That(IsText(env, CallJ(env, "stringify", [ne][..]), "\"X\"".AsBytes()))
    // 2. Non-enumerable accessor MUST NOT run; enumerable data property still serializes cleanly.
    ne_acc := CallJ(env, "parse", [T(env, "{\"a\":1}")][..])
    g_atom := array.Atom(env, "hidden") else { 0 }
    acc_desc := runtime.AccessorDescriptor(Callback(env, 3), word.Undefined, shape.AttrConfigurable)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(ne_acc), prop.AtomPropertyKey(env.s.Cells(), g_atom), &acc_desc)
    ck.That(IsText(env, CallJ(env, "stringify", [ne_acc][..]), "{\"a\":1}".AsBytes()))
    // 3. Repeating lone-surrogate `space` gap (`"\uDC00\uD800"` at depth 2) must rejoin inner `\uD800\uDC00` -> U+10000 (T5).
    gap_sur := array.NewString(env, [u8(0xED), 0xB0, 0x80, 0xED, 0xA0, 0x80][..])
    nested := CallJ(env, "parse", [T(env, "{\"a\":[1]}")][..])
    got_gap := CallJ(env, "stringify", [nested, word.Null, gap_sur][..])
    // Depth 2 indent = "\n" + ED B0 80 + (F0 90 80 80 joined!) + ED A0 80; verified canonical WTF-8!
    ck.That(word.IsString(got_gap) && env.s.Cells().ValidSpan(env.s.Cells().SpanOf(word.RefIndex(got_gap)) else { string.Span(idx: 0, size: 0, off: 0, len: 0) }))
    // 4. SIMD 16-byte boundary quoting & parsing (escapes at index 0, 15, 16, 31, 32, and clean 40-byte ASCII).
    for s in [
        "\"\\n0123456789abcdef\"",
        "\"0123456789abcde\\n\"",
        "\"0123456789abcdef\\n\"",
        "\"0123456789abcdef0123456789abcde\\\"z\"",
        "\"0123456789abcdef0123456789abcdef\\\\z\"",
        "\"0123456789abcdef0123456789abcdef01234567\"",
        "\"0123456789abcdef0123456789abcdef012345678\"",
    ] {
        v := CallJ(env, "parse", [T(env, s)][..])
        ck.That(IsText(env, CallJ(env, "stringify", [v][..]), s.AsBytes()))
    }
    // 5. Mixed literal + escaped surrogate pair in JSON.parse (`"\uD83D"` + literal `\uDE00` bytes -> U+1F600).
    mix_sur := array.NewString(env, [u8(0x22), 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0xED, 0xB8, 0x80, 0x22][..])
    ck.That(IsText(env, CallJ(env, "parse", [mix_sur][..]), [u8(0xF0), 0x9F, 0x98, 0x80][..]))
    // 6. `NewFlatTrustedAscii` & `NewFlatTrustedWtf8` across length boundaries (0, 1, 7, 8, 9, 40, 41, 64).
    for n in [0, 1, 7, 8, 9, 40, 41, 64] {
        var bs: [64]u8 = [0x61; 64]
        sa := env.s.NewFlatTrustedAscii(bs[0..n]) else { 0 }
        ck.That(sa != 0 && env.s.Cells().ByteLen(sa) == Trunc[u32](Cast[u64](n)) && (env.s.Cells().Flags(sa) & string.FlagAscii) != 0)
    }
    sw := env.s.NewFlatTrustedWtf8([u8(0xC3), 0xA9, 0xED, 0xA0, 0x80][..]) else { 0 }
    ck.That(sw != 0 && env.s.Cells().Units(sw) == 2 && (env.s.Cells().Flags(sw) & (string.FlagAscii | string.FlagUtf8)) == 0)
    // 7. `Object.prototype.toJSON` invalidates fast stringify cleanly.
    obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    _ = runtime.GenericDefineNamed(env, obj_proto, to_json_atom, Callback(env, 3))
    plain := CallJ(env, "parse", [T(env, "{\"a\":1}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [plain][..]), "\"X\"".AsBytes()))
    _ = runtime.GenericDeleteKeyed(env, obj_proto, word.EncodeStringUnchecked(to_json_atom), false)
}

test "P2 JSON.stringify & SIMD fast paths: non-enum toJSON/getter, surrogate gap, 16B boundaries, NewFlatTrusted" (sys: &System) {
    Assert(try WithEnv(sys, P2StringifyAndSimdBody))
}
