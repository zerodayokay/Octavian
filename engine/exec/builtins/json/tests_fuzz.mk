// Why: Implements the `json` fuzz target and deterministic corpus regression tests.
// What: `test "json"` and four round-trip/heap-bound regression tests.
// How: Runs each fuzz input as text to `JSON.parse` and as a generated value tree for `JSON.stringify`, checking panic-freedom, spec-valid errors, and `parse(stringify(v))` round-trip invariants.

import builtins.array
import oct_heap.word
import oct_object.realm
import oct_object.string
import oct_object.value
import runtime
import std.mem
import std.testing

test "json" {
    testing.Fuzz(FuzzJson)
}

/// The fixed heap under one input's arena: the reservation tables, the allocators' lists, the natives' scratch and
/// the generator's model. The array lives on the caller's stack (`mk test` runs a test on a 16 MiB stack,
/// engine/front/prism/fuzz.mk).
const JsonFuzzHeapBytes: int = 1 << 20

/// Fuzz target body of `json`: no input panics, and every check of JsonFuzzBody holds. A full fixed heap
/// ends the input before its environment exists.
FuzzJson(data: []u8) {
    held := JsonOnFixedHeap(data, JsonFuzzBody) else {
        return
    }
    // INVARIANT json-fuzz: every call ends as the spec allows, and parse(stringify(v)) round-trips
    Assert(held)
}

/// `body` over `data` in an environment whose lists live in a fixed heap in this frame: whether every check held, or
/// none when the heap was too small to build the environment.
JsonOnFixedHeap(data: []u8, body: InputBody): ?bool {
    var scratch: [JsonFuzzHeapBytes]u8 = [0; JsonFuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..JsonFuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return none
    }
    defer a.Free()
    held := WithInputEnv(&a, data, body) else {
        return none
    }
    return some(held)
}

/// Both halves of one input.
JsonFuzzBody(env: mut runtime.Env, data: []u8, ck: mut string.Checks) {
    j := JsonFns(parse: Method(env, "parse"), stringify: Method(env, "stringify"))
    _ = ParseHalf(env, &j, data, ck)
    _ = GenerateHalf(env, &j, data, ck)
}

/// %JSON%'s two functions.
struct JsonFns {
    parse: word.Value
    stringify: word.Value
}

/// How a call ended.
enum End {
    /// It returned a value.
    Value
    /// A SyntaxError: malformed text.
    Syntax
    /// A RangeError: nesting past the native stack's room, or a String past the length limit (T10).
    Range
    /// An internal error: the fixture's heap is full, which ends the input early.
    Internal
    /// Anything else: a finding.
    Other
}

/// How call result `r` ended; clears the exception it left pending.
EndOf(env: mut runtime.Env, r: word.Value): End {
    if !word.IsSentinel(r) {
        return End.Value
    }
    if r != word.Exc {
        return End.Other
    }
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if e == runtime.PlaceholderError(runtime.ErrorKind.Internal) {
        return End.Internal
    }
    if e == runtime.PlaceholderError(runtime.ErrorKind.RangeError) {
        return End.Range
    }
    if !word.IsObject(e) {
        return End.Other
    }
    proto := runtime.GetPrototypeOf(env, word.RefIndex(e))
    if proto == env.realm.GetIntrinsic(realm.IntrinsicId.SyntaxErrorProto) {
        return End.Syntax
    }
    if proto == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto) {
        return End.Range
    }
    return End.Other
}

/// Records that `r`, a call of stringify or of parse over stringify's text, ended in a value, a RangeError or an
/// internal error (never a SyntaxError: stringify's text is JSON); true when it is a value.
Done(env: mut runtime.Env, r: word.Value, ck: mut string.Checks): bool {
    end := EndOf(env, r)
    ck.That(end == End.Value || end == End.Range || end == End.Internal)
    return end == End.Value
}

/// The parse half: the input's bytes as a String (Latin1Text when they are not WTF-8), parsed; the result, when
/// there is one, round-trips. 1 when a round trip was compared, else 0.
ParseHalf(env: mut runtime.Env, j: &JsonFns, data: []u8, ck: mut string.Checks): int {
    text := InputText(env, data)
    if EndOf(env, text) != End.Value {
        return 0
    }
    v := runtime.Call(env, j.parse, word.Undefined, [text][..])
    end := EndOf(env, v)
    ck.That(end != End.Other)
    if end != End.Value {
        return 0
    }
    // The gap text grows with the square of the nesting (each line is indented once per level): a deep text goes
    // without one, so one input stays well inside the mutation loop's 10 seconds.
    var gap := word.Undefined
    if data.Len() > 0 && Nesting(data) <= MaxGapNesting {
        gap = GapOf(env, data[0])
    }
    return if RoundTrip(env, j, v, gap, ck).IsSome() { 1 } else { 0 }
}

/// The deepest nesting the parse half round-trips under a gap: two lines a level, each indented by up to 64 gaps of
/// 10 code units, is about 41,000 code units of indentation at most.
const MaxGapNesting: int = 64

/// The deepest nesting of `[` and `{` outside strings in JSON text `b`: the parsed value's depth when `b` parses.
Nesting(b: []u8): int {
    var depth := 0
    var deepest := 0
    var in_string := false
    var escaped := false
    for c in b {
        if in_string {
            if escaped {
                escaped = false
            } else if c == 0x5C {
                escaped = true
            } else if c == 0x22 {
                in_string = false
            }
        } else if c == 0x22 {
            in_string = true
        } else if c == 0x5B || c == 0x7B {
            depth += 1
            if depth > deepest {
                deepest = depth
            }
        } else if (c == 0x5D || c == 0x7D) && depth > 0 {
            depth -= 1
        }
    }
    return deepest
}

/// The input as a String: its bytes when they are WTF-8, else each byte as the code point of that value (Latin-1),
/// so mutated bytes still reach the parser.
InputText(env: mut runtime.Env, data: []u8): word.Value {
    if string.Valid(data) {
        return array.NewString(env, data)
    }
    var out := env.scratch.Slice[u8](2 * data.Len()) else {
        return runtime.InternalIn(env)
    }
    var n := 0
    for b in data {
        if b < 0x80 {
            out[n] = b
            n += 1
        } else {
            out[n] = 0xC0 | b >> 6
            out[n + 1] = 0x80 | b & 0x3F
            n += 2
        }
    }
    return array.NewString(env, out[0..n])
}

/// The generate half: the bytes after the first decode to a value (tests_gen.mk) that round-trips, and whose
/// parsed-back value is what the generator's model expects. The number of values generated when a round trip was
/// compared, else 0.
GenerateHalf(env: mut runtime.Env, j: &JsonFns, data: []u8, ck: mut string.Checks): int {
    if data.Len() < 2 {
        return 0
    }
    var g := NewGen(env.scratch, data[1..data.Len()])
    made := g.Value(env, 0)
    if g.failed {
        env.s.agent_cx.pending = word.Undefined
        return 0
    }
    back := RoundTrip(env, j, made.v, GapOf(env, data[0]), ck) else {
        return 0
    }
    ck.That(g.Matches(env, made.node, back, 0))
    return int(MaxNodes - g.budget)
}

/// The white space Strings a gap byte may pick.
const WhiteGaps: [4]str = [" ", "\t", "\n\r", " \t\n \r\t\t\t\t\t\t"]

/// The gap byte `g` picks: a Number of spaces, 0 to 10; one of WhiteGaps (the last longer than 10 code units, so it
/// is cut); or none (undefined).
GapOf(env: mut runtime.Env, g: u8): word.Value {
    k := g % 16
    if k <= 10 {
        return word.BoxInt32(i32(k))
    }
    if k == 15 {
        return word.Undefined
    }
    return array.AtomString(env, WhiteGaps[int(k) - 11])
}

/// The round trip of `v`: its compact text parses back to a value whose compact text is the same, and, when `gap` is
/// not undefined, so does its text under `gap`. The value parsed from the compact text, or none when `v`
/// serializes to nothing or a call ended early (a RangeError or a full heap).
RoundTrip(env: mut runtime.Env, j: &JsonFns, v: word.Value, gap: word.Value, ck: mut string.Checks): ?word.Value {
    compact := runtime.Call(env, j.stringify, word.Undefined, [v][..])
    if !Done(env, compact, ck) || word.IsUndefined(compact) {
        return none
    }
    ck.That(word.IsString(compact))
    back := Reparsed(env, j, compact, compact, ck) else {
        return none
    }
    if !word.IsUndefined(gap) {
        pretty := runtime.Call(env, j.stringify, word.Undefined, [v, word.Null, gap][..])
        if Done(env, pretty, ck) {
            _ = Reparsed(env, j, pretty, compact, ck)
        }
    }
    return some(back)
}

/// Parses `text` and checks that the parsed value's compact text is `compact`: the parsed value, or none when a call
/// ended early.
Reparsed(env: mut runtime.Env, j: &JsonFns, text: word.Value, compact: word.Value, ck: mut string.Checks): ?word.Value {
    back := runtime.Call(env, j.parse, word.Undefined, [text][..])
    if !Done(env, back, ck) {
        return none
    }
    again := runtime.Call(env, j.stringify, word.Undefined, [back][..])
    if !Done(env, again, ck) {
        return none
    }
    ck.That(SameText(env, again, compact))
    return some(back)
}

/// True when `a` and `b` are Strings of the same code units.
SameText(env: mut runtime.Env, a: word.Value, b: word.Value): bool {
    return word.IsString(a) && word.IsString(b) && runtime.SameValueZero(env, a, b) == word.True
}

/// Callback 6: a toJSON method that returns one more each call (1 first), counting on its function's `n` property.
CbCount(env: mut runtime.Env, fp: u64): word.Value {
    n := Prop(env, runtime.CalleeArg(&*env, fp), "n")
    next := if word.IsNumber(n) { word.Box(value.NumberValue(n) + 1.0) } else { word.BoxInt32(1) }
    _ = SetProp(env, runtime.CalleeArg(&*env, fp), "n", next)
    return next
}

/// Seeds of each half reach the round trip's comparison, and a value of every kind round-trips.
ReachBody(env: mut runtime.Env, ck: mut string.Checks) {
    j := JsonFns(parse: Method(env, "parse"), stringify: Method(env, "stringify"))
    // The parse half compares a round trip for JSON text, and none for malformed text.
    for text in ["{\"a\":[1,-0,1e400,\"\\ud800x\"],\"0\":{},\"__proto__\":null}", "[ 0.1 , true ]", "\"\\u0000\""] {
        ck.That(ParseHalf(env, &j, text.AsBytes(), ck) == 1)
    }
    ck.That(ParseHalf(env, &j, "[1,]".AsBytes(), ck) == 0)
    // The gap's bound counts brackets outside strings only.
    ck.That(Nesting("[{\"[\\\"[\":[]}] [".AsBytes()) == 3)
    // Bytes that are not WTF-8 still reach the parser (Latin-1): a quoted 0xFF is a String.
    ck.That(ParseHalf(env, &j, [u8(0x22), 0xFF, 0x22][..], ck) == 1)
    // The generate half: an object of an array (null, true, -0, a String with a lone surrogate) and an `__proto__`
    // member, under gap byte 11 (" ").
    seed := [u8(11), 11, 3, 4, 10, 4, 0, 1, 6, 8, 2, 6, 0x10, 0, 0]
    ck.That(GenerateHalf(env, &j, seed[..], ck) == 8)
    // Top-level undefined serializes to nothing: no round trip.
    ck.That(GenerateHalf(env, &j, [u8(0), 12][..], ck) == 0)
}

test "L3-76 json fuzz: seeds of both halves reach the round-trip comparison" (sys: &System) {
    Assert(try WithEnv(sys, ReachBody))
}

/// The generator makes the value its bytes name, and its model holds the parsed-back value of that value's text.
GeneratorBody(env: mut runtime.Env, ck: mut string.Checks) {
    // [null, true, -0, NaN, undefined] then {"5": 7, "x": undefined}: an array of five and an object whose undefined
    // member is left out.
    bytes := [u8(10), 5, 0, 1, 6, 7, 0, 12, 11, 2, 0, 5, 3, 135, 3, 1, 0x58, 12]
    var g := NewGen(env.scratch, bytes[..])
    arr := g.Value(env, 0)
    ck.That(!g.failed && IsText(env, CallJ(env, "stringify", [arr.v][..]), "[null,true,0,null,null]".AsBytes()))
    obj := g.Value(env, 0)
    ck.That(!g.failed && IsText(env, CallJ(env, "stringify", [obj.v][..]), "{\"5\":7}".AsBytes()))
    // The model matches the parsed-back values, and not other values.
    ck.That(g.Matches(env, arr.node, CallJ(env, "parse", [T(env, "[null,true,0,null,null]")][..]), 0))
    ck.That(!g.Matches(env, arr.node, CallJ(env, "parse", [T(env, "[null,true,-0,null,null]")][..]), 0))
    ck.That(!g.Matches(env, arr.node, CallJ(env, "parse", [T(env, "[null,true,0,null]")][..]), 0))
    ck.That(g.Matches(env, obj.node, CallJ(env, "parse", [T(env, "{\"5\":7}")][..]), 0))
    ck.That(!g.Matches(env, obj.node, CallJ(env, "parse", [T(env, "{\"5\":\"7\"}")][..]), 0))
    ck.That(!g.Matches(env, obj.node, CallJ(env, "parse", [T(env, "[7]")][..]), 0))
}

test "L3-76 json fuzz: the generator's values and its model" (sys: &System) {
    Assert(try WithEnv(sys, GeneratorBody))
}

/// A planted mismatch: a toJSON that answers differently on each call makes the gap text parse back to another value,
/// which the round trip must refuse; without the gap the same value passes.
PlantedBody(env: mut runtime.Env, ck: mut string.Checks) {
    j := JsonFns(parse: Method(env, "parse"), stringify: Method(env, "stringify"))
    var inner := string.Checks.New()
    o := CallJ(env, "parse", [T(env, "{\"x\":{}}")][..])
    _ = SetProp(env, Prop(env, o, "x"), "toJSON", Callback(env, 6))
    ck.That(RoundTrip(env, &j, o, word.Undefined, mut inner).IsSome() && inner.AllHeld())
    var planted := string.Checks.New()
    _ = RoundTrip(env, &j, o, word.BoxInt32(2), mut planted)
    ck.That(!planted.AllHeld())
}

test "L3-76 json fuzz: the round trip refuses a value whose texts differ" (sys: &System) {
    Assert(try WithEnv(sys, PlantedBody))
}

/// 4,096-byte inputs, the mutation loop's largest (doc/std/testing.md:55@e4813f91), of the shapes that cost the target
/// the most, each well formed so that it runs to the round trip's comparison: 2,048 nested arrays, 682 nested objects,
/// a String of 340 escaped lone surrogates and letters, and an array of 682 numbers.
HeavyParseBody(env: mut runtime.Env, data: []u8, ck: mut string.Checks) {
    j := JsonFns(parse: Method(env, "parse"), stringify: Method(env, "stringify"))
    ck.That(ParseHalf(env, &j, data, ck) == 1)
}

/// The generator's heavy input: its round trip is compared after the whole value budget was spent.
HeavyGenBody(env: mut runtime.Env, data: []u8, ck: mut string.Checks) {
    j := JsonFns(parse: Method(env, "parse"), stringify: Method(env, "stringify"))
    ck.That(GenerateHalf(env, &j, data, ck) == int(MaxNodes))
}

/// `s` `count` times, appended to `out`.
Repeat(out: mut List[u8], s: str, count: int): OutOfMemory!void {
    for _ in 0..count {
        for b in s.AsBytes() {
            try out.Push(b)
        }
    }
}

/// HeavyParseBody's four texts and HeavyGenBody's bytes, in `a`.
HeavyInputs(a: &Arena): OutOfMemory![5][]u8 from a {
    var arrays := List[u8].New(a)
    try Repeat(mut arrays, "[", 2048)
    try Repeat(mut arrays, "]", 2048)
    var objects := List[u8].New(a)
    try Repeat(mut objects, "{\"a\":", 682)
    try Repeat(mut objects, "0", 1)
    try Repeat(mut objects, "}", 682)
    var lone := List[u8].New(a)
    try Repeat(mut lone, "\"", 1)
    try Repeat(mut lone, "\\ud800\\u0041", 340)
    try Repeat(mut lone, "\"", 1)
    var numbers := List[u8].New(a)
    try Repeat(mut numbers, "[", 1)
    try Repeat(mut numbers, "1e308,", 682)
    try Repeat(mut numbers, "1]", 1)
    // A gap byte, then `>` (62) throughout: 62 % 13 picks an array and 62 % 9 its 8 children, and at MaxDepth it
    // picks null without shifting the bytes, so arrays of 8 arrays run until the value budget is spent.
    var budget := List[u8].New(a)
    try Repeat(mut budget, "\x0b", 1)
    try Repeat(mut budget, ">", 4095)
    return [arrays.Done()[..], objects.Done()[..], lone.Done()[..], numbers.Done()[..], budget.Done()[..]]
}

test "L3-76 json fuzz: the heaviest 4 KiB inputs fit the target's fixed heap and reach the comparison" (sys: &System) {
    inputs := HeavyInputs(sys.arena).Must()
    for k in 0..4 {
        Assert(inputs[k].Len() <= 4096 && JsonOnFixedHeap(inputs[k], HeavyParseBody).Must())
    }
    Assert(inputs[4].Len() <= 4096 && JsonOnFixedHeap(inputs[4], HeavyGenBody).Must())
}
