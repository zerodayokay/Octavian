// Why: Non-regex String.prototype search methods locate substrings and check prefixes/suffixes accurately on WTF-8 strings.
//
// What: IsRegExp, HasLoneSurrogate, StringIndexOfWords, StringProtoIndexOf, StringProtoIncludes, StringProtoStartsWith, StringProtoEndsWith, and StringProtoLastIndexOf.
//
// How: Searches flattened WTF-8 bytes directly when neither string holds lone surrogates, and decodes to UTF-16 in a scratch sub-arena with std.simd acceleration otherwise.

import builtins.math
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.string
import oct_object.value
import runtime
import stdrt = std.runtime
import std.simd
import wtf8 = std.text.wtf8

/// Linear GC root guard backed by `env.root_scope` (with fallback when unit fixtures pass `root_scope: none`).
linear view struct StrRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

PushStrRoot(rs: ?&stdrt.RootScope, v: word.Value): StrRoot from rs {
    if s := rs {
        return StrRoot(root: some(s.Push(v)), fallback: v)
    }
    return StrRoot(root: none, fallback: v)
}

StrRoot.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

StrRoot.Pop(self) {
    StrRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

// ECMA-262 7.2.6 IsRegExp (sec-isregexp)
/// Reports whether `argument` is a RegExp (`word.True`, `word.False`, or a sentinel if `@@match` getter threw).
export IsRegExp(env: mut runtime.Env, argument: word.Value): word.Value {
    // 1. If argument is not an Object, return false.
    if !word.IsObject(argument) {
        return word.False
    }
    arg_r := PushStrRoot(env.root_scope, argument)
    defer arg_r.Pop()
    // 2. Let matcher be ? Get(argument, %Symbol.match%).
    if env.names.match_ != 0 {
        cur := arg_r.Get()
        pk := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.match_))
        matcher := runtime.GetProperty(env, word.RefIndex(cur), pk, cur)
        if word.IsSentinel(matcher) {
            return matcher
        }
        // 3. If matcher is not undefined, return ToBoolean(matcher).
        if !word.IsUndefined(matcher) {
            return runtime.ToBoolean(env, matcher)
        }
    }
    // 4. If argument has a [[RegExpMatcher]] internal slot, return true. 5. Return false.
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(word.RefIndex(arg_r.Get())))
    return word.BoxBool(rec.instance_type == cell.InstanceRegExp)
}

/// A String's bytes in place and its flags, read once per search.
struct Text {
    span: string.Span
    units: u64
    ascii: bool
    /// No lone surrogate: by the flag, or by a scan when the flag was not kept (a rope's or slice's).
    clean: bool
}

/// S's and the search string's Texts, both flattened first (in place; may collect), then read with no
/// allocation; none when the heap cannot flatten one.
struct Texts {
    hs: Text
    nd: Text
}

/// The Texts of rooted S and search string `r`.
TextsOf(env: mut runtime.Env, r: &Rooted): ?Texts {
    if !Flatten(env, r.S(&*env.vs)) || !Flatten(env, r.Second(&*env.vs)) {
        return none
    }
    hs := TextNow(&*env, r.S(&*env.vs)) else {
        return none
    }
    nd := TextNow(&*env, r.Second(&*env.vs)) else {
        return none
    }
    return some(Texts(hs: hs, nd: nd))
}

/// The Text of flattened String `s`, with no allocation; none for a rope.
TextNow(env: &runtime.Env, s: word.Value): ?Text {
    span := SpanNow(env, s) else {
        return none
    }
    ascii := IsAscii(env, s)
    var clean := ascii || IsUtf8(env, s)
    if !clean {
        b := env.s.Cells().SpanBytes(span) else {
            return none
        }
        clean = !HasLoneSurrogate(b)
    }
    return some(Text(span: span, units: Units(env, s), ascii: ascii, clean: clean))
}

/// True when WTF-8 `b` holds a lone surrogate: in canonical WTF-8 a surrogate is only ever ED A0..BF xx.
export HasLoneSurrogate(b: []u8): bool {
    var i := 0
    for {
        at := IndexByteFrom(b, 0xED, i) else {
            return false
        }
        if at + 1 < b.Len() && b[at + 1] >= 0xA0 {
            return true
        }
        i = at + 1
    }
}

/// The byte offset of unit `unit` of `b`, or of the next sequence when `unit` is the low half of a pair (`skipped`
/// then counts that one unit).
struct ByteAt {
    byte: int
    skipped: u64
}

/// Where unit `unit` of Text `t` (bytes `b`) begins: unit i is byte i in an ASCII string.
LocateUnit(t: &Text, b: []u8, unit: u64): ByteAt {
    if t.ascii {
        return ByteAt(byte: Cast[int](unit), skipped: 0)
    }
    p := string.Advance(b, string.Pos(byte: 0, odd: false), unit)
    if p.odd {
        // The unit is a pair's low half: no clean search string starts there, so the search starts after the pair.
        return ByteAt(byte: Cast[int](p.byte) + 4, skipped: 1)
    }
    return ByteAt(byte: Cast[int](p.byte), skipped: 0)
}

/// The offset of the first byte `c` of `b` at or after `from`, or none (std.simd's vector scan).
IndexByteFrom(b: []u8, c: u8, from: int): ?int {
    if from >= b.Len() {
        return none
    }
    at := simd.IndexByte(b[from..b.Len()], c) else {
        return none
    }
    return some(from + at)
}

/// True when hay[at..at + needle.Len()] is `needle`.
Same(hay: []u8, at: int, needle: []u8): bool {
    for j in 0..needle.Len() {
        if hay[at + j] != needle[j] {
            return false
        }
    }
    return true
}

/// The UTF-16 code unit count of b[from..to].
UnitsIn(b: []u8, from: int, to: int): u64 {
    return string.Summarize(b[from..to]).units
}

// ECMA-262 6.1.4.1 StringIndexOf (sec-stringindexof)
/// StringIndexOf(S, searchValue, fromIndex) over rooted S and searchValue `r`: the least unit index at or after
/// `from` where searchValue occurs in S, or none (also when the heap cannot flatten one).
IndexOf(env: mut runtime.Env, r: &Rooted, from: u64): ?u64 {
    // 1. Let len be the length of string. 2. If searchValue is the empty String and fromIndex <= len, return
    // fromIndex. 3. Let searchLen be the length of searchValue.
    ts := TextsOf(env, r) else {
        return none
    }
    hs := ts.hs
    nd := ts.nd
    if nd.units == 0 {
        return if from <= hs.units { some(from) } else { none }
    }
    if !nd.clean {
        return SimdIndexOf16(env, &hs, &nd, from)
    }
    // 4. For each integer i such that fromIndex <= i <= len - searchLen, in ascending order: a. Let candidate be the
    // substring of string from i to i + searchLen. b. If candidate is searchValue, return i. 5. Return not-found.
    cl := env.s.Cells()
    hay := cl.SpanBytes(hs.span) else {
        return none
    }
    needle := cl.SpanBytes(nd.span) else {
        return none
    }
    start := LocateUnit(&hs, hay, from)
    if start.byte > hay.Len() {
        return none
    }
    at := string.FindBytes(hay, needle, start.byte) else {
        return none
    }
    if hs.ascii {
        return some(Cast[u64](at))
    }
    return some(from + start.skipped + UnitsIn(hay, start.byte, at))
}

/// SIMD-accelerated UTF-16 `StringIndexOf` (`std.simd.IndexUnit16` / `std.simd.IndexSub16`) over flattened `hs` and `nd`.
SimdIndexOf16(env: mut runtime.Env, hs: &Text, nd: &Text, from: u64): ?u64 {
    if nd.units > hs.units || from > hs.units - nd.units {
        return none
    }
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    cl := env.s.Cells()
    hay_b := cl.SpanBytes(hs.span) else {
        return none
    }
    nd_b := cl.SpanBytes(nd.span) else {
        return none
    }
    w_hay := wtf8.Wtf8.From(hay_b) else {
        return none
    }
    w_nd := wtf8.Wtf8.From(nd_b) else {
        return none
    }
    hay_u := wtf8.ToUtf16(&sc, w_hay) else {
        return none
    }
    nd_u := wtf8.ToUtf16(&sc, w_nd) else {
        return none
    }
    start := Cast[int](from)
    if start > hay_u.Len() || nd_u.Len() == 0 {
        return if nd_u.Len() == 0 && from <= hs.units { some(from) } else { none }
    }
    if nd_u.Len() == 1 {
        rel := simd.IndexUnit16(hay_u[start..], nd_u[0]) else {
            return none
        }
        return some(from + Cast[u64](rel))
    }
    rel := simd.IndexSub16(hay_u[start..], nd_u) else {
        return none
    }
    return some(from + Cast[u64](rel))
}

/// SIMD-accelerated UTF-16 `StringLastIndexOf` (`std.simd.IndexUnit16` / `std.simd.IndexSub16`) up to `top`.
SimdLastIndexOf16(env: mut runtime.Env, hs: &Text, nd: &Text, top: u64): ?u64 {
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    cl := env.s.Cells()
    hay_b := cl.SpanBytes(hs.span) else {
        return none
    }
    nd_b := cl.SpanBytes(nd.span) else {
        return none
    }
    w_hay := wtf8.Wtf8.From(hay_b) else {
        return none
    }
    w_nd := wtf8.Wtf8.From(nd_b) else {
        return none
    }
    hay_u := wtf8.ToUtf16(&sc, w_hay) else {
        return none
    }
    nd_u := wtf8.ToUtf16(&sc, w_nd) else {
        return none
    }
    m := nd_u.Len()
    if m == 0 {
        return some(top)
    }
    limit := Cast[int](top)
    if limit + m > hay_u.Len() {
        return none
    }
    window := hay_u[0..limit + m]
    var best: ?u64 = none
    var pos := 0
    for pos <= limit {
        rel := if m == 1 {
            simd.IndexUnit16(window[pos..], nd_u[0])
        } else {
            simd.IndexSub16(window[pos..], nd_u)
        }
        found := rel else {
            break
        }
        at := pos + found
        if at > limit {
            break
        }
        best = some(Cast[u64](at))
        pos = at + 1
    }
    return best
}

/// SIMD-accelerated UTF-16 region equality (`std.simd.Equal16`) at unit index `at`.
SimdRegionMatches16(env: mut runtime.Env, hs: &Text, nd: &Text, at: u64): bool {
    var sc := env.scratch.Sub() else {
        return false
    }
    defer sc.Free()
    cl := env.s.Cells()
    hay_b := cl.SpanBytes(hs.span) else {
        return false
    }
    nd_b := cl.SpanBytes(nd.span) else {
        return false
    }
    w_hay := wtf8.Wtf8.From(hay_b) else {
        return false
    }
    w_nd := wtf8.Wtf8.From(nd_b) else {
        return false
    }
    hay_u := wtf8.ToUtf16(&sc, w_hay) else {
        return false
    }
    nd_u := wtf8.ToUtf16(&sc, w_nd) else {
        return false
    }
    start := Cast[int](at)
    m := nd_u.Len()
    if start + m > hay_u.Len() {
        return false
    }
    return simd.Equal16(hay_u[start..start + m], nd_u)
}

/// Exported `StringIndexOf(hay, needle, from)` for sibling builtin modules (`builtins.regexp` replace/replaceAll/split).
/// Roots `hay` and `needle` via `Env.root_scope` across flattening and uses `std.simd.IndexUnit16` / `FindBytes`.
export StringIndexOfWords(env: mut runtime.Env, hay_w: word.Value, needle_w: word.Value, from: u64): ?u64 {
    hay_r := PushStrRoot(env.root_scope, hay_w)
    defer hay_r.Pop()
    nd_r := PushStrRoot(env.root_scope, needle_w)
    defer nd_r.Pop()
    if !Flatten(env, hay_r.Get()) || !Flatten(env, nd_r.Get()) {
        return none
    }
    hs := TextNow(&*env, hay_r.Get()) else {
        return none
    }
    nd := TextNow(&*env, nd_r.Get()) else {
        return none
    }
    if nd.units == 0 {
        return if from <= hs.units { some(from) } else { none }
    }
    if !nd.clean {
        return SimdIndexOf16(env, &hs, &nd, from)
    }
    cl := env.s.Cells()
    hay := cl.SpanBytes(hs.span) else {
        return none
    }
    needle := cl.SpanBytes(nd.span) else {
        return none
    }
    start := LocateUnit(&hs, hay, from)
    if start.byte > hay.Len() {
        return none
    }
    at := string.FindBytes(hay, needle, start.byte) else {
        return none
    }
    if hs.ascii {
        return some(Cast[u64](at))
    }
    return some(from + start.skipped + UnitsIn(hay, start.byte, at))
}

/// True when the rooted search string occurs in rooted S at unit `at` (the region compare of startsWith and
/// endsWith).
RegionMatches(env: mut runtime.Env, r: &Rooted, at: u64): bool {
    ts := TextsOf(env, r) else {
        return false
    }
    hs := ts.hs
    nd := ts.nd
    if at + nd.units > hs.units {
        return false
    }
    if !nd.clean {
        return SimdRegionMatches16(env, &hs, &nd, at)
    }
    cl := env.s.Cells()
    hay := cl.SpanBytes(hs.span) else {
        return false
    }
    needle := cl.SpanBytes(nd.span) else {
        return false
    }
    start := LocateUnit(&hs, hay, at)
    // A clean, non-empty search string never starts at a pair's low half.
    if start.skipped != 0 && nd.units > 0 {
        return false
    }
    return start.byte + needle.Len() <= hay.Len() && Same(hay, start.byte, needle)
}

/// The steps of indexOf and lastIndexOf: 1. RequireObjectCoercible(this). 2. S = ? ToString(O).
/// 3. searchStr = ? ToString(searchString), rooted by StrMethod; argument 1 is the position.
Search(env: mut runtime.Env, fp: u64, steps: StrBody): word.Value {
    return StrMethod(env, fp, 2, true, 0, steps)
}

/// The steps of includes, startsWith, and endsWith (ECMA-262 22.1.3.7/.8/.24):
/// 1-2. S = ? ToString(? RequireObjectCoercible(this)).
/// 3-4. If ? IsRegExp(searchString) is true, throw a TypeError exception.
/// 5. searchStr = ? ToString(searchString).
SearchNoRegExp(env: mut runtime.Env, fp: u64, steps: StrBody): word.Value {
    // Fast path: when both `this` and `searchString` are String primitives, `IsRegExp` is guaranteed false.
    if word.IsString(runtime.ThisArg(&*env, fp)) && word.IsString(runtime.Arg(&*env, fp, 0)) {
        return steps(env, &Rooted(fp: fp, t: none))
    }
    t := runtime.Reserve(env, fp, 2, RootOwn) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    r := Rooted(fp: fp, t: some(t))
    s := ThisStr(env, fp)
    if word.IsSentinel(s) {
        return s
    }
    r.Store(mut *env.vs, RootS, s)
    is_re := IsRegExp(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(is_re) {
        return is_re
    }
    if is_re == word.True {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "First argument to String.prototype search method must not be a regular expression")
    }
    a := ArgStr(env, fp, 0)
    if word.IsSentinel(a) {
        return a
    }
    r.Store(mut *env.vs, RootT, a)
    return steps(env, &r)
}

/// The position argument `i` clamped into [0, len] (? ToIntegerOrInfinity then the clamp), as a Number word holding
/// the unit index, or a sentinel.
PositionArg(env: mut runtime.Env, fp: u64, i: u32, len: u64): word.Value {
    pos := IntArg(env, fp, i)
    if word.IsSentinel(pos) {
        return pos
    }
    return value.FromNumber(Cast[f64](Clamp(value.NumberValue(pos), len)))
}

// ECMA-262 22.1.3.9 String.prototype.indexOf (sec-string.prototype.indexof)
/// String.prototype.indexOf as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1-3. S and searchStr.
    return Search(env, fp, IndexOfSteps)
}

/// indexOf's steps 4 to 10 over rooted S and searchStr.
IndexOfSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 4. Let pos be ? ToIntegerOrInfinity(position). 5-7. Let start be the result of clamping pos between 0 and len.
    start := PositionArg(env, r.fp, 1, Units(&*env, r.S(&*env.vs)))
    if word.IsSentinel(start) {
        return start
    }
    // 8. Let result be StringIndexOf(S, searchStr, start). 9. If result is not-found, return -1. 10. Return result.
    at := IndexOf(env, r, Cast[u64](value.NumberValue(start))) else {
        return word.BoxInt32(-1)
    }
    return value.FromNumber(Cast[f64](at))
}

// ECMA-262 22.1.3.8 String.prototype.includes (sec-string.prototype.includes)
/// String.prototype.includes as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoIncludes(env: mut runtime.Env, fp: u64): word.Value {
    // 1-5. S, IsRegExp (ECMA-262 7.2.8) and searchStr.
    return SearchNoRegExp(env, fp, IncludesSteps)
}

/// includes' steps 6 to 12 over rooted S and searchStr.
IncludesSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 6. Let pos be ? ToIntegerOrInfinity(position). 7-9. start, clamped.
    start := PositionArg(env, r.fp, 1, Units(&*env, r.S(&*env.vs)))
    if word.IsSentinel(start) {
        return start
    }
    // 10. Let index be StringIndexOf(S, searchStr, start). 11. If index is not-found, return false. 12. Return true.
    return word.BoxBool(IndexOf(env, r, Cast[u64](value.NumberValue(start))).IsSome())
}

// ECMA-262 22.1.3.24 String.prototype.startsWith (sec-string.prototype.startswith)
/// String.prototype.startsWith as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoStartsWith(env: mut runtime.Env, fp: u64): word.Value {
    // 1-5. S, IsRegExp (ECMA-262 7.2.8) and searchStr.
    return SearchNoRegExp(env, fp, StartsWithSteps)
}

/// startsWith's steps 6 to 13 over rooted S and searchStr.
StartsWithSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 6. Let len be the length of S. 7. If position is undefined, let pos be 0; else ? ToIntegerOrInfinity(position).
    // 8. Let start be the result of clamping pos between 0 and len.
    start := PositionArg(env, r.fp, 1, Units(&*env, r.S(&*env.vs)))
    if word.IsSentinel(start) {
        return start
    }
    // 9. Let searchLength be the length of searchStr. 10. If searchLength = 0, return true. 11-13. If start +
    // searchLength > len, return false; else whether the substring of S from start is searchStr.
    return word.BoxBool(RegionMatches(env, r, Cast[u64](value.NumberValue(start))))
}

// ECMA-262 22.1.3.7 String.prototype.endsWith (sec-string.prototype.endswith)
/// String.prototype.endsWith as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoEndsWith(env: mut runtime.Env, fp: u64): word.Value {
    // 1-5. S, IsRegExp (ECMA-262 7.2.8) and searchStr.
    return SearchNoRegExp(env, fp, EndsWithSteps)
}

/// endsWith's steps 6 to 14 over rooted S and searchStr.
EndsWithSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 6. Let len be the length of S. 7. If endPosition is undefined, let pos be len; else ? ToIntegerOrInfinity.
    // 8. Let end be the result of clamping pos between 0 and len.
    len := Units(&*env, r.S(&*env.vs))
    var end := len
    if !word.IsUndefined(runtime.Arg(&*env, r.fp, 1)) {
        e := PositionArg(env, r.fp, 1, len)
        if word.IsSentinel(e) {
            return e
        }
        end = Cast[u64](value.NumberValue(e))
    }
    // 9. Let searchLength be the length of searchStr. 10. If searchLength = 0, return true. 11. Let start be end -
    // searchLength. 12. If start < 0, return false. 13-14. Whether the substring from start to end is searchStr.
    n := Units(&*env, r.Second(&*env.vs))
    if n > end {
        return word.False
    }
    return word.BoxBool(RegionMatches(env, r, end - n))
}

// The search position is already a number and both strings are primitive.
// On ASCII text the inclusive UTF-16 bound is also a byte index. A first
// call on a rope takes the flattening path below and may leave a thin cell.
AsciiLastIndexOf(env: &runtime.Env, fp: u64): ?word.Value {
    pos := runtime.Arg(env, fp, 1)
    if !word.IsInt32(pos) { return none }
    receiver := runtime.ThisArg(env, fp)
    key := runtime.Arg(env, fp, 0)
    if !word.IsString(receiver) || !word.IsString(key) { return none }
    cells := env.s.Cells()
    needle := cells.AsciiBytes(word.RefIndex(key)) else { return none }
    hay := cells.AsciiBytes(word.RefIndex(receiver)) else { return none }
    if hay.Len() > int(0x7FFF_FFFF) { return none }
    last := hay.Len() - needle.Len()
    if last < 0 { return some(word.BoxInt32(-1)) }
    p := int(word.UnboxInt32(pos))
    top := if p < 0 { 0 } else if p > last { last } else { p }
    if needle.Len() == 0 { return some(word.BoxInt32(Trunc[i32](top))) }
    var end := top + 1
    for end > 0 {
        at := simd.LastIndexByte(hay[..end], needle[0]) else { break }
        if needle.Len() == 1 || simd.Equal(hay[at..at + needle.Len()], needle) {
            return some(word.BoxInt32(Trunc[i32](at)))
        }
        end = at
    }
    return some(word.BoxInt32(-1))
}

// ECMA-262 22.1.3.11 String.prototype.lastIndexOf (sec-string.prototype.lastindexof)
/// String.prototype.lastIndexOf as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoLastIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1-3. S and searchStr.
    if fast := AsciiLastIndexOf(&*env, fp) { return fast }
    return Search(env, fp, LastIndexOfSteps)
}

/// lastIndexOf's steps 4 to 10 over rooted S and searchStr.
LastIndexOfSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 4. Let numPos be ? ToNumber(position). 5. If numPos is NaN, let pos be +inf; else ToIntegerOrInfinity(numPos).
    num_pos := runtime.ToNumber(env, runtime.Arg(&*env, r.fp, 1))
    if word.IsSentinel(num_pos) {
        return num_pos
    }
    len := Units(&*env, r.S(&*env.vs))
    d := value.NumberValue(num_pos)
    pos := if d != d { Cast[f64](len) } else { math.IntegerOrInfinity(d) }
    // 6-8. Let start be the result of clamping pos between 0 and len.
    start := Clamp(pos, len)
    // 9. Let result be StringLastIndexOf(S, searchStr, start). 10. If result is not-found, return -1.
    at := LastIndexOf(env, r, start) else {
        return word.BoxInt32(-1)
    }
    return value.FromNumber(Cast[f64](at))
}

// ECMA-262 6.1.4.2 StringLastIndexOf (sec-stringlastindexof)
/// StringLastIndexOf(S, searchValue, fromIndex) over rooted S and searchValue `r`: the greatest unit index at or before
/// `from` where searchValue occurs in S, or none. Reverse byte search sees the rightmost candidate first
/// and only converts the winning offset back to UTF-16.
LastIndexOf(env: mut runtime.Env, r: &Rooted, from: u64): ?u64 {
    // 1. Let len be the length of string. 2. Let searchLen be the length of searchValue.
    ts := TextsOf(env, r) else {
        return none
    }
    hs := ts.hs
    nd := ts.nd
    // 3. Assert: fromIndex + searchLen <= len (the caller's clamp may pass it; no match starts past len - searchLen).
    if nd.units > hs.units {
        return none
    }
    last := hs.units - nd.units
    top := if from < last { from } else { last }
    // 4. For each integer i such that 0 <= i <= fromIndex, in descending order: a. Let candidate be the substring of
    // string from i to i + searchLen. b. If candidate is searchValue, return i.
    if nd.units == 0 {
        return some(top)
    }
    if !nd.clean {
        return SimdLastIndexOf16(env, &hs, &nd, top)
    }
    cl := env.s.Cells()
    hay := cl.SpanBytes(hs.span) else {
        return none
    }
    needle := cl.SpanBytes(nd.span) else {
        return none
    }
    if needle.Len() == 0 || needle.Len() > hay.Len() {
        return none
    }
    var end := hay.Len() - needle.Len() + 1
    if top < last {
        boundary := LocateUnit(&hs, hay, top)
        // LocateUnit advances to the next sequence for a low surrogate. That
        // next sequence lies above the bound and must be excluded.
        bound := if boundary.skipped == 0 { boundary.byte + 1 } else { boundary.byte }
        if bound < end {
            end = bound
        }
    }
    for end > 0 {
        at := simd.LastIndexByte(hay[0..end], needle[0]) else {
            break
        }
        if needle.Len() == 1 || simd.Equal(hay[at..at + needle.Len()], needle) {
            return some(if hs.ascii { Cast[u64](at) } else { Cast[u64](simd.Utf16LenBytes(hay[0..at])) })
        }
        end = at
    }
    // 5. Return not-found.
    return none
}
