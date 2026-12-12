// Why: String.prototype case mapping, trimming, normalization, and locale comparison transform or compare canonical WTF-8 strings.
//
// What: StringProtoToLowerCase, StringProtoToUpperCase, StringProtoToLocaleLowerCase, StringProtoToLocaleUpperCase, StringProtoTrim, StringProtoTrimEnd, StringProtoTrimStart, StringProtoNormalize, and StringProtoLocaleCompare.
//
// How: Fast-paths ASCII case mapping through a stack window into Builder, returns the input unchanged when equal, and uses a scratch sub-arena for Unicode mapping and normalization.

import oct_base.unicode
import oct_heap.word
import oct_object.string
import runtime
import text = std.text
import wtf8 = std.text.wtf8

/// True when rooted S is all ASCII: by the flag, or by a scan of its bytes (a slice of a non-ASCII parent keeps no
/// flag). False when the heap cannot flatten it.
AsciiOnly(env: mut runtime.Env, r: &Rooted): bool {
    if IsAscii(&*env, r.S(&*env.vs)) {
        return true
    }
    if !Flatten(env, r.S(&*env.vs)) {
        return false
    }
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return false
    }
    b := env.s.Cells().SpanBytes(span) else {
        return false
    }
    for c in b {
        if c >= 0x80 {
            return false
        }
    }
    return true
}

/// The ASCII case map of rooted all-ASCII S: `upper` maps a-z to A-Z, else A-Z to a-z. S itself when no byte
/// changes; else the bytes are mapped through a stack window into a Builder.
AsciiCase(env: mut runtime.Env, r: &Rooted, upper: bool): word.Value {
    lo: u8 = if upper { 0x61 } else { 0x41 }
    if !Flatten(env, r.S(&*env.vs)) {
        return runtime.InternalIn(env)
    }
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    first := FirstInRange(&*env, span, lo) else {
        return r.S(&*env.vs)
    }
    var b := NewBuilder(r.fp)
    defer b.ReleaseTemps(env)
    done := AsciiMapInto(env, r, mut b, first, lo)
    return b.End(env, done)
}

/// Writes rooted S's case-mapped bytes to `b`: its bytes before window-aligned offset `first` as a slice, then each
/// window mapped (lo..lo + 25 flipped). True, or a sentinel.
AsciiMapInto(env: mut runtime.Env, r: &Rooted, b: mut Builder, first: u64, lo: u8): word.Value {
    var off := first - first % Cast[u64](WindowBytes)
    if off > 0 {
        p := b.PushSlice(env, r, RootS, 0, off)
        if word.IsSentinel(p) {
            return p
        }
    }
    var win: [WindowBytes]u8 = [0; WindowBytes]
    for {
        // S's span again after each push: a flush may have moved it.
        span := SpanNow(&*env, r.S(&*env.vs)) else {
            return runtime.InternalIn(env)
        }
        if off >= span.len {
            return word.True
        }
        left := span.len - off
        n := if left < Cast[u64](WindowBytes) { Cast[int](left) } else { WindowBytes }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off + off, mut win[0..n])
        for i in 0..n {
            c := win[i]
            if c >= lo && c <= lo + 25 {
                win[i] = c ^ 0x20
            }
        }
        p := b.Push(env, win[0..n])
        if word.IsSentinel(p) {
            return p
        }
        off += Cast[u64](n)
    }
}

/// The offset of the first byte of `span` in [lo, lo + 25] (a letter the map changes), or none.
FirstInRange(env: &runtime.Env, span: string.Span, lo: u8): ?u64 {
    b := env.s.Cells().SpanBytes(span) else {
        return none
    }
    for i in 0..b.Len() {
        if b[i] >= lo && b[i] <= lo + 25 {
            return some(Cast[u64](i))
        }
    }
    return none
}

/// The steps of toLowerCase and toUpperCase (and their locale forms without tailoring) after S.
CaseMap(env: mut runtime.Env, r: &Rooted, upper: bool): word.Value {
    // 3. Let sText be StringToCodePoints(S). 4. Let lowerText be toLowercase(sText) (toUppercase), the full mappings
    // of the Unicode Default Case Conversion algorithm. 5. Let L be CodePointsToString(lowerText). 6. Return L.
    if AsciiOnly(env, r) {
        return AsciiCase(env, r, upper)
    }
    return FullCase(env, r, upper)
}

/// CaseMap lower, over rooted S.
LowerSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    return CaseMap(env, r, false)
}

/// CaseMap upper, over rooted S.
UpperSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    return CaseMap(env, r, true)
}

/// The full case mapping of rooted S (Unicode Default Case Conversion, special casing included), in a scratch
/// arena: the mapped WTF-8 bytes, then a new String of them. Lone surrogates map to themselves.
FullCase(env: mut runtime.Env, r: &Rooted, upper: bool): word.Value {
    // Use a fresh sub-arena per call instead of mark/release on the agent's scratch arena.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    if !Flatten(env, r.S(&*env.vs)) {
        return runtime.InternalIn(env)
    }
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    // The bytes are read in place and mapped into the scratch arena; NewString is the first allocation after.
    b := env.s.Cells().SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    if upper {
        up := unicode.ToUpperWtf8Bytes(&sc, b, "") else {
            return runtime.InternalIn(env)
        }
        return NewString(env, up)
    }
    low := unicode.ToLowerWtf8Bytes(&sc, b, "") else {
        return runtime.InternalIn(env)
    }
    return NewString(env, low)
}

// ECMA-262 22.1.3.28 String.prototype.toLowerCase (sec-string.prototype.tolowercase)
/// String.prototype.toLowerCase as a native function: CaseMap's steps.
export StringProtoToLowerCase(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, LowerSteps)
}

// ECMA-262 22.1.3.30 String.prototype.toUpperCase (sec-string.prototype.touppercase)
/// String.prototype.toUpperCase as a native function: CaseMap's steps, upper.
export StringProtoToUpperCase(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, UpperSteps)
}

// ECMA-262 22.1.3.26 String.prototype.toLocaleLowerCase (sec-string.prototype.tolocalelowercase)
/// String.prototype.toLocaleLowerCase as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
// OCT: without Intl tailoring, use the locale-insensitive Unicode case mapping.
export StringProtoToLocaleLowerCase(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, LowerSteps)
}

// ECMA-262 22.1.3.27 String.prototype.toLocaleUpperCase (sec-string.prototype.tolocaleuppercase)
/// String.prototype.toLocaleUpperCase as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
// OCT: without Intl tailoring, use the locale-insensitive Unicode case mapping.
export StringProtoToLocaleUpperCase(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, UpperSteps)
}

/// Where trimming removes: the start, the end, or both.
enum Where {
    Start
    End
    Both
}

// ECMA-262 22.1.3.32.1 TrimString (sec-trimstring)
// Steps 3 to 6 over rooted S (steps 1 and 2 are StrMethod's: ? RequireObjectCoercible(string), ? ToString(str)).
TrimString(env: mut runtime.Env, r: &Rooted, where: Where): word.Value {
    if !Flatten(env, r.S(&*env.vs)) {
        return runtime.InternalIn(env)
    }
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    b := env.s.Cells().SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // 3-5. Remove the leading and/or trailing white space (WhiteSpace and LineTerminator): every such code point is
    // one unit, so the counts are unit offsets.
    var lead: u64 = 0
    var at := 0
    if where != Where.End {
        for at < b.Len() {
            n := SpaceAt(b, at)
            if n == 0 {
                break
            }
            at += n
            lead += 1
        }
    }
    var trail: u64 = 0
    var end := b.Len()
    if where != Where.Start {
        for end > at {
            n := SpaceBefore(b, end)
            if n == 0 {
                break
            }
            end -= n
            trail += 1
        }
    }
    // 6. Return T: S itself when nothing was trimmed, else its substring.
    s := r.S(&*env.vs)
    if lead == 0 && trail == 0 {
        return s
    }
    return Sub(env, s, lead, Units(&*env, s) - trail)
}

/// TrimString(S, start+end).
TrimBoth(env: mut runtime.Env, r: &Rooted): word.Value {
    return TrimString(env, r, Where.Both)
}

/// TrimString(S, end).
TrimEnd(env: mut runtime.Env, r: &Rooted): word.Value {
    return TrimString(env, r, Where.End)
}

/// TrimString(S, start).
TrimStart(env: mut runtime.Env, r: &Rooted): word.Value {
    return TrimString(env, r, Where.Start)
}

/// The byte length of the white space or line terminator starting at b[at], or 0 (ECMA-262 12.2, 12.3: TAB, VT, FF,
/// SP, LF, CR, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, U+FEFF).
SpaceAt(b: []u8, at: int): int {
    c := b[at]
    if c == 0x20 || (c >= 0x09 && c <= 0x0D) {
        return 1
    }
    if c == 0xC2 && at + 1 < b.Len() && b[at + 1] == 0xA0 {
        return 2
    }
    if c >= 0xE1 && c <= 0xEF && at + 2 < b.Len() && IsSpace3(c, b[at + 1], b[at + 2]) {
        return 3
    }
    return 0
}

/// The byte length of the white space or line terminator ending just before b[end], or 0.
SpaceBefore(b: []u8, end: int): int {
    c := b[end - 1]
    if c == 0x20 || (c >= 0x09 && c <= 0x0D) {
        return 1
    }
    if end >= 2 && b[end - 2] == 0xC2 && c == 0xA0 {
        return 2
    }
    if end >= 3 && IsSpace3(b[end - 3], b[end - 2], c) {
        return 3
    }
    return 0
}

/// True when the three bytes encode one of the three-byte white space or line terminator code points.
IsSpace3(a: u8, b: u8, c: u8): bool {
    if a == 0xE2 && b == 0x80 {
        // U+2000 to U+200A, U+2028, U+2029, U+202F.
        return (c >= 0x80 && c <= 0x8A) || c == 0xA8 || c == 0xA9 || c == 0xAF
    }
    return (a == 0xE1 && b == 0x9A && c == 0x80) || (a == 0xE2 && b == 0x81 && c == 0x9F) || (a == 0xE3 && b == 0x80 && c == 0x80) || (a == 0xEF && b == 0xBB && c == 0xBF)
}

// ECMA-262 22.1.3.32 String.prototype.trim (sec-string.prototype.trim)
/// String.prototype.trim as a native function: 1. Let S be the this value. 2. Return ? TrimString(S, start+end).
export StringProtoTrim(env: mut runtime.Env, fp: u64): word.Value {
    return StrMethod(env, fp, 0, false, 0, TrimBoth)
}

// ECMA-262 22.1.3.33 String.prototype.trimEnd (sec-string.prototype.trimend)
/// String.prototype.trimEnd as a native function: 2. Return ? TrimString(S, end).
export StringProtoTrimEnd(env: mut runtime.Env, fp: u64): word.Value {
    return StrMethod(env, fp, 0, false, 0, TrimEnd)
}

// ECMA-262 22.1.3.34 String.prototype.trimStart (sec-string.prototype.trimstart)
/// String.prototype.trimStart as a native function: 2. Return ? TrimString(S, start).
export StringProtoTrimStart(env: mut runtime.Env, fp: u64): word.Value {
    return StrMethod(env, fp, 0, false, 0, TrimStart)
}

// ECMA-262 22.1.3.15 String.prototype.normalize (sec-string.prototype.normalize)
/// String.prototype.normalize as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoNormalize(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, 0, NormalizeSteps)
}

/// normalize's steps 3 to 7 over rooted S.
NormalizeSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. If form is undefined, let f be "NFC". 4. Else, let f be ? ToString(form).
    var nf := text.Form.Nfc
    if !word.IsUndefined(runtime.Arg(&*env, r.fp, 0)) {
        f := runtime.ToString(env, runtime.Arg(&*env, r.fp, 0))
        if word.IsSentinel(f) {
            return f
        }
        // 5. If f is not one of "NFC", "NFD", "NFKC", or "NFKD", throw a RangeError exception.
        nf = FormOf(env, f) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "The normalization form should be one of NFC, NFD, NFKC, NFKD.")
        }
    }
    // 6. Let ns be the String value that is the result of normalizing S into the normalization form named by f.
    // 7. Return ns. An ASCII String is in every form.
    if AsciiOnly(env, r) {
        return r.S(&*env.vs)
    }
    return Normalized(env, r, nf)
}

/// Rooted S normalized into form `nf` via Mk's WTF-8 normalizer (`std.text.wtf8.NormalizeWtf8`),
/// preserving unpaired UTF-16 surrogates verbatim as isolated barriers per ECMA-262 22.1.3.15.
Normalized(env: mut runtime.Env, r: &Rooted, nf: text.Form): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    // AsciiOnly flattened S; its WTF-8 bytes are read in place and normalized into the scratch arena.
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    b := env.s.Cells().SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    w := wtf8.Wtf8.From(b) else {
        return runtime.InternalIn(env)
    }
    ns := wtf8.NormalizeWtf8(&sc, w, nf) else {
        return runtime.InternalIn(env)
    }
    return NewString(env, ns.AsBytes())
}

/// The normalization form String `f` names: "NFC", "NFD", "NFKC" or "NFKD"; none for any other.
FormOf(env: mut runtime.Env, f: word.Value): ?text.Form {
    span := SpanOf(env, f) else {
        return none
    }
    b := env.s.Cells().SpanBytes(span) else {
        return none
    }
    t := str.From(b) else {
        return none
    }
    return if t == "NFC" { some(text.Form.Nfc) } else if t == "NFD" { some(text.Form.Nfd) } else if t == "NFKC" { some(text.Form.Nfkc) } else if t == "NFKD" { some(text.Form.Nfkd) } else { none }
}

// ECMA-262 22.1.3.12 String.prototype.localeCompare (sec-string.prototype.localecompare)
/// String.prototype.localeCompare as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoLocaleCompare(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O). 3. Let thatValue be ?
    // ToString(that).
    return StrMethod(env, fp, 1, true, 0, LocaleCompareSteps)
}

/// localeCompare's steps 4 and 5 over rooted S and thatValue.
LocaleCompareSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 4-5. An implementation-defined comparison, negative, zero or positive.
    // Canonical equivalents must compare equal. Without Intl.Collator,
    // use code point order over NFC, preserving lone surrogates.
    if r.S(&*env.vs) == r.Second(&*env.vs) {
        return word.BoxInt32(0)
    }
    // Both are flattened (may collect) before either span is taken.
    if !Flatten(env, r.S(&*env.vs)) || !Flatten(env, r.Second(&*env.vs)) {
        return runtime.InternalIn(env)
    }
    sa := SpanNow(&*env, r.S(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    sb := SpanNow(&*env, r.Second(&*env.vs)) else {
        return runtime.InternalIn(env)
    }
    cl := env.s.Cells()
    a := cl.SpanBytes(sa) else {
        return runtime.InternalIn(env)
    }
    b := cl.SpanBytes(sb) else {
        return runtime.InternalIn(env)
    }
    if IsAscii(&*env, r.S(&*env.vs)) && IsAscii(&*env, r.Second(&*env.vs)) {
        return CompareCanonical(a, b)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    wa := wtf8.Wtf8.From(a) else {
        return runtime.InternalIn(env)
    }
    wb := wtf8.Wtf8.From(b) else {
        return runtime.InternalIn(env)
    }
    left := wtf8.NormalizeWtf8(&sc, wa, text.Form.Nfc) else {
        return runtime.InternalIn(env)
    }
    right := wtf8.NormalizeWtf8(&sc, wb, text.Form.Nfc) else {
        return runtime.InternalIn(env)
    }
    return CompareCanonical(left.AsBytes(), right.AsBytes())
}

// Lexicographic WTF-8 order is code point order.
CompareCanonical(a: []u8, b: []u8): word.Value {
    n := if a.Len() < b.Len() { a.Len() } else { b.Len() }
    for i in 0..n {
        if a[i] != b[i] {
            return word.BoxInt32(if a[i] < b[i] { -1 } else { 1 })
        }
    }
    return word.BoxInt32(if a.Len() < b.Len() { -1 } else if a.Len() > b.Len() { 1 } else { 0 })
}
