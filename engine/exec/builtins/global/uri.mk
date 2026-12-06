// Why: Implement the ECMAScript global URI encoding and decoding functions (`decodeURI`, `decodeURIComponent`, `encodeURI`, `encodeURIComponent`).
// What: `Encode`, `Decode`, `DecodeUriNative`, `DecodeUriComponentNative`, `EncodeUriNative`, and `EncodeUriComponentNative`.
// How: Operates directly on WTF-8 bytes (UTF-8 for scalar values, rejecting lone surrogates and invalid `%XX` sequences with `URIError`), using a 64-byte stack fast path in `Decode` and `object.StrBuilder` for general results.

import builtins.errors
import builtins.object
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

/// The characters of uriUnescaped other than the letters and digits (19.2.6.2: uriMark).
const UriMark: str = "-_.!~*'()"

/// uriReserved (19.2.6.2) and "#": the characters encodeURI leaves and decodeURI keeps escaped.
const UriReservedHash: str = ";/?:@&=+$,#"

const HexDigits: str = "0123456789ABCDEF"

/// True when ASCII byte `c` is one of `set`'s.
InSet(c: u8, set: str): bool {
    for b in set.AsBytes() {
        if b == c {
            return true
        }
    }
    return false
}

/// True when ASCII byte `c` is in uriUnescaped, or also in uriReserved and "#" when `reserved` (encodeURI's
/// extraUnescaped).
Unescaped(c: u8, reserved: bool): bool {
    if (c >= 0x61 && c <= 0x7A) || (c >= 0x41 && c <= 0x5A) || (c >= 0x30 && c <= 0x39) {
        return true
    }
    return InSet(c, UriMark) || (reserved && InSet(c, UriReservedHash))
}

/// The length of the WTF-8 sequence led by byte `b`.
SeqLen(b: u8): int {
    return if b < 0x80 { 1 } else if b < 0xE0 { 2 } else if b < 0xF0 { 3 } else { 4 }
}

// ECMA-262 19.2.6.5 Encode (sec-encode)
/// The escaped form of String `s` (`reserved`: encodeURI), or a sentinel: a URIError for a lone surrogate.
export Encode(env: mut runtime.Env, s: word.Value, reserved: bool): word.Value {
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return runtime.InternalIn(env)
    }
    r_s := object.ValueRoot.Push(env.root_scope, word.EncodeStringUnchecked(flat))
    defer r_s.Pop()
    // 1. Let len be the length of string. 2. Let R be the empty String. 3. Let alwaysUnescaped be the
    // string-concatenation of the ASCII word characters and "-.!~*'()". 4. Let unescapedSet be alwaysUnescaped and
    // extraUnescaped. 5. Let k be 0.
    var out := object.StrBuilder.New(env.root_scope)
    defer out.Close()
    var k := 0
    // 6. Repeat, while k < len,
    for {
        cl := env.s.Cells()
        s_w := r_s.Load()
        span := cl.SpanOf(word.RefIndex(s_w)) else {
            return runtime.InternalIn(env)
        }
        b := cl.SpanBytes(span) else {
            return runtime.InternalIn(env)
        }
        if k >= b.Len() {
            break
        }
        c := b[k]
        // a. Let C be the code unit at index k within string. b. If unescapedSet contains C: i. Set k to k + 1.
        // ii. Set R to the string-concatenation of R and C.
        if c < 0x80 && Unescaped(c, reserved) {
            if !out.PushByte(env, c) {
                return word.Exc
            }
            k += 1
        } else {
            // c. Else: i. Let cp be CodePointAt(string, k). ii. If cp.[[IsUnpairedSurrogate]] is true, throw a URIError.
            n := SeqLen(c)
            if c == 0xED && k + 1 < b.Len() && b[k + 1] >= 0xA0 {
                return errors.ThrowNative(env, realm.IntrinsicId.UriErrorProto, "URI malformed")
            }
            // iii. Set k to k + cp.[[CodeUnitCount]]. iv. Let Octets be the List of octets resulting by applying the
            // UTF-8 transformation to cp.[[CodePoint]] (its WTF-8 bytes). v. For each element octet of Octets: 1. Let hex
            // be the String representation of octet, formatted as an uppercase hexadecimal number. 2. Set R to the
            // string-concatenation of R, "%", and StringPad(hex, 2, "0", start).
            var esc: [12]u8 = [0; 12]
            for j in 0..n {
                o := if k + j < b.Len() { b[k + j] } else { 0 }
                esc[3 * j] = 0x25
                esc[3 * j + 1] = HexDigits.AsBytes()[Cast[int](o >> 4)]
                esc[3 * j + 2] = HexDigits.AsBytes()[Cast[int](o & 0xF)]
            }
            if !out.Push(env, esc[0..3 * n]) {
                return word.Exc
            }
            k += n
        }
    }
    // 7. Return R.
    return out.Finish(env)
}

/// The value of hex digit `c`, or -1.
HexValue(c: u8): int {
    if c >= 0x30 && c <= 0x39 {
        return Cast[int](c - 0x30)
    }
    if c >= 0x41 && c <= 0x46 {
        return Cast[int](c - 0x41) + 10
    }
    if c >= 0x61 && c <= 0x66 {
        return Cast[int](c - 0x61) + 10
    }
    return -1
}

/// The octet `%XY` at `b[k]` encodes, or -1 when `b[k..k + 3]` is not one (19.2.6.6 steps 4.b.ii to 4.b.iv).
OctetAt(b: []u8, k: int): int {
    if k + 2 >= b.Len() || b[k] != 0x25 {
        return -1
    }
    hi := HexValue(b[k + 1])
    lo := HexValue(b[k + 2])
    if hi < 0 || lo < 0 {
        return -1
    }
    return hi * 16 + lo
}

/// True when `o` (2 to 4 octets) is one UTF-8 sequence of a scalar value: no overlong form, no surrogate, nothing
/// above U+10FFFF (19.2.6.6 step 4.c.vii's "valid UTF-8 encoding of a Unicode code point").
ValidUtf8(o: []u8): bool {
    return string.Valid(o) && SeqLen(o[0]) == o.Len() && !(o[0] == 0xED && o[1] >= 0xA0)
}

// Fast path of ECMA-262 19.2.6.6 Decode over a flat string of at most 64 WTF-8 bytes: decodes into a stack
// buffer in a single pass and allocates once (`NewFlat`), never exceeding `b.Len() <= 64` bytes.
DecodeShort(env: mut runtime.Env, b: []u8, reserved: bool): word.Value {
    var buf: [64]u8 = [0; 64]
    var n_out := 0
    var k := 0
    for k < b.Len() {
        if b[k] != 0x25 {
            n := SeqLen(b[k])
            end := if k + n > b.Len() { b.Len() } else { k + n }
            for j in k..end {
                buf[n_out] = b[j]
                n_out += 1
            }
            k = end
        } else {
            first := OctetAt(b, k)
            if first < 0 {
                return Malformed(env)
            }
            lead := Trunc[u8](first)
            if lead < 0x80 {
                if reserved && InSet(lead, UriReservedHash) {
                    buf[n_out] = b[k]
                    buf[n_out + 1] = b[k + 1]
                    buf[n_out + 2] = b[k + 2]
                    n_out += 3
                } else {
                    buf[n_out] = lead
                    n_out += 1
                }
                k += 3
            } else {
                n := if lead >= 0xC0 && lead < 0xF8 { SeqLen(lead) } else { 0 }
                if n == 0 {
                    return Malformed(env)
                }
                var octets: [4]u8 = [lead, 0, 0, 0]
                for j in 1..n {
                    o := OctetAt(b, k + 3 * j)
                    if o < 0 || (o & 0xC0) != 0x80 {
                        return Malformed(env)
                    }
                    octets[j] = Trunc[u8](o)
                }
                if !ValidUtf8(octets[0..n]) {
                    return Malformed(env)
                }
                for j in 0..n {
                    buf[n_out] = octets[j]
                    n_out += 1
                }
                k += 3 * n
            }
        }
    }
    idx := env.s.NewFlat(buf[0..n_out]) else err {
        return match err {
            OutOfMemory { runtime.Fault(env, OutOfMemory) }
            _ { runtime.InternalIn(env) }
        }
    }
    return word.EncodeStringUnchecked(idx)
}

// ECMA-262 19.2.6.6 Decode (sec-decode)
/// The unescaped form of String `s` (`reserved`: decodeURI, which keeps uriReserved and "#" escaped), or a sentinel:
/// a URIError for a malformed escape.
export Decode(env: mut runtime.Env, s: word.Value, reserved: bool): word.Value {
    var short_buf: [64]u8 = [0; 64]
    var short_len := -1
    if true {
        cl0 := env.s.Cells()
        if span0 := cl0.SpanOf(word.RefIndex(s)) {
            if b0 := cl0.SpanBytes(span0) {
                if b0.Len() <= 64 {
                    (mut short_buf[0..b0.Len()]).CopyFrom(b0)
                    short_len = b0.Len()
                }
            }
        }
    }
    if short_len >= 0 {
        return DecodeShort(env, short_buf[0..short_len], reserved)
    }
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return runtime.InternalIn(env)
    }
    r_s := object.ValueRoot.Push(env.root_scope, word.EncodeStringUnchecked(flat))
    defer r_s.Pop()
    // 1. Let len be the length of string. 2. Let R be the empty String. 3. Let k be 0.
    var out := object.StrBuilder.New(env.root_scope)
    defer out.Close()
    var k := 0
    // 4. Repeat, while k < len,
    for {
        cl := env.s.Cells()
        s_w := r_s.Load()
        span := cl.SpanOf(word.RefIndex(s_w)) else {
            return runtime.InternalIn(env)
        }
        b := cl.SpanBytes(span) else {
            return runtime.InternalIn(env)
        }
        if k >= b.Len() {
            break
        }
        // a. Let C be the code unit at index k within string. b. Let S be C. c. If C is "%", then
        if b[k] != 0x25 {
            // Not an escape: the character's whole WTF-8 sequence, a lone surrogate included.
            n := SeqLen(b[k])
            end := if k + n > b.Len() { b.Len() } else { k + n }
            var seq: [4]u8 = [0; 4]
            for j in k..end {
                seq[j - k] = b[j]
            }
            if !out.Push(env, seq[0..end - k]) {
                return word.Exc
            }
            k = end
        } else {
            // i. If k + 3 > len, throw a URIError. ii-iv. Let escape be the substring from k to k + 3, B its octet.
            first := OctetAt(b, k)
            if first < 0 {
                return Malformed(env)
            }
            // v. Set k to k + 2. vi. Let n be the number of leading 1 bits in B.
            lead := Trunc[u8](first)
            if lead < 0x80 {
                // vii. If n = 0: 1. Let asciiChar be the code unit whose numeric value is B. 2. If preserveEscapeSet
                // contains asciiChar, set S to escape; otherwise set S to asciiChar.
                esc := [b[k], b[k + 1], b[k + 2]]
                ok := if reserved && InSet(lead, UriReservedHash) { out.Push(env, esc[..]) } else { out.PushByte(env, lead) }
                if !ok {
                    return word.Exc
                }
                k += 3
            } else {
                // viii. Else: 1. If n = 1 or n > 4, throw a URIError. 2. Let Octets be « B ». 3. Let j be 1.
                // 4. Repeat, while j < n: the next n - 1 escapes, each a continuation octet, else a URIError.
                n := if lead >= 0xC0 && lead < 0xF8 { SeqLen(lead) } else { 0 }
                if n == 0 {
                    return Malformed(env)
                }
                var octets: [4]u8 = [lead, 0, 0, 0]
                for j in 1..n {
                    o := OctetAt(b, k + 3 * j)
                    if o < 0 || (o & 0xC0) != 0x80 {
                        return Malformed(env)
                    }
                    octets[j] = Trunc[u8](o)
                }
                // 5. If Octets does not contain a valid UTF-8 encoding of a Unicode code point, throw a URIError.
                // 6. Let V be the code point. 7. Set S to UTF16EncodeCodePoint(V): its UTF-8 octets, which are its WTF-8.
                if !ValidUtf8(octets[0..n]) {
                    return Malformed(env)
                }
                if !out.Push(env, octets[0..n]) {
                    return word.Exc
                }
                k += 3 * n
            }
        }
    }
    // 5. Return R.
    return out.Finish(env)
}

/// Throws the URIError of a malformed escape.
Malformed(env: mut runtime.Env): word.Value {
    return errors.ThrowNative(env, realm.IntrinsicId.UriErrorProto, "URI malformed")
}

/// ToString of argument 0 of the frame at `fp`, then `f` over it (the URI functions' step 1).
WithUriString(env: mut runtime.Env, fp: u64, reserved: bool, decode: bool): word.Value {
    // 1. Let uriString be ? ToString(uri) (or encodedURIString, uriComponentString, encodedURIComponentString).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    // 2-3. Let the set be uriReserved and "#" for the URI forms, empty for the component forms; return ? Encode or
    // ? Decode.
    return if decode { Decode(env, s, reserved) } else { Encode(env, s, reserved) }
}

// ECMA-262 19.2.6.1 decodeURI (sec-decodeuri-encodeduri)
/// The native of decodeURI.
export DecodeUriNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithUriString(env, fp, true, true)
}

// ECMA-262 19.2.6.2 decodeURIComponent (sec-decodeuricomponent-encodeduricomponent)
/// The native of decodeURIComponent.
export DecodeUriComponentNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithUriString(env, fp, false, true)
}

// ECMA-262 19.2.6.3 encodeURI (sec-encodeuri-uri)
/// The native of encodeURI.
export EncodeUriNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithUriString(env, fp, true, false)
}

// ECMA-262 19.2.6.4 encodeURIComponent (sec-encodeuricomponent-uricomponent)
/// The native of encodeURIComponent.
export EncodeUriComponentNative(env: mut runtime.Env, fp: u64): word.Value {
    return WithUriString(env, fp, false, false)
}
