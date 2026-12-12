// Why: Percent decoding must reject malformed UTF-8 while preserving literal WTF-8.
// What: The four global URI functions and the Encode and Decode operations.
// How: Read a flat span without collecting. Write short products to the stack,
// size larger encodings before reserving scratch and allocate at most one result.

import builtins.errors
import oct_heap.word
import oct_object.realm
import oct_object.string
import oct_object.tuning
import runtime
import std.simd

const ShortUriBytes: int = 64
const ShortProduct: int = ShortUriBytes * EscapeBytes
const FirstNonAscii: u8 = 0x80
const FirstUtf8Lead: u8 = 0xc2
const LastUtf8Lead: u8 = 0xf4
const SurrogateLead: u8 = 0xed
const SurrogateSecond: u8 = 0xa0

// ECMA-262 19.2.6.5 Encode (sec-encode)
/// Escape a String as a URI or component. A lone surrogate raises URIError.
export Encode(env: mut runtime.Env, s: word.Value, reserved: bool): word.Value {
    // 1-5. Choose the unescaped set. 6-7. Emit each scalar and return the result.
    return Transform(env, s, reserved, false)
}

// ECMA-262 19.2.6.6 Decode (sec-decode)
/// Decode a String as a URI or component. Malformed escapes raise URIError.
export Decode(env: mut runtime.Env, s: word.Value, reserved: bool): word.Value {
    // 1-3. Start at the first byte. 4-5. Decode escapes and return the result.
    return Transform(env, s, reserved, true)
}

/// No borrowed heap slice crosses a heap allocation. Scratch is a separate
/// arena and neither loop enters the VM. Unchanged inputs can be returned as is.
Transform(env: mut runtime.Env, s: word.Value, reserved: bool, decode: bool): word.Value {
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return runtime.Fault(env, OutOfMemory)
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return runtime.InternalIn(env)
    }
    b := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    mask := if reserved { UriMask } else { ComponentMask }
    if b.Len() <= ShortUriBytes {
        var buf: [ShortProduct]u8 = [0; ShortProduct]
        n := if decode { DecodeSpan(b, mut buf, reserved) } else { EncodeSpan(b, mut buf, mask) }
        if n < 0 {
            return Malformed(env)
        }
        if n == b.Len() {
            return word.EncodeStringUnchecked(flat)
        }
        return Product(env, buf[0..n], decode)
    }
    var capacity := b.Len()
    if decode {
        if simd.IndexByte(b, Percent).IsNone() {
            return word.EncodeStringUnchecked(flat)
        }
    } else {
        // Each escaped octet expands to three ASCII bytes.
        for k in 0..b.Len() {
            c := b[k]
            if (Alphabet[Cast[int](c)] & mask) == 0 {
                if c == SurrogateLead && b[k + 1] >= SurrogateSecond {
                    return Malformed(env)
                }
                capacity += EscapeBytes - 1
            }
        }
        if capacity == b.Len() {
            return word.EncodeStringUnchecked(flat)
        }
        if Cast[u64](capacity) > tuning.StringMaxUnits {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length")
        }
    }
    var sc := env.scratch.Sub() else {
        return runtime.Fault(env, OutOfMemory)
    }
    defer sc.Free()
    var out := sc.Slice[u8](capacity) else {
        return runtime.Fault(env, OutOfMemory)
    }
    n := if decode { DecodeSpan(b, out, reserved) } else { EncodeSpan(b, out, mask) }
    if n < 0 {
        return Malformed(env)
    }
    if n == b.Len() {
        return word.EncodeStringUnchecked(flat)
    }
    return Product(env, out[0..n], decode)
}

Product(env: mut runtime.Env, bytes: []u8, decode: bool): word.Value {
    if decode {
        // Literal subsequences are canonical. Each escape emits a complete
        // scalar, so it cannot create a new surrogate pair at either seam.
        idx := env.s.NewFlatTrustedWtf8(bytes) else {
            return runtime.Fault(env, OutOfMemory)
        }
        return word.EncodeStringUnchecked(idx)
    }
    idx := env.s.NewFlatTrustedAscii(bytes) else {
        return runtime.Fault(env, OutOfMemory)
    }
    return word.EncodeStringUnchecked(idx)
}

/// ECMA-262 Encode step 6. Canonical WTF-8 already holds the UTF-8 octets
/// for every scalar. ED A0..BF is the only form we must reject.
EncodeSpan(b: []u8, out: mut []u8, mask: u8): int {
    var p := 0
    for k in 0..b.Len() {
        c := b[k]
        if (Alphabet[Cast[int](c)] & mask) != 0 {
            out[p] = c
            p += 1
        } else {
            if c == SurrogateLead && b[k + 1] >= SurrogateSecond {
                return -1
            }
            out[p] = Percent
            WriteHex(out, p + 1, c)
            p += EscapeBytes
        }
    }
    return p
}

/// ECMA-262 Decode step 4. Read strictly contiguous %XX triplets. Validate
/// each multibyte sequence independently so literal bytes cannot complete it.
DecodeSpan(b: []u8, out: mut []u8, reserved: bool): int {
    var k := 0
    var p := 0
    for k < b.Len() {
        if b[k] != Percent {
            out[p] = b[k]
            p += 1
            k += 1
            continue
        }
        if k + EscapeBytes > b.Len() {
            return -1
        }
        first := ReadHex(b, k + 1)
        if first < 0 {
            return -1
        }
        lead := Trunc[u8](first)
        if lead < FirstNonAscii {
            if reserved && (Alphabet[first] & ReservedMask) != 0 {
                // Preserve original case, including mixed-case hex digits.
                (mut out[p..p + EscapeBytes]).CopyFrom(b[k..k + EscapeBytes])
                p += EscapeBytes
            } else {
                out[p] = lead
                p += 1
            }
            k += EscapeBytes
            continue
        }
        if lead < FirstUtf8Lead || lead > LastUtf8Lead {
            return -1
        }
        n := Cast[int](string.SeqLen(lead))
        if k + n * EscapeBytes > b.Len() {
            return -1
        }
        out[p] = lead
        for i in 1..n {
            k += EscapeBytes
            if b[k] != Percent {
                return -1
            }
            o := ReadHex(b, k + 1)
            if o < 0 {
                return -1
            }
            out[p + i] = Trunc[u8](o)
        }
        if !simd.ValidUtf8(out[p..p + n]) {
            return -1
        }
        k += EscapeBytes
        p += n
    }
    return p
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
