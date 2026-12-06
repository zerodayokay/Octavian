// Why: Implements ES2025 `RegExp.escape(S)` so arbitrary strings match literally inside any RegExp pattern.
// What: `RegExpEscape`.
// How: Implements ECMA-262 22.2.5.1 (`EncodeForRegExpEscape`), escaping syntax characters, other punctuators, whitespace, line terminators, lone surrogates, and leading ASCII alphanumerics.

import builtins.object
import oct_heap.word
import runtime
import wtf8 = std.text.wtf8

const HexLower: [16]u8 = [
    b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7',
    b'8', b'9', b'a', b'b', b'c', b'd', b'e', b'f',
]

PushHex2(out: mut List[u8], b: u32): OutOfMemory!void {
    try out.Push(b'\\')
    try out.Push(b'x')
    try out.Push(HexLower[Cast[int]((b >> 4) & 0xF)])
    try out.Push(HexLower[Cast[int](b & 0xF)])
}

PushHex4(out: mut List[u8], cp: u32): OutOfMemory!void {
    try out.Push(b'\\')
    try out.Push(b'u')
    try out.Push(HexLower[Cast[int]((cp >> 12) & 0xF)])
    try out.Push(HexLower[Cast[int]((cp >> 8) & 0xF)])
    try out.Push(HexLower[Cast[int]((cp >> 4) & 0xF)])
    try out.Push(HexLower[Cast[int](cp & 0xF)])
}

IsAsciiAlphaNum(c: u32): bool {
    return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A)
}

IsSyntaxOrSlash(c: u32): bool {
    return c == 0x5E || c == 0x24 || c == 0x5C || c == 0x2E || c == 0x2A || c == 0x2B || c == 0x3F || c == 0x28 || c == 0x29 || c == 0x5B || c == 0x5D || c == 0x7B || c == 0x7D || c == 0x7C || c == 0x2F
}

IsOtherPunctuator(c: u32): bool {
    // ECMA-262 22.2.5.1.1: `, - = < > # & ! % : ; @ ~ ' ` "`
    return c == 0x2C || c == 0x2D || c == 0x3D || c == 0x3C || c == 0x3E || c == 0x23 || c == 0x26 || c == 0x21 || c == 0x25 || c == 0x3A || c == 0x3B || c == 0x40 || c == 0x7E || c == 0x27 || c == 0x60 || c == 0x22
}

IsWhiteSpaceOrLineTerm(c: u32): bool {
    if c == 0x20 || c == 0xA0 || c == 0x1680 || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000 || c == 0xFEFF {
        return true
    }
    return c >= 0x2000 && c <= 0x200A
}

PushWtf8CodePoint(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

/// Encodes one code point per ECMA-262 `EncodeForRegExpEscape(c)`.
EncodeEscapeCp(out: mut List[u8], c: u32): OutOfMemory!void {
    if IsSyntaxOrSlash(c) {
        try out.Push(b'\\')
        try out.Push(Trunc[u8](c))
        return
    }
    if c == 0x09 {
        try out.Push(b'\\')
        try out.Push(b't')
        return
    }
    if c == 0x0A {
        try out.Push(b'\\')
        try out.Push(b'n')
        return
    }
    if c == 0x0B {
        try out.Push(b'\\')
        try out.Push(b'v')
        return
    }
    if c == 0x0C {
        try out.Push(b'\\')
        try out.Push(b'f')
        return
    }
    if c == 0x0D {
        try out.Push(b'\\')
        try out.Push(b'r')
        return
    }
    if IsOtherPunctuator(c) || IsWhiteSpaceOrLineTerm(c) || (c >= 0xD800 && c <= 0xDFFF) {
        if c <= 0xFF {
            try PushHex2(out, c)
        } else {
            try PushHex4(out, c)
        }
        return
    }
    try PushWtf8CodePoint(out, c)
}

// ECMA-262 22.2.5.1 RegExp.escape (sec-regexp.escape)
/// `RegExp.escape(S)`: returns an escaped literal pattern string; throws `TypeError` if `S` is not a String.
export RegExpEscape(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If S is not a String, throw a TypeError exception.
    if !word.IsString(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.escape requires a string argument")
    }
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    flat := env.s.Flattened(word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    cl := env.s.Cells()
    span := cl.SpanIn(flat) else {
        return runtime.InternalIn(env)
    }
    b := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    if b.Len() == 0 {
        return word.EncodeStringUnchecked(env.names.empty)
    }
    w := wtf8.Wtf8.From(b) else {
        return runtime.InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var out := List[u8].New(&sc)
    var cps := w.CodePoints()
    var first := true
    for {
        cp := cps.Next() else {
            break
        }
        if first {
            first = false
            if IsAsciiAlphaNum(cp) {
                PushHex2(mut out, cp) else { return runtime.InternalIn(env) }
                continue
            }
        }
        EncodeEscapeCp(mut out, cp) else { return runtime.InternalIn(env) }
    }
    return object.NewString(env, out.Items())
}
