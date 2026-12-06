// Why: ES2025 Uint8Array Base64 and Hex methods encode and decode byte views with alphabet, padding, and chunk-handling options.
//
// What: Uint8ArrayFromBase64, Uint8ArrayFromHex, Uint8ArrayProtoToBase64, Uint8ArrayProtoToHex, Uint8ArrayProtoSetFromBase64, and Uint8ArrayProtoSetFromHex.
//
// How: Validates Uint8Array receivers, roots heap values in runtime.Temps across option reads and allocations, and polls periodically for termination.

import builtins.object
import oct_heap.word
import oct_object.realm
import runtime

const Base64Std: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
const Base64Url: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
const HexLower: str = "0123456789abcdef"

const LastChunkLoose: u8 = 0
const LastChunkStrict: u8 = 1
const LastChunkStopPartial: u8 = 2

const DecodeOk: u8 = 0
const DecodeSyntaxError: u8 = 1
const DecodeTerm: u8 = 2
const DecodeOom: u8 = 3

struct Base64Options {
    url: bool
    omit_padding: bool
    last_chunk: u8
}

struct DecodeOutcome {
    read: u64
    written: u64
    status: u8
}

/// Validates that `v` is a `Uint8Array` (not `Uint8ClampedArray` or other TypedArrays) and is not detached or
/// out-of-bounds (`ValidateUint8Array`). Returns its witness or `none` with a TypeError pending.
ValidateUint8Array(env: mut runtime.Env, v: word.Value, msg: str): ?TypedArrayWitness {
    k := TypedArrayKindOf(&*env, v) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    if k != TypedArrayKind.Uint8 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(v), k)
    if IsTypedArrayOutOfBounds(&w) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array buffer is detached or out of bounds")
        return none
    }
    return some(w)
}

/// `GetOptionsObject(options)`: `undefined` -> `some(false)` (no object), Object -> `some(true)`, else TypeError.
CheckOptionsObject(env: mut runtime.Env, v: word.Value): ?bool {
    if word.IsUndefined(v) {
        return some(false)
    }
    if !word.IsObject(v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Options must be an object or undefined")
        return none
    }
    return some(true)
}

/// Compares a JS String `w` (flattening if needed) against ASCII literal `lit`. Returns `some(bool)` or `none` on OOM.
StringEqualsAscii(env: mut runtime.Env, w: word.Value, lit: str): ?bool {
    if !word.IsString(w) {
        return some(false)
    }
    flat := env.s.Flatten(word.RefIndex(w)) else {
        _ = runtime.InternalIn(env)
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        _ = runtime.InternalIn(env)
        return none
    }
    b := cl.SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return none
    }
    want := lit.AsBytes()
    if b.Len() != want.Len() {
        return some(false)
    }
    for i in 0..want.Len() {
        if b[i] != want[i] {
            return some(false)
        }
    }
    return some(true)
}

/// Reads `alphabet` and `omitPadding` (for `toBase64`) or `alphabet` and `lastChunkHandling` (for `fromBase64` /
/// `setFromBase64`) from rooted `t[opts_slot]`.
ReadBase64Options(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, for_encode: bool): ?Base64Options {
    var out := Base64Options(url: false, omit_padding: false, last_chunk: LastChunkLoose)
    has_opts := CheckOptionsObject(env, t.Load(&*env.vs, opts_slot)) else {
        return none
    }
    if !has_opts {
        return some(out)
    }
    // 1. Let alphabet be ? Get(opts, "alphabet").
    alpha_atom := Atom(env, "alphabet") else {
        return none
    }
    alpha := runtime.GenericGetNamed(env, t.Load(&*env.vs, opts_slot), alpha_atom)
    if word.IsSentinel(alpha) {
        return none
    }
    if !word.IsUndefined(alpha) {
        if !word.IsString(alpha) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid base64 alphabet option")
            return none
        }
        r_a := object.ValueRoot.Push(env.root_scope, alpha)
        defer r_a.Pop()
        is_std := StringEqualsAscii(env, r_a.Load(), "base64") else {
            return none
        }
        if !is_std {
            is_url := StringEqualsAscii(env, r_a.Load(), "base64url") else {
                return none
            }
            if !is_url {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "alphabet must be 'base64' or 'base64url'")
                return none
            }
            out.url = true
        }
    }
    if for_encode {
        omit_atom := Atom(env, "omitPadding") else {
            return none
        }
        omit := runtime.GenericGetNamed(env, t.Load(&*env.vs, opts_slot), omit_atom)
        if word.IsSentinel(omit) {
            return none
        }
        out.omit_padding = runtime.ToBoolean(env, omit) == word.True
        return some(out)
    }
    // 2. Let lastChunkHandling be ? Get(opts, "lastChunkHandling").
    lc_atom := Atom(env, "lastChunkHandling") else {
        return none
    }
    lc := runtime.GenericGetNamed(env, t.Load(&*env.vs, opts_slot), lc_atom)
    if word.IsSentinel(lc) {
        return none
    }
    if !word.IsUndefined(lc) {
        if !word.IsString(lc) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid lastChunkHandling option")
            return none
        }
        r_lc := object.ValueRoot.Push(env.root_scope, lc)
        defer r_lc.Pop()
        is_loose := StringEqualsAscii(env, r_lc.Load(), "loose") else {
            return none
        }
        if !is_loose {
            is_strict := StringEqualsAscii(env, r_lc.Load(), "strict") else {
                return none
            }
            if is_strict {
                out.last_chunk = LastChunkStrict
            } else {
                is_stop := StringEqualsAscii(env, r_lc.Load(), "stop-before-partial") else {
                    return none
                }
                if !is_stop {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "lastChunkHandling must be 'loose', 'strict', or 'stop-before-partial'")
                    return none
                }
                out.last_chunk = LastChunkStopPartial
            }
        }
    }
    return some(out)
}

/// True for HTML/ECMAScript ASCII whitespace (TAB, LF, FF, CR, SPACE).
IsAsciiWhitespace(c: u8): bool {
    return c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0C || c == 0x0D
}

/// Advances `idx` past ASCII whitespace in `b`.
SkipAsciiWhitespace(b: []u8, idx: int): int {
    var i := idx
    for i < b.Len() && IsAsciiWhitespace(b[i]) {
        i += 1
    }
    return i
}

/// Maps an ASCII byte to its 6-bit Base64 value (`0..63`), or `0xFF` if invalid in `url` alphabet.
Base64Val(c: u8, url: bool): u8 {
    if c >= 0x41 && c <= 0x5A {
        return c -% 0x41
    }
    if c >= 0x61 && c <= 0x7A {
        return (c -% 0x61) +% 26
    }
    if c >= 0x30 && c <= 0x39 {
        return (c -% 0x30) +% 52
    }
    if url {
        if c == 0x2D {
            return 62
        }
        if c == 0x5F {
            return 63
        }
        return 0xFF
    }
    if c == 0x2B {
        return 62
    }
    if c == 0x2F {
        return 63
    }
    return 0xFF
}

/// Maps an ASCII hex digit to `0..15`, or `0xFF` if invalid.
HexVal(c: u8): u8 {
    if c >= 0x30 && c <= 0x39 {
        return c -% 0x30
    }
    if c >= 0x61 && c <= 0x66 {
        return (c -% 0x61) +% 10
    }
    if c >= 0x41 && c <= 0x46 {
        return (c -% 0x41) +% 10
    }
    return 0xFF
}

/// Termination poll helper taking shared `&runtime.Env` so callers holding flat-string spans do not conflict on `*env.s`.
PollShared(env: &runtime.Env, i: u64): bool {
    return (i & PollMask) == PollMask && runtime.TermPending(env)
}

/// Decodes Base64 bytes from `src` (flattened WTF-8 bytes) into `out` (capped by `max_len`), implementing the exact
/// ES2025 `FromBase64` algorithm. Every consumed character is ASCII (`< 0x80`), so byte offsets equal UTF-16 indices.
DecodeBase64Bytes(
    env: &runtime.Env,
    src: []u8,
    url: bool,
    last_chunk: u8,
    max_len: u64,
    out: mut List[u8],
): DecodeOutcome {
    if max_len == 0 {
        return DecodeOutcome(read: 0, written: 0, status: DecodeOk)
    }
    var idx := 0
    var read: u64 = 0
    var chunk: [4]u8 = [0; 4]
    var clen := 0
    var poll_i: u64 = 0
    for {
        if PollShared(env, poll_i) {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeTerm)
        }
        poll_i = poll_i +% 1
        idx = SkipAsciiWhitespace(src, idx)
        if idx >= src.Len() {
            if clen > 0 {
                if last_chunk == LastChunkStopPartial {
                    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOk)
                }
                if last_chunk == LastChunkLoose {
                    if clen == 1 {
                        return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
                    }
                    b0 := (chunk[0] << 2) | (chunk[1] >> 4)
                    out.Push(b0) else {
                        return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
                    }
                    if clen == 3 {
                        b1 := ((chunk[1] & 0x0F) << 4) | (chunk[2] >> 2)
                        out.Push(b1) else {
                            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
                        }
                    }
                    return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](out.Len()), status: DecodeOk)
                }
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
            }
            return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](out.Len()), status: DecodeOk)
        }
        c := src[idx]
        idx += 1
        if c == 0x3D {
            if clen < 2 {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
            }
            idx = SkipAsciiWhitespace(src, idx)
            if clen == 2 {
                if idx >= src.Len() {
                    if last_chunk == LastChunkStopPartial {
                        return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOk)
                    }
                    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
                }
                c2 := src[idx]
                idx += 1
                if c2 != 0x3D {
                    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
                }
                idx = SkipAsciiWhitespace(src, idx)
            }
            if idx < src.Len() {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
            }
            if last_chunk == LastChunkStrict {
                if (clen == 2 && (chunk[1] & 0x0F) != 0) || (clen == 3 && (chunk[2] & 0x03) != 0) {
                    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
                }
            }
            b0 := (chunk[0] << 2) | (chunk[1] >> 4)
            out.Push(b0) else {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
            }
            if clen == 3 {
                b1 := ((chunk[1] & 0x0F) << 4) | (chunk[2] >> 2)
                out.Push(b1) else {
                    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
                }
            }
            return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](out.Len()), status: DecodeOk)
        }
        remaining := max_len -% Cast[u64](out.Len())
        if (remaining == 1 && clen == 2) || (remaining == 2 && clen == 3) {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOk)
        }
        v := Base64Val(c, url)
        if v == 0xFF {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
        }
        chunk[clen] = v
        clen += 1
        if clen == 4 {
            b0 := (chunk[0] << 2) | (chunk[1] >> 4)
            b1 := ((chunk[1] & 0x0F) << 4) | (chunk[2] >> 2)
            b2 := ((chunk[2] & 0x03) << 6) | chunk[3]
            out.Push(b0) else {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
            }
            out.Push(b1) else {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
            }
            out.Push(b2) else {
                return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
            }
            clen = 0
            read = Cast[u64](idx)
            if Cast[u64](out.Len()) == max_len {
                return DecodeOutcome(read: read, written: max_len, status: DecodeOk)
            }
        }
    }
}

/// Decodes Hex bytes from `src` (flattened WTF-8 bytes with UTF-16 length `utf16_len`) into `out` (capped by `max_len`).
DecodeHexBytes(env: &runtime.Env, src: []u8, utf16_len: u32, max_len: u64, out: mut List[u8]): DecodeOutcome {
    if (utf16_len & 1) != 0 {
        return DecodeOutcome(read: 0, written: 0, status: DecodeSyntaxError)
    }
    var read: u64 = 0
    var poll_i: u64 = 0
    for Cast[int](read) + 1 < src.Len() && Cast[u64](out.Len()) < max_len {
        if PollShared(env, poll_i) {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeTerm)
        }
        poll_i = poll_i +% 1
        hi := HexVal(src[Cast[int](read)])
        lo := HexVal(src[Cast[int](read) + 1])
        if hi == 0xFF || lo == 0xFF {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeSyntaxError)
        }
        out.Push((hi << 4) | lo) else {
            return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOom)
        }
        read = read +% 2
    }
    return DecodeOutcome(read: read, written: Cast[u64](out.Len()), status: DecodeOk)
}

/// Allocates a new `%Uint8Array%` populated with `bytes` using `t` slots `0..4`.
MakeUint8ArrayFromBytes(env: mut runtime.Env, t: &runtime.Temps, bytes: []u8): word.Value {
    n := Cast[u64](bytes.Len())
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.Uint8ArrayProto))
    if !AllocTypedArrayCell(env, t, 1, 0, TypedArrayKind.Uint8) {
        return word.Exc
    }
    res := AllocateTypedArrayBuffer(env, t, 1, 2, 3, 4, TypedArrayKind.Uint8, n)
    if word.IsSentinel(res) {
        return res
    }
    if n > 0 {
        ta_idx := word.RefIndex(t.Load(&*env.vs, 1))
        buf_idx := word.RefIndex(TypedArrayBufferOf(&*env, ta_idx))
        if sr := OpenStoreRef(&*env, buf_idx) {
            for i in 0..bytes.Len() {
                if !StoreWriteByte(&*env, &sr, Cast[u64](i), bytes[i]) {
                    return runtime.InternalIn(env)
                }
            }
        }
    }
    return t.Load(&*env.vs, 1)
}

/// Builds the `{ read, written }` result object for `setFromBase64` / `setFromHex`.
MakeReadWrittenObj(env: mut runtime.Env, t: &runtime.Temps, out_slot: u64, read: u64, written: u64): word.Value {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, out_slot, obj)
    read_atom := Atom(env, "read") else {
        return word.Exc
    }
    written_atom := Atom(env, "written") else {
        return word.Exc
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, out_slot), read_atom, LenWord(read))) {
        return word.Exc
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, out_slot), written_atom, LenWord(written))) {
        return word.Exc
    }
    return t.Load(&*env.vs, out_slot)
}

/// Writes `bytes` into `into` (already re-validated as `w`) starting at `w.byte_offset`.
WriteBytesIntoUint8Array(env: mut runtime.Env, w: &TypedArrayWitness, bytes: []u8): bool {
    if bytes.Len() == 0 {
        return true
    }
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return false
    }
    for i in 0..bytes.Len() {
        if !StoreWriteByte(&*env, &sr, w.byte_offset +% Cast[u64](i), bytes[i]) {
            return false
        }
    }
    return true
}

// ============================================================================
// Uint8Array.fromBase64 ( string [ , options ] )
// ============================================================================

/// ES2025 `Uint8Array.fromBase64(string [, options])`.
export Uint8ArrayFromBase64(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, FromBase64In)
}

FromBase64In(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If string is not a String, throw a TypeError exception.
    s := runtime.Arg(&*env, fp, 0)
    if !word.IsString(s) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.fromBase64 requires a string argument")
    }
    t.Store(mut *env.vs, 0, s)
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    opts := ReadBase64Options(env, t, 1, false) else {
        return word.Exc
    }
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(flat))
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var bytes := List[u8].New(&sc)
    cl := env.s.Cells()
    span := cl.SpanOf(word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeBase64Bytes(&*env, src, opts.url, opts.last_chunk, 0xFFFF_FFFF_FFFF_FFFF, mut bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeOom {
        return runtime.InternalIn(env)
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid base64 string")
    }
    return MakeUint8ArrayFromBytes(env, t, bytes.Items())
}

// ============================================================================
// Uint8Array.fromHex ( string )
// ============================================================================

/// ES2025 `Uint8Array.fromHex(string)`.
export Uint8ArrayFromHex(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 5, FromHexIn)
}

FromHexIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If string is not a String, throw a TypeError exception.
    s := runtime.Arg(&*env, fp, 0)
    if !word.IsString(s) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.fromHex requires a string argument")
    }
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(flat))
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var bytes := List[u8].New(&sc)
    cl := env.s.Cells()
    fidx := word.RefIndex(t.Load(&*env.vs, 0))
    utf16_len := cl.Units(fidx)
    span := cl.SpanOf(fidx) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeHexBytes(&*env, src, utf16_len, 0xFFFF_FFFF_FFFF_FFFF, mut bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeOom {
        return runtime.InternalIn(env)
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid hex string")
    }
    return MakeUint8ArrayFromBytes(env, t, bytes.Items())
}

// ============================================================================
// Uint8Array.prototype.toBase64 ( [ options ] )
// ============================================================================

/// ES2025 `Uint8Array.prototype.toBase64([options])`.
export Uint8ArrayProtoToBase64(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 2, ToBase64In)
}

ToBase64In(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 1-2. ValidateUint8Array(O) before reading options.
    _ = ValidateUint8Array(env, t.Load(&*env.vs, 0), "Uint8Array.prototype.toBase64 requires a Uint8Array receiver") else {
        return word.Exc
    }
    opts := ReadBase64Options(env, t, 1, true) else {
        return word.Exc
    }
    // 6. Re-validate Uint8Array after options getters may have detached/resized it.
    w := ValidateUint8Array(env, t.Load(&*env.vs, 0), "Uint8Array.prototype.toBase64 requires a Uint8Array receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    if len == 0 {
        return word.EncodeStringUnchecked(env.names.empty)
    }
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    full_groups := len / 3
    rem := len % 3
    out_len := full_groups *% 4 +% (if rem == 0 { u64(0) } else if opts.omit_padding { rem +% 1 } else { u64(4) })
    var out := sc.Slice[u8](Cast[int](out_len)) else {
        return runtime.InternalIn(env)
    }
    tbl := if opts.url { Base64Url.AsBytes() } else { Base64Std.AsBytes() }
    var i: u64 = 0
    var p := 0
    for i + 2 < len {
        if PollShared(&*env, i) {
            return word.Term
        }
        b0 := StoreReadByte(&*env, &sr, w.byte_offset +% i)
        b1 := StoreReadByte(&*env, &sr, w.byte_offset +% i +% 1)
        b2 := StoreReadByte(&*env, &sr, w.byte_offset +% i +% 2)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int](((b0 & 0x03) << 4) | (b1 >> 4))]
        out[p + 2] = tbl[Cast[int](((b1 & 0x0F) << 2) | (b2 >> 6))]
        out[p + 3] = tbl[Cast[int](b2 & 0x3F)]
        i = i +% 3
        p += 4
    }
    if rem == 1 {
        b0 := StoreReadByte(&*env, &sr, w.byte_offset +% i)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int]((b0 & 0x03) << 4)]
        if !opts.omit_padding {
            out[p + 2] = 0x3D
            out[p + 3] = 0x3D
        }
    } else if rem == 2 {
        b0 := StoreReadByte(&*env, &sr, w.byte_offset +% i)
        b1 := StoreReadByte(&*env, &sr, w.byte_offset +% i +% 1)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int](((b0 & 0x03) << 4) | (b1 >> 4))]
        out[p + 2] = tbl[Cast[int]((b1 & 0x0F) << 2)]
        if !opts.omit_padding {
            out[p + 3] = 0x3D
        }
    }
    s_idx := env.s.NewFlat(out[..]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(s_idx)
}

// ============================================================================
// Uint8Array.prototype.toHex ( )
// ============================================================================

/// ES2025 `Uint8Array.prototype.toHex()`.
export Uint8ArrayProtoToHex(env: mut runtime.Env, fp: u64): word.Value {
    w := ValidateUint8Array(env, runtime.ThisArg(&*env, fp), "Uint8Array.prototype.toHex requires a Uint8Array receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    if len == 0 {
        return word.EncodeStringUnchecked(env.names.empty)
    }
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var out := sc.Slice[u8](Cast[int](len *% 2)) else {
        return runtime.InternalIn(env)
    }
    hex := HexLower.AsBytes()
    var i: u64 = 0
    for i < len {
        if PollShared(&*env, i) {
            return word.Term
        }
        b := StoreReadByte(&*env, &sr, w.byte_offset +% i)
        out[Cast[int](i *% 2)] = hex[Cast[int](b >> 4)]
        out[Cast[int](i *% 2 +% 1)] = hex[Cast[int](b & 0x0F)]
        i = i +% 1
    }
    s_idx := env.s.NewFlat(out[..]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(s_idx)
}

// ============================================================================
// Uint8Array.prototype.setFromBase64 ( string [ , options ] )
// ============================================================================

/// ES2025 `Uint8Array.prototype.setFromBase64(string [, options])`.
export Uint8ArrayProtoSetFromBase64(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, SetFromBase64In)
}

SetFromBase64In(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    // 1-2. ValidateUint8Array(into) before checking string/options.
    _ = ValidateUint8Array(env, t.Load(&*env.vs, 0), "Uint8Array.prototype.setFromBase64 requires a Uint8Array receiver") else {
        return word.Exc
    }
    // 3. If string is not a String, throw TypeError.
    if !word.IsString(t.Load(&*env.vs, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.prototype.setFromBase64 requires a string argument")
    }
    opts := ReadBase64Options(env, t, 2, false) else {
        return word.Exc
    }
    // Re-validate into after options getters.
    w := ValidateUint8Array(env, t.Load(&*env.vs, 0), "Uint8Array.prototype.setFromBase64 requires a Uint8Array receiver") else {
        return word.Exc
    }
    max_len := TypedArrayLength(&w)
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, 1))) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(flat))
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var bytes := List[u8].New(&sc)
    cl := env.s.Cells()
    span := cl.SpanOf(word.RefIndex(t.Load(&*env.vs, 1))) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeBase64Bytes(&*env, src, opts.url, opts.last_chunk, max_len, mut bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeOom {
        return runtime.InternalIn(env)
    }
    // Re-acquire witness after Flatten (moving nursery GC safety) and write decoded bytes even before throwing error.
    w2 := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), TypedArrayKind.Uint8)
    if !WriteBytesIntoUint8Array(env, &w2, bytes.Items()) {
        return runtime.InternalIn(env)
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid base64 string")
    }
    return MakeReadWrittenObj(env, t, 3, dec.read, dec.written)
}

// ============================================================================
// Uint8Array.prototype.setFromHex ( string )
// ============================================================================

/// ES2025 `Uint8Array.prototype.setFromHex(string)`.
export Uint8ArrayProtoSetFromHex(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 3, SetFromHexIn)
}

SetFromHexIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 1-2. ValidateUint8Array(into) before checking string.
    w := ValidateUint8Array(env, t.Load(&*env.vs, 0), "Uint8Array.prototype.setFromHex requires a Uint8Array receiver") else {
        return word.Exc
    }
    if !word.IsString(t.Load(&*env.vs, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.prototype.setFromHex requires a string argument")
    }
    max_len := TypedArrayLength(&w)
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, 1))) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(flat))
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var bytes := List[u8].New(&sc)
    cl := env.s.Cells()
    fidx := word.RefIndex(t.Load(&*env.vs, 1))
    utf16_len := cl.Units(fidx)
    span := cl.SpanOf(fidx) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeHexBytes(&*env, src, utf16_len, max_len, mut bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeOom {
        return runtime.InternalIn(env)
    }
    w2 := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), TypedArrayKind.Uint8)
    if !WriteBytesIntoUint8Array(env, &w2, bytes.Items()) {
        return runtime.InternalIn(env)
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid hex string")
    }
    return MakeReadWrittenObj(env, t, 2, dec.read, dec.written)
}
