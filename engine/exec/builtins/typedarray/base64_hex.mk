// Why: ES2025 Uint8Array Base64 and Hex methods encode and decode byte views with alphabet, padding, and chunk-handling options.
//
// What: Uint8ArrayFromBase64, Uint8ArrayFromHex, Uint8ArrayProtoToBase64, Uint8ArrayProtoToHex, Uint8ArrayProtoSetFromBase64, and Uint8ArrayProtoSetFromHex.
//
// How: Validates Uint8Array receivers, roots heap values in runtime.Temps across option reads and allocations, and polls periodically for termination.

import builtins.buffer
import builtins.object
import oct_heap.word
import oct_object.realm
import oct_object.tuning
import runtime
import std.encoding

const Base64Std: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
const Base64Url: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
const HexLower: str = "0123456789abcdef"

const LastChunkLoose: u8 = 0
const LastChunkStrict: u8 = 1
const LastChunkStopPartial: u8 = 2

const DecodeOk: u8 = 0
const DecodeSyntaxError: u8 = 1
const DecodeTerm: u8 = 2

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

// ECMA-262 ValidateUint8Array checks the brand only. Option getters can still
// restore an out-of-bounds view before ValidateTypedArrayBounds runs.
HasUint8Brand(env: &runtime.Env, v: word.Value): bool {
    k := TypedArrayKindOf(env, v) else { return false }
    return k == TypedArrayKind.Uint8
}

/// Check both the brand and the current bounds when no more user code can run.
ValidateUint8Array(env: mut runtime.Env, v: word.Value, msg: str): ?TypedArrayWitness {
    if !HasUint8Brand(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(v), TypedArrayKind.Uint8)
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
SkipAsciiWhitespace(env: &runtime.Env, b: []u8, idx: int): ?int {
    var i := idx
    for i < b.Len() && IsAsciiWhitespace(b[i]) {
        if PollShared(env, Cast[u64](i)) {
            return none
        }
        i += 1
    }
    return some(i)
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
    out: mut []u8,
): DecodeOutcome {
    if max_len == 0 {
        return DecodeOutcome(read: 0, written: 0, status: DecodeOk)
    }
    // The kernel stops before the first block containing whitespace, padding
    // or a non-alphabet byte. Resume at that block to preserve the exact read
    // count, including the early return when the destination fills.
    var idx := 0
    var written := 0
    for src.Len() - idx >= CodecBlock && out.Len() - written >= CodecBlock {
        if runtime.TermPending(env) {
            return DecodeOutcome(read: Cast[u64](idx), written: Cast[u64](written), status: DecodeTerm)
        }
        step := DecodeBase64Blocks(mut out[written..], src[idx..WindowEnd(src.Len(), idx)], url)
        if step.read == 0 { break }
        idx += step.read
        written += step.wrote
    }
    var read := Cast[u64](idx)
    if Cast[u64](written) == max_len {
        return DecodeOutcome(read: read, written: max_len, status: DecodeOk)
    }
    digits := if url { Base64UrlDigits } else { Base64Digits }
    var chunk: [Base64Quantum]u8 = [0; Base64Quantum]
    var clen := 0
    var poll_i: u64 = 0
    for {
        if PollShared(env, poll_i) {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeTerm)
        }
        poll_i = poll_i +% 1
        // A full unpadded quantum needs no whitespace, partial-input or pad handling.
        // The first invalid byte falls through to the exact algorithm, without consuming anything.
        if clen == 0 && out.Len() - written >= Base64Group && src.Len() - idx >= Base64Quantum {
            a := digits[Cast[int](src[idx])]
            b := digits[Cast[int](src[idx + 1])]
            c := digits[Cast[int](src[idx + 2])]
            d := digits[Cast[int](src[idx + Base64Quantum - 1])]
            if (a | b | c | d) != CodecInvalid {
                out[written] = (a << 2) | (b >> NibbleBits)
                out[written + 1] = ((b & NibbleMask) << NibbleBits) | (c >> 2)
                out[written + 2] = ((c & PairMask) << SextetBits) | d
                written += Base64Group
                idx += Base64Quantum
                read = Cast[u64](idx)
                if Cast[u64](written) == max_len {
                    return DecodeOutcome(read: read, written: max_len, status: DecodeOk)
                }
                continue
            }
        }
        idx = SkipAsciiWhitespace(env, src, idx) else {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeTerm)
        }
        if idx >= src.Len() {
            if clen > 0 {
                if last_chunk == LastChunkStopPartial {
                    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeOk)
                }
                if last_chunk == LastChunkLoose {
                    if clen == 1 {
                        return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
                    }
                    b0 := (chunk[0] << 2) | (chunk[1] >> NibbleBits)
                    out[written] = b0
                    written += 1
                    if clen == Base64Group {
                        b1 := ((chunk[1] & NibbleMask) << NibbleBits) | (chunk[2] >> 2)
                        out[written] = b1
                        written += 1
                    }
                    return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](written), status: DecodeOk)
                }
                return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
            }
            return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](written), status: DecodeOk)
        }
        c := src[idx]
        idx += 1
        if c == CodecPad {
            if clen < 2 {
                return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
            }
            idx = SkipAsciiWhitespace(env, src, idx) else {
                return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeTerm)
            }
            if clen == 2 {
                if idx >= src.Len() {
                    if last_chunk == LastChunkStopPartial {
                        return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeOk)
                    }
                    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
                }
                c2 := src[idx]
                idx += 1
                if c2 != CodecPad {
                    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
                }
                idx = SkipAsciiWhitespace(env, src, idx) else {
                    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeTerm)
                }
            }
            if idx < src.Len() {
                return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
            }
            if last_chunk == LastChunkStrict {
                if (clen == 2 && (chunk[1] & NibbleMask) != 0) || (clen == Base64Group && (chunk[2] & PairMask) != 0) {
                    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
                }
            }
            b0 := (chunk[0] << 2) | (chunk[1] >> NibbleBits)
            out[written] = b0
            written += 1
            if clen == Base64Group {
                b1 := ((chunk[1] & NibbleMask) << NibbleBits) | (chunk[2] >> 2)
                out[written] = b1
                written += 1
            }
            return DecodeOutcome(read: Cast[u64](src.Len()), written: Cast[u64](written), status: DecodeOk)
        }
        remaining := max_len -% Cast[u64](written)
        if (remaining == 1 && clen == 2) || (remaining == 2 && clen == Base64Group) {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeOk)
        }
        v := digits[Cast[int](c)]
        if v == CodecInvalid {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
        }
        chunk[clen] = v
        clen += 1
        if clen == Base64Quantum {
            b0 := (chunk[0] << 2) | (chunk[1] >> NibbleBits)
            b1 := ((chunk[1] & NibbleMask) << NibbleBits) | (chunk[2] >> 2)
            b2 := ((chunk[2] & PairMask) << SextetBits) | chunk[3]
            out[written] = b0
            written += 1
            out[written] = b1
            written += 1
            out[written] = b2
            written += 1
            clen = 0
            read = Cast[u64](idx)
            if Cast[u64](written) == max_len {
                return DecodeOutcome(read: read, written: max_len, status: DecodeOk)
            }
        }
    }
}

/// Decodes Hex bytes from `src` (flattened WTF-8 bytes with UTF-16 length `utf16_len`) into `out` (capped by `max_len`).
DecodeHexBytes(env: &runtime.Env, src: []u8, utf16_len: u32, max_len: u64, out: mut []u8): DecodeOutcome {
    if (utf16_len & 1) != 0 {
        return DecodeOutcome(read: 0, written: 0, status: DecodeSyntaxError)
    }
    var written := 0
    for out.Len() - written >= CodecBlock {
        if runtime.TermPending(env) {
            return DecodeOutcome(read: Cast[u64](written * 2), written: Cast[u64](written), status: DecodeTerm)
        }
        at := written * 2
        n := DecodeHexBlocks(mut out[written..], src[at..WindowEnd(src.Len(), at)])
        if n == 0 { break }
        written += n
    }
    var read := Cast[u64](written * 2)
    var poll_i: u64 = 0
    for Cast[int](read) + 1 < src.Len() && Cast[u64](written) < max_len {
        if PollShared(env, poll_i) {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeTerm)
        }
        poll_i = poll_i +% 1
        hi := HexDigits[Cast[int](src[Cast[int](read)])]
        lo := HexDigits[Cast[int](src[Cast[int](read) + 1])]
        if hi == CodecInvalid || lo == CodecInvalid {
            return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeSyntaxError)
        }
        out[written] = (hi << NibbleBits) | lo
        written += 1
        read = read +% 2
    }
    return DecodeOutcome(read: read, written: Cast[u64](written), status: DecodeOk)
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
        w := MakeTypedArrayWithBufferWitnessRecord(&*env, ta_idx, TypedArrayKind.Uint8)
        result := WriteBytesIntoUint8Array(env, &w, bytes)
        if word.IsSentinel(result) {
            return result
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
WriteBytesIntoUint8Array(env: mut runtime.Env, w: &TypedArrayWitness, bytes: []u8): word.Value {
    if bytes.Len() == 0 {
        return word.True
    }
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    if sr.backing_kind == StoreKindHeap || sr.backing_kind == StoreKindDataStore {
        var start := 0
        for start < bytes.Len() {
            if runtime.TermPending(&*env) {
                return word.Term
            }
            end := if bytes.Len() - start > CodecPollBytes { start + CodecPollBytes } else { bytes.Len() }
            if !buffer.WriteArrayBufferSlice(&*env, w.buf_idx, w.byte_offset +% Cast[u64](start), bytes[start..end]) {
                return runtime.InternalIn(env)
            }
            start = end
        }
        return word.True
    }
    // Shared stores require ordered byte writes. Keep external backing hooks intact too.
    for i in 0..bytes.Len() {
        if PollShared(&*env, Cast[u64](i)) {
            return word.Term
        }
        if !StoreWriteByte(&*env, &sr, w.byte_offset +% Cast[u64](i), bytes[i]) {
            return runtime.InternalIn(env)
        }
    }
    return word.True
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
    cl := env.s.Cells()
    span := cl.SpanOf(word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // Whitespace, padding and malformed suffixes can only shorten the decoded prefix.
    cap := MinU64(Cast[u64](src.Len()) * u64(Base64Group) / u64(Base64Quantum), CodecUnlimited)
    bytes := sc.Slice[u8](Cast[int](cap)) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeBase64Bytes(&*env, src, opts.url, opts.last_chunk, CodecUnlimited, bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid base64 string")
    }
    return MakeUint8ArrayFromBytes(env, t, bytes[0..Cast[int](dec.written)])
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
    cl := env.s.Cells()
    fidx := word.RefIndex(t.Load(&*env.vs, 0))
    utf16_len := cl.Units(fidx)
    span := cl.SpanOf(fidx) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // Whitespace, padding and malformed suffixes can only shorten the decoded prefix.
    cap := MinU64(u64(utf16_len) / 2, CodecUnlimited)
    bytes := sc.Slice[u8](Cast[int](cap)) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeHexBytes(&*env, src, utf16_len, CodecUnlimited, bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid hex string")
    }
    return MakeUint8ArrayFromBytes(env, t, bytes[0..Cast[int](dec.written)])
}

// A verified heap slice is valid until the next allocation. Empty means the backing
// store needs its own access protocol (shared, Wasm, host or DataStore).
CodecByte(env: &runtime.Env, sr: &StoreRef, raw: []u8, offset: u64, i: u64): u8 {
    if raw.Len() != 0 {
        return raw[Cast[int](i)]
    }
    return StoreReadByte(env, sr, offset +% i)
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
    if !HasUint8Brand(&*env, t.Load(&*env.vs, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.prototype.toBase64 requires a Uint8Array receiver")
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
    full_groups := len / u64(Base64Group)
    rem := len % u64(Base64Group)
    out_len := full_groups *% u64(Base64Quantum) +% (if rem == 0 { u64(0) } else if opts.omit_padding { rem +% 1 } else { u64(Base64Quantum) })
    if out_len > tuning.StringMaxUnits {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length")
    }
    var out := sc.Slice[u8](Cast[int](out_len)) else {
        return runtime.InternalIn(env)
    }
    tbl := if opts.url { Base64Url.AsBytes() } else { Base64Std.AsBytes() }
    raw := HeapViewBytes(&*env, &w) else { "".AsBytes() }
    var i: u64 = 0
    var p := 0
    // Only an ordinary heap view admits unordered loads. Shared and external
    // stores continue to use CodecByte for every input byte.
    for raw.Len() - Cast[int](i) >= CodecBlock {
        if runtime.TermPending(&*env) { return word.Term }
        at := Cast[int](i)
        // Split at a full quantum, keeping final padding under ECMA-262 control.
        avail := WindowEnd(raw.Len(), at) - at
        n := avail - avail % Base64Group
        alphabet := if opts.url { encoding.Base64UrlRaw } else { encoding.Base64Raw }
        p += encoding.Base64EncodeTo(mut out[p..], raw[at..at + n], alphabet)
        i = i +% Cast[u64](n)
    }
    for i + 2 < len {
        if PollShared(&*env, i) {
            return word.Term
        }
        b0 := CodecByte(&*env, &sr, raw, w.byte_offset, i)
        b1 := CodecByte(&*env, &sr, raw, w.byte_offset, i +% 1)
        b2 := CodecByte(&*env, &sr, raw, w.byte_offset, i +% 2)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int](((b0 & PairMask) << NibbleBits) | (b1 >> NibbleBits))]
        out[p + 2] = tbl[Cast[int](((b1 & NibbleMask) << 2) | (b2 >> SextetBits))]
        out[p + Base64Quantum - 1] = tbl[Cast[int](b2 & SextetMask)]
        i = i +% u64(Base64Group)
        p += Base64Quantum
    }
    if rem == 1 {
        b0 := CodecByte(&*env, &sr, raw, w.byte_offset, i)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int]((b0 & PairMask) << NibbleBits)]
        if !opts.omit_padding {
            out[p + 2] = CodecPad
            out[p + Base64Quantum - 1] = CodecPad
        }
    } else if rem == 2 {
        b0 := CodecByte(&*env, &sr, raw, w.byte_offset, i)
        b1 := CodecByte(&*env, &sr, raw, w.byte_offset, i +% 1)
        out[p] = tbl[Cast[int](b0 >> 2)]
        out[p + 1] = tbl[Cast[int](((b0 & PairMask) << NibbleBits) | (b1 >> NibbleBits))]
        out[p + 2] = tbl[Cast[int]((b1 & NibbleMask) << 2)]
        if !opts.omit_padding {
            out[p + Base64Quantum - 1] = CodecPad
        }
    }
    s_idx := env.s.NewFlatTrustedAscii(out[..]) else {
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
    if len > tuning.StringMaxUnits / 2 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length")
    }
    var out := sc.Slice[u8](Cast[int](len *% 2)) else {
        return runtime.InternalIn(env)
    }
    hex := HexLower.AsBytes()
    raw := HeapViewBytes(&*env, &w) else { "".AsBytes() }
    var i: u64 = 0
    for raw.Len() - Cast[int](i) >= CodecBlock {
        if runtime.TermPending(&*env) { return word.Term }
        at := Cast[int](i)
        n := EncodeHexBlocks(mut out[at * 2..], raw[at..WindowEnd(raw.Len(), at)])
        if n == 0 { break }
        i = i +% Cast[u64](n)
    }
    for i < len {
        if PollShared(&*env, i) {
            return word.Term
        }
        b := CodecByte(&*env, &sr, raw, w.byte_offset, i)
        out[Cast[int](i *% 2)] = hex[Cast[int](b >> NibbleBits)]
        out[Cast[int](i *% 2 +% 1)] = hex[Cast[int](b & NibbleMask)]
        i = i +% 1
    }
    s_idx := env.s.NewFlatTrustedAscii(out[..]) else {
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
    if !HasUint8Brand(&*env, t.Load(&*env.vs, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Uint8Array.prototype.setFromBase64 requires a Uint8Array receiver")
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
    cl := env.s.Cells()
    span := cl.SpanOf(word.RefIndex(t.Load(&*env.vs, 1))) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // Whitespace, padding and malformed suffixes can only shorten the decoded prefix.
    cap := MinU64(Cast[u64](src.Len()) * u64(Base64Group) / u64(Base64Quantum), max_len)
    bytes := sc.Slice[u8](Cast[int](cap)) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeBase64Bytes(&*env, src, opts.url, opts.last_chunk, max_len, bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    // Re-acquire witness after Flatten (moving nursery GC safety) and write decoded bytes even before throwing error.
    w2 := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), TypedArrayKind.Uint8)
    result := WriteBytesIntoUint8Array(env, &w2, bytes[0..Cast[int](dec.written)])
    if word.IsSentinel(result) {
        return result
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
    cl := env.s.Cells()
    fidx := word.RefIndex(t.Load(&*env.vs, 1))
    utf16_len := cl.Units(fidx)
    span := cl.SpanOf(fidx) else {
        return runtime.InternalIn(env)
    }
    src := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // Whitespace, padding and malformed suffixes can only shorten the decoded prefix.
    cap := MinU64(u64(utf16_len) / 2, max_len)
    bytes := sc.Slice[u8](Cast[int](cap)) else {
        return runtime.InternalIn(env)
    }
    dec := DecodeHexBytes(&*env, src, utf16_len, max_len, bytes)
    if dec.status == DecodeTerm {
        return word.Term
    }
    w2 := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), TypedArrayKind.Uint8)
    result := WriteBytesIntoUint8Array(env, &w2, bytes[0..Cast[int](dec.written)])
    if word.IsSentinel(result) {
        return result
    }
    if dec.status == DecodeSyntaxError {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid hex string")
    }
    return MakeReadWrittenObj(env, t, 2, dec.read, dec.written)
}
