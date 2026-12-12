// Why: Annex B escape and unescape operate on UTF-16 units, including unpaired
// surrogates. Applying a UTF-8 URI codec loses their observable behavior.
// What: The legacy global escape and unescape functions.
// How: Stage bounded runs of units before appending. Only the rooted input
// and a logical cursor survive a builder flush and its possible collection.

import builtins.object
import jsstr = builtins.string
import oct_heap.word
import oct_object.string
import runtime

const LegacyChunkUnits: int = 256

// ECMA-262 B.2.1.1 escape (sec-escape-string)
/// Escape non-word code units with uppercase two- or four-digit hex.
export EscapeNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1-7. Coerce once, then append the escaped form of each code unit.
    return LegacyString(env, fp, false)
}

// ECMA-262 B.2.1.2 unescape (sec-unescape-string)
/// Decode valid %XX and %uXXXX forms only. Preserve malformed text.
export UnescapeNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1-6. Coerce once, then consume each valid escape as a single unit.
    return LegacyString(env, fp, true)
}

LegacyString(env: mut runtime.Env, fp: u64, decode: bool): word.Value {
    input := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(input) {
        return input
    }
    flat := env.s.Flatten(word.RefIndex(input)) else {
        return runtime.Fault(env, OutOfMemory)
    }
    root := object.ValueRoot.Push(env.root_scope, word.EncodeStringUnchecked(flat))
    defer root.Pop()
    var builder := jsstr.NewBuilder(fp)
    defer builder.ReleaseTemps(env)
    var pos := string.Pos(byte: 0, odd: false)
    var units: [LegacyChunkUnits]u16 = [0; LegacyChunkUnits]
    for {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        cl := env.s.Cells()
        span := cl.SpanOf(word.RefIndex(root.Load())) else {
            return runtime.InternalIn(env)
        }
        b := cl.SpanBytes(span) else {
            return runtime.InternalIn(env)
        }
        if pos.byte >= span.len {
            break
        }
        n := ReadLegacyChunk(b, mut pos, mut units, decode)
        if n == 0 {
            return runtime.InternalIn(env)
        }
        for i in 0..n {
            r := if decode { builder.PushUnit(env, units[i]) } else { PushEscape(env, mut builder, units[i]) }
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    return builder.End(env, word.True)
}

ReadLegacyChunk(b: []u8, pos: mut string.Pos, out: mut []u16, decode: bool): int {
    var n := 0
    for n < out.Len() && pos.byte < Cast[u64](b.Len()) {
        k := Cast[int](pos.byte)
        if decode && b[k] == Percent && k + EscapeBytes <= b.Len() {
            if b[k + 1] == LowerU && k + LongEscapeBytes <= b.Len() {
                hi := ReadHex(b, k + 2)
                lo := ReadHex(b, k + LongEscapeBytes - 2)
                if hi >= 0 && lo >= 0 {
                    out[n] = (Trunc[u16](hi) << ByteBits) | Trunc[u16](lo)
                    n += 1
                    pos.byte += u64(LongEscapeBytes)
                    continue
                }
            } else {
                byte := ReadHex(b, k + 1)
                if byte >= 0 {
                    out[n] = Trunc[u16](byte)
                    n += 1
                    pos.byte += u64(EscapeBytes)
                    continue
                }
            }
        }
        // On failure consume just the percent itself. A later percent
        // could start a well-formed escape inside the malformed sequence.
        unit := string.UnitAt(b, *pos) else {
            return 0
        }
        out[n] = unit
        n += 1
        *pos = string.Advance(b, *pos, 1)
    }
    return n
}

PushEscape(env: mut runtime.Env, builder: mut jsstr.Builder, unit: u16): word.Value {
    var buf: [LongEscapeBytes]u8 = [0; LongEscapeBytes]
    if Cast[int](unit) < ByteCount {
        if (Alphabet[Cast[int](unit)] & LegacyMask) != 0 {
            buf[0] = Trunc[u8](unit)
            return builder.Push(env, buf[0..1])
        }
        buf[0] = Percent
        WriteHex(mut buf, 1, Trunc[u8](unit))
        return builder.Push(env, buf[0..EscapeBytes])
    }
    buf[0] = Percent
    buf[1] = LowerU
    WriteHex(mut buf, 2, Trunc[u8](unit >> ByteBits))
    WriteHex(mut buf, LongEscapeBytes - 2, Trunc[u8](unit))
    return builder.Push(env, &buf)
}
