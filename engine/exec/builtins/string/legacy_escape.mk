// Why: Annex B escape and unescape operate on UTF-16 units, including unpaired
// surrogates. Applying a UTF-8 URI codec loses their observable behavior.
// What: The legacy global escape and unescape functions.
// How: Stage bounded runs of units before appending. Only the rooted input
// and a logical cursor survive a builder flush and its possible collection.

import builtins.global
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
    words := [word.EncodeStringUnchecked(flat)]
    root := runtime.ReserveTopWith(env, &words) else {
        return word.Exc
    }
    defer runtime.Release(env, root)
    var builder := NewBuilder(fp)
    defer builder.ReleaseTemps(env)
    var pos := string.Pos(byte: 0, odd: false)
    var units: [LegacyChunkUnits]u16 = [0; LegacyChunkUnits]
    for {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        cl := env.s.Cells()
        span := cl.SpanOf(word.RefIndex(root.Load(&*env.vs, 0))) else {
            return runtime.InternalIn(env)
        }
        b := cl.SpanBytes(span) else {
            return runtime.InternalIn(env)
        }
        if pos.byte >= span.len {
            break
        }
        n := global.ReadLegacyChunk(b, mut pos, mut units, decode)
        if n == 0 {
            return runtime.InternalIn(env)
        }
        for i in 0..n {
            var buf: [global.LongEscapeBytes]u8 = [0; global.LongEscapeBytes]
            var r := word.Undefined
            if decode {
                r = builder.PushUnit(env, units[i])
            } else {
                len := global.EncodeLegacyUnit(units[i], mut buf)
                r = builder.Push(env, buf[0..len])
            }
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    return builder.End(env, word.True)
}
