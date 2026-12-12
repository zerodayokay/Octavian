// Why: a literal replacement can run entirely on byte spans without one substring and one index per match.
// What: TryLiteralReplaceAll for String.prototype.replaceAll with a non-callable replacement.
// How: count non-overlapping matches, check the UTF-16 size, then rescan into one reserved scratch buffer.
// A byte match cannot split a surrogate pair when the needle has no lone surrogate and is nonempty.

import jsstr = builtins.string
import oct_heap.word
import oct_object.string
import oct_object.tuning
import runtime
import std.simd

/// Poll at the same match interval in both passes as in the general replacement algorithm.
const ReplacePollInterval: int = 4096
const ReplacePollMask: u64 = u64(ReplacePollInterval) - 1

/// A flat or slice String's bytes, borrowed only until the next allocation on the JavaScript heap.
LiteralBytes(cl: string.Cells, s: word.Value): ?[]u8 from cl {
    span := cl.SpanOf(word.RefIndex(s)) else {
        return none
    }
    return cl.SpanBytes(span)
}

/// ECMA-262 22.1.3.20 steps 7–13. Return none for UTF-16 boundary-sensitive searches or a template
/// that needs GetSubstitution. Flatten the replacement only when a match exists.
TryLiteralReplaceAll(env: mut runtime.Env, t: &runtime.Temps): ?word.Value {
    _ = env.s.Flatten(word.RefIndex(t.Load(&*env.vs, SMStr))) else {
        return some(runtime.InternalIn(env))
    }
    _ = env.s.Flatten(word.RefIndex(t.Load(&*env.vs, SMArg0))) else {
        return some(runtime.InternalIn(env))
    }
    cl := env.s.Cells()
    hay := LiteralBytes(cl, t.Load(&*env.vs, SMStr)) else {
        return some(runtime.InternalIn(env))
    }
    needle := LiteralBytes(cl, t.Load(&*env.vs, SMArg0)) else {
        return some(runtime.InternalIn(env))
    }
    // The empty needle visits each UTF-16 boundary, including the middle of an astral character.
    if (needle.Len() == 0 && !simd.IsAscii(hay)) || jsstr.HasLoneSurrogate(needle) {
        return none
    }
    first := string.FindBytes(hay, needle, 0) else {
        return some(t.Load(&*env.vs, SMStr))
    }
    _ = env.s.Flatten(word.RefIndex(t.Load(&*env.vs, SMArg1))) else {
        return some(runtime.InternalIn(env))
    }
    // Reload all spans after flattening. Only a byte offset survives the allocation.
    return ReplaceLiteralBytes(env, t, first)
}

ReplaceLiteralBytes(env: mut runtime.Env, t: &runtime.Temps, first: int): ?word.Value {
    cl := env.s.Cells()
    replacement := LiteralBytes(cl, t.Load(&*env.vs, SMArg1)) else {
        return some(runtime.InternalIn(env))
    }
    if simd.IndexByte(replacement, b'$').IsSome() {
        return none
    }
    hay := LiteralBytes(cl, t.Load(&*env.vs, SMStr)) else {
        return some(runtime.InternalIn(env))
    }
    needle := LiteralBytes(cl, t.Load(&*env.vs, SMArg0)) else {
        return some(runtime.InternalIn(env))
    }
    if simd.Equal(needle, replacement) {
        return some(t.Load(&*env.vs, SMStr))
    }
    var sc := env.scratch.Sub() else {
        return some(runtime.InternalIn(env))
    }
    defer sc.Free()
    // A one-byte sequence is always ASCII. Replacing it with another ASCII byte
    // cannot change the UTF-16 length, split a sequence or join two surrogates.
    if needle.Len() == 1 && replacement.Len() == 1 {
        dst := sc.Slice[u8](hay.Len()) else {
            return some(runtime.InternalIn(env))
        }
        var start := 0
        for start < hay.Len() {
            if runtime.TermPending(&*env) {
                return some(word.Term)
            }
            end := if hay.Len() - start > ReplacePollInterval { start + ReplacePollInterval } else { hay.Len() }
            simd.ReplaceByte(mut dst[start..end], hay[start..end], needle[0], replacement[0])
            start = end
        }
        return some(jsstr.NewString(env, dst[..]))
    }
    var count: u64 = 1
    if needle.Len() == 0 {
        count = Cast[u64](hay.Len()) + 1
    } else if needle.Len() == 1 {
        count = Cast[u64](simd.Count(hay[first..], needle[0]))
    } else {
        var at := first
        for {
            at = string.FindBytes(hay, needle, at + needle.Len()) else {
                break
            }
            count += 1
            if (count & ReplacePollMask) == ReplacePollMask && runtime.TermPending(&*env) {
                return some(word.Term)
            }
        }
    }

    // Each length is at most StringMaxUnits and matches do not overlap. Joining two lone
    // surrogates can reduce the byte count but never the number of UTF-16 units.
    source_units := u64(cl.Units(word.RefIndex(t.Load(&*env.vs, SMStr))))
    removed := count * u64(cl.Units(word.RefIndex(t.Load(&*env.vs, SMArg0))))
    added := count * u64(cl.Units(word.RefIndex(t.Load(&*env.vs, SMArg1))))
    if removed > source_units {
        return some(runtime.InternalIn(env))
    }
    if source_units - removed + added > tuning.StringMaxUnits {
        return some(runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length"))
    }
    bytes := Cast[u64](hay.Len()) - count * Cast[u64](needle.Len()) + count * Cast[u64](replacement.Len())
    var out := List[u8].New(&sc)
    out.Reserve(Cast[int](bytes)) else {
        return some(runtime.InternalIn(env))
    }
    var prev := 0
    var hit := first
    for i in 0..count {
        if (i & ReplacePollMask) == ReplacePollMask && runtime.TermPending(&*env) {
            return some(word.Term)
        }
        if i != 0 {
            if needle.Len() == 0 {
                hit += 1
            } else {
                hit = string.FindBytes(hay, needle, prev) else {
                    return some(runtime.InternalIn(env))
                }
            }
        }
        if !AppendWtf8BytesMerged(mut out, hay[prev..hit]) || !AppendWtf8BytesMerged(mut out, replacement) {
            return some(runtime.InternalIn(env))
        }
        prev = hit + needle.Len()
    }
    if !AppendWtf8BytesMerged(mut out, hay[prev..]) {
        return some(runtime.InternalIn(env))
    }
    return some(jsstr.NewString(env, out.Items()))
}
