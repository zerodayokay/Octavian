// Why: Tests `Rt` value-form comparison (`===`, `!==`) and conversion (`ToObject`, `ToBoolean`, `Not`) fallbacks.
// What: Two `test` blocks checking primitive word decisions and `NeedsEnv()`/`InternalError` sentinels for cell-backed values.
// How: Clears pending error placeholders via helper predicates and verifies exact `word.Value` outputs on an unpublished `AgentBlock`.

import oct_heap.roots
import oct_heap.trusted
import oct_heap.word
import runtime
import stdmath = std.math

/// True when `w` is EXC with the internal error's placeholder pending, which it clears.
Internal(h: mut roots.Heap, w: word.Value): bool {
    k := runtime.PlaceholderKind(h.Cx().pending) else {
        return false
    }
    h.CxMut().pending = word.Undefined
    return w == word.Exc && k == runtime.ErrorKind.Internal
}

/// True when `w` is EXC with a TypeError's placeholder pending, which it clears.
TypeErr(h: mut roots.Heap, w: word.Value): bool {
    k := runtime.PlaceholderKind(h.Cx().pending) else {
        return false
    }
    h.CxMut().pending = word.Undefined
    return w == word.Exc && k == runtime.ErrorKind.TypeError
}

test "L1-63 Rt value-form compare fallbacks: === and !== by their words; two Strings need the environment" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    nan := word.Box(stdmath.Nan)
    one := word.BoxInt32(1)
    sw := word.EncodeStringUnchecked(16)
    sw2 := word.EncodeStringUnchecked(32)
    obj := word.EncodeObjectUnchecked(64)
    obj2 := word.EncodeObjectUnchecked(96)
    // ===: Numbers by value (NaN unequal, -0 equal to +0), identity otherwise, two Strings need their cells.
    Assert(Rt.GenericStrictEq(mut h, word.Box(1.0), one) == word.True && Rt.GenericStrictEq(mut h, nan, nan) == word.False)
    Assert(Rt.GenericStrictEq(mut h, word.Box(-0.0), word.BoxInt32(0)) == word.True && Rt.GenericStrictNe(mut h, nan, nan) == word.True)
    Assert(Rt.GenericStrictEq(mut h, obj, obj) == word.True && Rt.GenericStrictEq(mut h, obj, obj2) == word.False)
    Assert(Rt.GenericStrictEq(mut h, one, word.True) == word.False && Rt.GenericStrictEq(mut h, sw, sw) == word.True)
    Assert(IsFallback(Rt.GenericStrictEq(mut h, sw, sw2)) && IsFallback(Rt.GenericStrictNe(mut h, sw, sw2)))
    // ==, !=, <, <=, >, >= take the frame form because they may invoke user script.
    Assert(Rt.GenericIsUndefOrNull(mut h, word.Null) == word.True && Rt.GenericIsUndef(mut h, word.Null) == word.False)
}

test "L1-63 Rt value-form conversion fallbacks: ToObject, ToBoolean and Not by their words" {
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    var h := roots.Heap.Of(mut c)
    sw := word.EncodeStringUnchecked(16)
    obj := word.EncodeObjectUnchecked(64)
    Assert(Rt.GenericToObject(mut h, obj) == obj && IsFallback(Rt.GenericToObject(mut h, word.Null)))
    Assert(IsFallback(Rt.ToBoolean(mut h, obj)) && Rt.ToBoolean(mut h, word.Box(stdmath.Nan)) == word.False)
    Assert(Rt.GenericNot(mut h, word.BoxInt32(0)) == word.True && IsFallback(Rt.GenericNot(mut h, obj)))
    Assert(IsFallback(Rt.ToBoolean(mut h, sw)) && IsFallback(Rt.GenericNot(mut h, sw)))
    Assert(Internal(mut h, Rt.ToPrimitive(mut h, 64)))
}
