// Why: word-level ToBoolean and dual Int32/Double number operations must handle specials, -0, NaNs, and corrupted bit patterns without panicking.
// What: tests for Value ToBoolean across all tag forms and NumberEqual / SameNumberValue / SameNumberValueZero.
// How: exercises Int32, Double, special, reference, and synthetic corrupted words against ECMA-262 numeric equality semantics.

import oct_heap.word

test "value ToBoolean across specials, numbers, references, and corrupted words" {
    Assert(Layer() == 3)

    // Booleans and nullish.
    Assert(ToBoolean(word.True) == BoolResult.True)
    Assert(ToBoolean(word.False) == BoolResult.False)
    Assert(ToBoolean(word.Undefined) == BoolResult.False)
    Assert(ToBoolean(word.Null) == BoolResult.False)

    // Int32 form.
    Assert(ToBoolean(word.BoxInt32(0)) == BoolResult.False)
    Assert(ToBoolean(word.BoxInt32(1)) == BoolResult.True)
    Assert(ToBoolean(word.BoxInt32(-1)) == BoolResult.True)
    Assert(ToBoolean(word.BoxInt32(-2147483648)) == BoolResult.True)

    // Double form: +0, -0, NaNs are false; nonzero finite and +/-Inf are true.
    Assert(ToBoolean(word.Box(0.0)) == BoolResult.False)
    Assert(ToBoolean(word.Box(-0.0)) == BoolResult.False)
    Assert(ToBoolean(word.CanonicalNaN) == BoolResult.False)
    Assert(ToBoolean(word.CanonicalPosNaN) == BoolResult.False)
    Assert(ToBoolean(word.Box(0.5)) == BoolResult.True)
    Assert(ToBoolean(word.Box(-0.5)) == BoolResult.True)
    Assert(ToBoolean(word.Box(f64.FromBits(0x7FF0_0000_0000_0000))) == BoolResult.True)
    Assert(ToBoolean(word.Box(f64.FromBits(0xFFF0_0000_0000_0000))) == BoolResult.True)

    // Symbol is always True; Object, String, BigInt return ReadCell.
    if sym := word.EncodeSymbol(1) {
        Assert(ToBoolean(sym) == BoolResult.True)
    } else {
        Assert(false)
    }
    if o := word.EncodeObject(1) {
        Assert(ToBoolean(o) == BoolResult.ReadCell)
    } else {
        Assert(false)
    }
    if s := word.EncodeString(1) {
        Assert(ToBoolean(s) == BoolResult.ReadCell)
    } else {
        Assert(false)
    }
    if bi := word.EncodeBigInt(1) {
        Assert(ToBoolean(bi) == BoolResult.ReadCell)
    } else {
        Assert(false)
    }

    // Internal specials, sentinels, and corrupted words never panic.
    Assert(ToBoolean(word.Hole) == BoolResult.False)
    Assert(ToBoolean(word.Uninitialized) == BoolResult.False)
    Assert(ToBoolean(word.OptimizedOut) == BoolResult.False)
    Assert(ToBoolean(word.ArgumentsMarker) == BoolResult.False)
    Assert(ToBoolean(word.Exc) == BoolResult.False)
    Assert(ToBoolean(word.Term) == BoolResult.False)
    Assert(ToBoolean(0xFFFA_0000_0000_0008) == BoolResult.False)
    Assert(ToBoolean(0xFFF9_0001_0000_0001) == BoolResult.False)
    Assert(ToBoolean(0xFFFB_0001_0000_0001) == BoolResult.ReadCell)
    Assert(ToBoolean(0xFFFD_0001_0000_0001) == BoolResult.ReadCell)
}

test "value dual number representation (V8)" {
    // Integral in i32 range -> Int32, except -0.0 -> Double.
    w3 := FromNumber(3.0)
    Assert(word.IsInt32(w3) && word.UnboxInt32(w3) == 3)
    w0 := FromNumber(0.0)
    Assert(word.IsInt32(w0) && word.UnboxInt32(w0) == 0)
    Assert(!IsNegZero(w0))

    wn0 := FromNumber(-0.0)
    Assert(word.IsDouble(wn0) && IsNegZero(wn0))

    wmin := FromNumber(-2147483648.0)
    Assert(word.IsInt32(wmin) && word.UnboxInt32(wmin) == -2147483648)
    wmax := FromNumber(2147483647.0)
    Assert(word.IsInt32(wmax) && word.UnboxInt32(wmax) == 2147483647)

    // Out of i32 range, fractional near boundaries, infinities, or NaNs -> Double.
    wbig := FromNumber(2147483648.0)
    Assert(word.IsDouble(wbig) && NumberValue(wbig) == 2147483648.0)
    wsmall := FromNumber(-2147483649.0)
    Assert(word.IsDouble(wsmall) && NumberValue(wsmall) == -2147483649.0)
    wmax_frac := FromNumber(2147483647.5)
    Assert(word.IsDouble(wmax_frac) && NumberValue(wmax_frac) == 2147483647.5)
    wmin_frac := FromNumber(-2147483648.5)
    Assert(word.IsDouble(wmin_frac) && NumberValue(wmin_frac) == -2147483648.5)
    wfrac := FromNumber(1.5)
    Assert(word.IsDouble(wfrac) && NumberValue(wfrac) == 1.5)
    wpinf := FromNumber(f64.FromBits(0x7FF0_0000_0000_0000))
    wninf := FromNumber(f64.FromBits(0xFFF0_0000_0000_0000))
    Assert(word.IsDouble(wpinf) && word.IsDouble(wninf))
    Assert(!NumberEqual(wpinf, wninf) && NumberEqual(wpinf, wpinf))
    Assert(SameNumberValue(wninf, wninf) && !SameNumberValue(wpinf, wninf))
    wnan := FromNumber(f64.FromBits(0x7FF8_0000_0000_0001))
    Assert(wnan == word.CanonicalNaN)
    wsnan := FromNumber(f64.FromBits(0xFFF3_0000_0000_0042))
    Assert(wsnan == word.CanonicalNaN)

    // Cross-form equality: Int32(3) vs Double(3.0), +0 vs -0, NaN vs NaN.
    d3 := word.Box(3.0)
    Assert(NumberEqual(w3, d3))
    Assert(SameNumberValue(w3, d3))
    Assert(SameNumberValueZero(w3, d3))

    d0 := word.Box(0.0)
    Assert(NumberEqual(w0, d0) && SameNumberValue(w0, d0) && SameNumberValueZero(w0, d0))
    Assert(NumberEqual(w0, wn0))
    Assert(!SameNumberValue(w0, wn0))
    Assert(!SameNumberValue(wn0, w0))
    Assert(SameNumberValueZero(w0, wn0))
    Assert(SameNumberValue(wn0, wn0))

    Assert(!NumberEqual(wnan, word.CanonicalPosNaN))
    Assert(SameNumberValue(wnan, word.CanonicalPosNaN))
    Assert(SameNumberValueZero(wnan, word.CanonicalPosNaN))

    // Corrupted number-tagged word reads as NaN double.
    corrupt := NumberValue(0xFFF9_0001_0000_0001)
    Assert(corrupt != corrupt)
}
