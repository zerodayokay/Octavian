// Why: JS truthiness and Number::equal / SameValue / SameValueZero operate directly on tagged 64-bit Values without heap access when possible.
// What: BoolResult, ToBoolean, FromNumber, NumberValue, IsNegZero, NumberEqual, SameNumberValue, SameNumberValueZero, and Layer.
// How: resolves primitives and specials immediately via ToBoolean (returning ReadCell only for non-null objects, strings, or BigInts), treats corrupted words safely without panicking, and handles Int32/Double duality.

import oct_heap.word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + word.Layer()
}

/// Three-way result of word-level ToBoolean.
export enum BoolResult {
    False
    True
    ReadCell
}

// ECMA-262 7.1.2 ToBoolean (sec-toboolean)
/// Word-level ToBoolean over special words and both number forms;
/// returns ReadCell for String, BigInt, Object, and corrupted reference words so
/// `Rt.ToBoolean` can inspect the cell (empty String, 0n, `[[IsHTMLDDA]]`).
export ToBoolean(w: word.Value): BoolResult {
    // 1. If argument is a Boolean, return argument.
    if word.IsBoolean(w) {
        if (w & 1) != 0 {
            return BoolResult.True
        }
        return BoolResult.False
    }
    // 2. If argument is one of undefined, null, +0F, -0F, NaN, 0Z, or the empty String, return false.
    if word.IsUndefinedOrNull(w) {
        return BoolResult.False
    }
    // 2 & 4 (Int32 form): +0 -> false; every nonzero Int32 -> true.
    if word.IsInt32(w) {
        if word.UnboxInt32(w) == 0 {
            return BoolResult.False
        }
        return BoolResult.True
    }
    // 2 & 4 (Double form): +0, -0, or NaN -> false; every other Double -> true.
    if word.IsDouble(w) {
        d := word.UnboxDouble(w)
        if d == 0.0 || d != d {
            return BoolResult.False
        }
        return BoolResult.True
    }
    // 4 (Symbol): a valid Symbol is neither in step 2 nor step 3, so return true without reading the cell.
    if word.IsSymbol(w) {
        return BoolResult.True
    }
    // 2, 3, 4 (String, BigInt, Object, and corrupted reference-tagged words):
    // caller reads the cell.
    if word.IsReference(w) {
        return BoolResult.ReadCell
    }
    // OCT: word outside ECMA-262 value rows (internal specials 4..7, sentinels, or
    // corrupted cage word with bits 47..32 set); return False without panicking.
    return BoolResult.False
}

/// Encodes a JavaScript number, preferring Int32 when d is an integer in i32 range
/// and not -0.0 (V8).
export FromNumber(d: f64): word.Value {
    if d >= -2147483648.0 && d <= 2147483647.0 {
        n := Cast[i32](d)
        if f64(n) == d && !(n == 0 && (d.Bits() >> 63) != 0) {
            return word.BoxInt32(n)
        }
    }
    return word.Box(d)
}

/// Reads the numeric f64 value of either number form; a non-Int32 word is read as
/// an f64 bit pattern (giving a NaN for corrupted number-tagged words).
export NumberValue(w: word.Value): f64 {
    if word.IsInt32(w) {
        return f64(word.UnboxInt32(w))
    }
    return word.UnboxDouble(w)
}

/// Returns true iff w is the Double representation of -0.0 (V8).
export IsNegZero(w: word.Value): bool {
    return w == 0x8000_0000_0000_0000
}

// ECMA-262 6.1.6.1.13 Number::equal (sec-numeric-types-number-equal)
/// Compares two numeric value words under ECMA-262 Number::equal semantics (V8).
export NumberEqual(a: word.Value, b: word.Value): bool {
    // 1-6. Unbox both forms to IEEE-754 f64; NaN != anything, +0 == -0.
    return NumberValue(a) == NumberValue(b)
}

// ECMA-262 6.1.6.1.14 Number::sameValue (sec-numeric-types-number-sameValue)
/// Compares two numeric value words under ECMA-262 Number::sameValue semantics (V8).
export SameNumberValue(a: word.Value, b: word.Value): bool {
    x := NumberValue(a)
    y := NumberValue(b)
    // 1. If x is NaN and y is NaN, return true.
    if x != x && y != y {
        return true
    }
    // 2-3. +0 and -0 are distinct.
    if x == 0.0 && y == 0.0 {
        return (x.Bits() >> 63) == (y.Bits() >> 63)
    }
    // 4-5. Same mathematical value.
    return x == y
}

// ECMA-262 6.1.6.1.15 Number::sameValueZero (sec-numeric-types-number-sameValueZero)
/// Compares two numeric value words under ECMA-262 Number::sameValueZero semantics (V8).
export SameNumberValueZero(a: word.Value, b: word.Value): bool {
    x := NumberValue(a)
    y := NumberValue(b)
    // 1. If x is NaN and y is NaN, return true.
    if x != x && y != y {
        return true
    }
    // 2-4. +0 and -0 are equal; same mathematical value.
    return x == y
}
