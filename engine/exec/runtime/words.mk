// Why: value-only interpreter fallbacks that cannot access Env still need ECMA-262
// ToNumber conversion for primitive non-string, non-BigInt, non-Symbol words.
// What: WordToNumber.
// How: decodes Number, undefined, null, and Boolean value words directly without
// allocating or invoking user script, returning none for all other types.

import oct_heap.word
import oct_object.value
import stdmath = std.math

// ECMA-262 7.1.4 ToNumber (sec-tonumber)
// Steps 1 and 3 to 5 only: none for a String, Symbol, BigInt or Object, whose conversion needs a cell or script.
/// The Number of a Number, undefined, null or a Boolean word, read from the word alone; none for any other.
export WordToNumber(w: word.Value): ?f64 {
    // 1. If argument is a Number, return argument.
    if word.IsNumber(w) {
        return some(value.NumberValue(w))
    }
    // 3. If argument is undefined, return NaN.
    if word.IsUndefined(w) {
        return some(stdmath.Nan)
    }
    // 4. If argument is either null or false, return +0. 5. If argument is true, return 1.
    if word.IsNull(w) || w == word.False {
        return some(0.0)
    }
    if w == word.True {
        return some(1.0)
    }
    return none
}
