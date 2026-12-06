// Why: Root module of the `BigInt` builtin family providing the workspace layer witness and core BigInt cell constructors.
// What: `Layer`, `NewBigIntWord`, `ZeroBigInt`, `OneBigInt`, `FromInt64`, `FromUint64`.
// How: Wraps `oct_object.bigint` allocation and maps `BigIntError` values to JS `RangeError` or out-of-memory exceptions.

import builtins
import oct_heap.word
import oct_object.bigint
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}

/// The empty limb slice representing zero.
const ZeroLimbs: [0]u64 = []

/// Maps an `oct_object.bigint` error to the corresponding JS exception (`RangeError` or OOM).
BigIntErrorIn(env: mut runtime.Env, err: bigint.BigIntError): word.Value {
    return match err {
        bigint.BigIntTooBig { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum BigInt size exceeded") }
        bigint.BigIntDivideByZero { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Division by zero") }
        _ { runtime.InternalIn(env) }
    }
}

/// Allocates a BigInt cell of sign `negative` and magnitude `mag`, returning its value word or a sentinel.
export NewBigIntWord(env: mut runtime.Env, negative: bool, mag: []u64): word.Value {
    idx := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), negative, mag) else err {
        return BigIntErrorIn(env, err)
    }
    return word.EncodeBigInt(idx) else { runtime.InternalIn(env) }
}

/// The BigInt value word for `0n`.
export ZeroBigInt(env: mut runtime.Env): word.Value {
    return NewBigIntWord(env, false, ZeroLimbs[..])
}

/// The BigInt value word for `1n`.
export OneBigInt(env: mut runtime.Env): word.Value {
    one: [1]u64 = [1]
    return NewBigIntWord(env, false, one[..])
}

/// The BigInt value word for signed 64-bit integer `n`.
export FromInt64(env: mut runtime.Env, n: i64): word.Value {
    if n == 0 {
        return ZeroBigInt(env)
    }
    if n < 0 {
        mag: [1]u64 = [0 -% Trunc[u64](n)]
        return NewBigIntWord(env, true, mag[..])
    }
    mag: [1]u64 = [Trunc[u64](n)]
    return NewBigIntWord(env, false, mag[..])
}

/// The BigInt value word for unsigned 64-bit integer `n`.
export FromUint64(env: mut runtime.Env, n: u64): word.Value {
    if n == 0 {
        return ZeroBigInt(env)
    }
    mag: [1]u64 = [n]
    return NewBigIntWord(env, false, mag[..])
}
