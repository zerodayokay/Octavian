// Why: Restricted function properties share one throwing accessor per realm.
// What: ThrowTypeErrorNative.
// How: Raise TypeError without reading the receiver or arguments.

import oct_heap.word
import runtime

// ECMA-262 10.2.4.1 %ThrowTypeError% (sec-%throwtypeerror%)
/// %ThrowTypeError%: 1. Throw a TypeError exception.
export ThrowTypeErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'caller', 'callee', and 'arguments' properties may not be accessed")
}
