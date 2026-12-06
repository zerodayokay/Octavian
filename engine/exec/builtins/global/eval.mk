// Why: Implement the ECMAScript indirect `%eval%` global function (ECMA-262 19.2.1).
// What: `EvalNative`.
// How: Forwards argument 0 to `runtime.PerformEval` with `strict = false` and `direct = false`; direct `eval` is dispatched from the interpreter call site.

import oct_heap.word
import runtime

/// The native of %eval%: 1. Return ? PerformEval(x, false, false).
export EvalNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.PerformEval(env, runtime.Arg(&*env, fp, 0), false, false)
}
