// Why: Defines the shared `runtime.Temps` slot layout and receiver/length prelude used across `Array.prototype` natives.
// What: `TmpO`, `TmpA`, `TmpV`, `TmpW`, `TmpCells`, `ThisObjLenIn`.
// How: Standardizes temporary slots (`O`, `A`, `V`, `W`) inside `runtime.WithTemps` reservations so values stay rooted across allocations and JS callbacks.

import oct_heap.word
import runtime

/// The temporaries most of 23.1.3's natives keep: O (ToObject(this value)), A (the result), and two values a step
/// carries (V, W).
export const TmpO: u64 = 0
/// A, the result.
export const TmpA: u64 = 1
/// V, a value a step carries.
export const TmpV: u64 = 2
/// W, a second value a step carries.
export const TmpW: u64 = 3
/// The count of these temporaries.
export const TmpCells: u64 = 4

/// Steps 1 and 2 of a 23.1.3 method on the frame at `fp`: "Let O be ? ToObject(this value). Let len be ?
/// LengthOfArrayLike(O)." O goes to TmpO of `t`; the length, or none with a sentinel pending.
export ThisObjLenIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): ?u64 {
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return none
    }
    t.Store(mut *env.vs, TmpO, o)
    return LengthOf(env, t.Load(&*env.vs, TmpO))
}
