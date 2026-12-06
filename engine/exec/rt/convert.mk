// Why: Provides value-form `Rt` conversion helpers (`ToPrimitive`, `ToBoolean`) for Spectrum cases.
// What: `Rt.ToPrimitive` and `Rt.ToBoolean`.
// How: Resolves primitive `ToBoolean` cases on the value word alone and exits via `NeedsEnv()` for cells/objects (`[[IsHTMLDDA]]`) or fails internally on `ToPrimitive` without `Env`.

import oct_heap.roots
import oct_heap.word
import oct_object.value
import runtime

// OCT: value-form stubs return an internal error when an input requires heap cells or script execution.

/// ToPrimitive of `input`, an Object (its caller's guard proved it) as its cage index (Ray cage-index form;
/// with no preferred type: runtime.ToPrimitive calls the object's methods, which needs the
/// environment, so this is an internal error until the value form reaches it.
// ECMA-262 7.1.1 ToPrimitive (sec-toprimitive)
export Rt.ToPrimitive(h: mut roots.Heap, input: u32): word.Value {
    _ = input
    // 1. If input is an Object: a-d. GetMethod, Call and OrdinaryToPrimitive run script (runtime.ToPrimitive).
    return runtime.InternalError(mut *h)
}

/// ToBoolean of `argument`: primitives decided by word alone; Strings (empty check), BigInts (`0n` check),
/// and Objects (`[[IsHTMLDDA]]` check) exit to the environment (`runtime.ToBoolean`).
// ECMA-262 7.1.2 ToBoolean (sec-toboolean)
export Rt.ToBoolean(h: mut roots.Heap, argument: word.Value): word.Value {
    _ = h
    return match value.ToBoolean(argument) {
        // 1. A Boolean is itself; 2. undefined, null, the zeros and NaN are false; 4. a Symbol is true.
        value.BoolResult.True { word.True }
        value.BoolResult.False { word.False }
        value.BoolResult.ReadCell { NeedsEnv() }
    }
}
