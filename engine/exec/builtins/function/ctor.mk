// Why: Implements the `Function(...)` dynamic constructor native over `runtime.CreateDynamicFunction`.
// What: `FunctionNative`.
// How: Passes parameter slices from a stack buffer (up to `MaxStackArgs`) or a call-scoped scratch sub-arena (`env.scratch.Sub()`) directly into `runtime.CreateDynamicFunction`, treating the final argument as the body.

import oct_heap.word
import runtime

/// The native of Function: the frame's last argument is the body, the others the parameters (unbounded via `env.scratch`).
export FunctionNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let C be the active function object. 2. If bodyArg is not present, set bodyArg to the empty String.
    argc := runtime.ArgCount(&*env, fp)
    if argc == 0 {
        no_params: [0]word.Value = []
        // 3. Return ? CreateDynamicFunction(C, NewTarget, normal, parameterArgs, bodyArg).
        return runtime.CreateDynamicFunction(env, runtime.CalleeArg(&*env, fp), runtime.NewTargetArg(&*env, fp), no_params[..], word.EncodeStringUnchecked(env.names.empty))
    }
    n := Cast[int](argc)
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        CopyArgs(&*env, fp, 0, mut buf[0..n])
        return runtime.CreateDynamicFunction(env, runtime.CalleeArg(&*env, fp), runtime.NewTargetArg(&*env, fp), buf[0..n - 1], runtime.Arg(&*env, fp, argc - 1))
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n - 1) else {
        return runtime.InternalIn(env)
    }
    CopyArgs(&*env, fp, 0, mut list[..])
    return runtime.CreateDynamicFunction(env, runtime.CalleeArg(&*env, fp), runtime.NewTargetArg(&*env, fp), list[..], runtime.Arg(&*env, fp, argc - 1))
}
