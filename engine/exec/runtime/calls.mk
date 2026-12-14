// Why: Ray, native builtins, and host functions share a uniform VM-stack frame layout
// and dispatch table for invocation, argument access, and runtime scope frames.
// What: FrameLoop, StepFn, RunEnvFn, RayEntry, NativeFn, NativeTable, RegisterNatives,
// ArgCount, Arg, ThisArg, NewTargetArg, and CalleeArg.
// How: RegisterNatives installs native-kind entries plus the trailing scope-frame entry,
// and argument accessors read directly from the callee frame's fixed header and arg cells.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

/// A frame loop (`ray.FrameLoop`): generated dispatch arms, or fallback-only arms.
/// A frame-loop arm must leave with `NeedsEnv` before a hook runs generated code.
export type FrameLoop = fn(mut roots.Heap, mut stack.VmStack, u64, []u8, []u8, u32, mut u32): word.Value

/// `ray.Step`'s signature (03 4.1.1; env_exit.mk): runs frames with the frame loop (the first argument) from the frame
/// at the seventh argument, `base` (the sixth) or one above it, at bytecode offset `pc` (the eighth), forwarding the
/// agent's `InterruptHooks` (the fifth) to `rt.PollSlow` on entry polls, first raising the ninth when it is a sentinel,
/// until `base` returns or is popped (its value or a sentinel), or until an op needs the environment (the Fallback
/// word, the tenth naming where).
export type StepFn = fn(FrameLoop, mut roots.Heap, mut stack.VmStack, &trusted.CodeTable, &trusted.InterruptHooks, u64, u64, u32, word.Value, mut EnvExit): word.Value

/// Env-powered `$pnone` Ray entry (`ray.RunInEnv`): runs frames from `base` at `pc` with live inline
/// GlobalCell/Property/Array ICs and inline Ray-to-Ray calls/returns without exiting to `NeedsEnv()`.
export type RunEnvFn = fn(mut Env, u64, u32, ?mut RayFrameCache): word.Value

/// Ray's entry, the one way the runtime runs a Lumen frame: `ScriptEvaluation`'s script
/// body, and `Call` and `Construct` reaching a Ray-kind function entry, through `RunIn` (drive.mk), which performs the
/// ops Ray leaves to the environment. Ray sits above this module, so `octavian` fills `Env.ray` with `ray.Step` and the
/// cluster's frame loop, so a nested call runs with the shape the script runs with (a checking bin's included); a
/// test fills it with its own.
export struct RayEntry {
    export step: StepFn
    export frame: FrameLoop
    export run_env: ?RunEnvFn
}

/// A builtin's or host function's Mk implementation, called by kind: the environment,
/// then the base of its args-only frame, whose cells hold the callee, `new_target`, `this` and the arguments (CT1),
/// which it reads with ArgCount, Arg, ThisArg, NewTargetArg and CalleeArg. It returns its value word, or EXC or TERM
/// with `cx.pending` set (CT9.1). The frame is the arguments' storage, so the call context needs no loan beside
/// `mut Env`, and the collector scans it; a builtin that calls back into script pushes above it.
export type NativeFn = fn(mut Env, u64): word.Value

/// The cluster's native functions: function entries `base` to `base + fns.Len() - 1` are of the native kind,
/// entry `base + i` calling `fns[i]`, and entry `scope_fn`, the one after them, is the runtime scope frame's
/// temps.mk's ReserveTop). Made once per cluster by RegisterNatives, before any realm is installed.
export plain view struct NativeTable {
    base: u32
    scope_fn: u32
    fns: []NativeFn
    /// Optional non-allocating next steps supplied by the builtin installer.
    export iterator_step: ?IteratorStepFn
}

/// The Mk function of function entry `fn_index`, or none when it is not one of the table's.
export NativeTable.Lookup(&self, fn_index: u32): ?NativeFn {
    i := fn_index -% self.base
    if Cast[int](i) < self.fns.Len() && fn_index >= self.base {
        return some(self.fns[Cast[int](i)])
    }
    if fn_index == self.scope_fn {
        return some(ScopeNative)
    }
    return none
}

/// The Mk function of native function entry `fn_index` (excluding `scope_fn`), or none when out of range.
export NativeTable.LookupDirect(&self, fn_index: u32): ?NativeFn {
    i := fn_index -% self.base
    if fn_index >= self.base && Cast[int](i) < self.fns.Len() {
        return some(self.fns[Cast[int](i)])
    }
    return none
}

/// The function index of native function `i` of the table (`fns[i]`), which a builtin function object names.
export NativeTable.Index(&self, i: u32): u32 {
    return self.base +% i
}

/// The native ordinal `i` of function entry `fn_index` (`Index(i) == fn_index`), or none when it is not one of the
/// table's natives.
export NativeTable.OrdinalOf(&self, fn_index: u32): ?u32 {
    i := fn_index -% self.base
    if fn_index >= self.base && Cast[int](i) < self.fns.Len() {
        return some(i)
    }
    return none
}

/// The function index of the runtime scope frame's entry: a frame naming it is no call of a function, so a
/// stack-trace or debugger walker skips it.
export NativeTable.ScopeIndex(&self): u32 {
    return self.scope_fn
}

/// Writes one native-kind function entry per element of `fns` into the cluster's code table `ct` at consecutive
/// indexes, with address zero, then the runtime scope frame's entry after them, so every
/// native's index is the same as without it, and returns the table naming them. Called once per cluster at its
/// creation, before anything else allocates entries; a table that hands out indexes that are not consecutive (a
/// creation that does not hold that rule) fails with RangeError.
export RegisterNatives(ct: mut trusted.CodeTable, fns: []NativeFn): vm.Error!NativeTable from fns {
    base := try ct.AllocNativeFunction()
    n := Trunc[u32](Cast[u64](fns.Len()))
    // `base` is native 0's entry, or the scope entry's when there is no native.
    for i in 1..n +% 1 {
        idx := try ct.AllocNativeFunction()
        if idx != base +% i {
            fail vm.RangeError
        }
    }
    return NativeTable(base: base, scope_fn: base +% n, fns: fns, iterator_step: none)
}

// The runtime scope frame's Mk function: no function object names its entry, so a call of it is an
// internal error, never a panic (G1).
ScopeNative(env: mut Env, fp: u64): word.Value {
    _ = fp
    return InternalIn(env)
}

/// The argument count of the native frame at `fp` (CT1 cell 3).
export ArgCount(env: &Env, fp: u64): u32 {
    return Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
}

/// Argument `i` of the native frame at `fp`, `undefined` past its argument count (ECMA-262's missing arguments).
export Arg(env: &Env, fp: u64, i: u32): word.Value {
    if i >= ArgCount(env, fp) {
        return word.Undefined
    }
    return env.vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i))
}

/// The `this` value of the native frame at `fp` (CT1 cell 7; `undefined` in a [[Construct]]).
export ThisArg(env: &Env, fp: u64): word.Value {
    return env.vs.ReadFrameCell(fp, stack.CellThis)
}

/// The `new_target` of the native frame at `fp` (CT1 cell 6): `undefined` in a [[Call]].
export NewTargetArg(env: &Env, fp: u64): word.Value {
    return env.vs.ReadFrameCell(fp, stack.CellNewTarget)
}

/// The function object being called in the native frame at `fp` (CT1 cell 5).
export CalleeArg(env: &Env, fp: u64): word.Value {
    return env.vs.ReadFrameCell(fp, stack.CellCallee)
}
