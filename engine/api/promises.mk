// Why: host embedders need moving-GC-safe handles to create, inspect, resolve, or reject JS Promises and track unhandled rejections.
// What: HostPromiseRejectionFn, PromiseRejectionHooks, NoPromiseRejectionHooks, RejectionOpReject, RejectionOpHandle, PromiseState, PromiseHandle, and Inside.{NewPromise, PromiseValue, ResolvePromise, RejectPromise, ReleasePromise, PromiseState, PromiseResult, SetPromiseRejectionTracker}.
// How: pins promise/resolve/reject words with generation-tagged slots in env.jobs and stores host tracker state via dyn.SharedRef.

import oct_exec.runtime
import oct_heap.word
import oct_object.realm
import std.dyn

/// Re-exported promise rejection callback signature (`ECMA-262 27.5.1.9`, zero-unsafe `dyn.SharedRef` host state).
export type HostPromiseRejectionFn = realm.HostPromiseRejectionFn

/// Re-exported promise rejection hook bundle.
export type PromiseRejectionHooks = realm.PromiseRejectionHooks

/// Empty `PromiseRejectionHooks`.
export const NoPromiseRejectionHooks: PromiseRejectionHooks = realm.NoPromiseRejectionHooks

/// Operation code: promise rejected without a handler (`"reject"`).
export const RejectionOpReject: u8 = realm.RejectionOpReject

/// Operation code: handler attached to a previously unhandled rejected promise (`"handle"`).
export const RejectionOpHandle: u8 = realm.RejectionOpHandle

/// Observable ECMAScript `[[PromiseState]]` of a Promise object.
export enum PromiseState {
    Pending
    Fulfilled
    Rejected
}

/// Linear moving-GC-safe handle to a host-created Promise and its `(resolve, reject)` settling functions.
/// Linear ownership prevents double-release/leak in safe Mk; each underlying pin carries a 32-bit generation tag
/// `(gen << 32) | idx` so recycled slots cannot be corrupted across FFI / C-ABI boundaries.
export linear struct PromiseHandle {
    promise_pin: u64
    resolve_pin: u64
    reject_pin: u64
    logical_id: u64
}

/// Returns the generation-tagged raw pin handles `(promise, resolve, reject)` for C-ABI/diagnostic inspection.
export PromiseHandle.RawHandles(&self): (promise: u64, resolve: u64, reject: u64) {
    return (promise: self.promise_pin, resolve: self.resolve_pin, reject: self.reject_pin)
}

/// Returns the deterministic replay logical ID associated with this `PromiseHandle`.
export PromiseHandle.LogicalId(&self): u64 {
    return self.logical_id
}

// Pins temp slot `slot` into `env.jobs` and returns its generation-tagged non-GC pin handle.
PinPromiseTempSlot(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?u64 {
    return runtime.PinJobRootGen(env, t.Load(&*env.vs, slot))
}

/// Creates a new pending JS Promise and returns a linear moving-GC-safe `PromiseHandle` holding `(promise, resolve, reject)`.
export Inside.NewPromise(mut self): EvalError!PromiseHandle {
    lid := self.env.jobs.NextPromiseLogicalId()
    return try self.NewPromiseWithId(lid)
}

/// Creates a new pending JS Promise tagged with explicit deterministic replay `logical_id`.
export Inside.NewPromiseWithId(mut self, logical_id: u64): EvalError!PromiseHandle {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, runtime.PromiseConstructorOf(&self.env))
    res := runtime.NewPromiseCapability(mut self.env, &t, 0, true)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    p_pin := PinPromiseTempSlot(mut self.env, &t, 0) else { fail OutOfMemory }
    r_pin := PinPromiseTempSlot(mut self.env, &t, 1) else {
        _ = runtime.UnpinJobRootGen(mut self.env, p_pin)
        fail OutOfMemory
    }
    j_pin := PinPromiseTempSlot(mut self.env, &t, 2) else {
        _ = runtime.UnpinJobRootGen(mut self.env, p_pin)
        _ = runtime.UnpinJobRootGen(mut self.env, r_pin)
        fail OutOfMemory
    }
    return PromiseHandle(promise_pin: p_pin, resolve_pin: r_pin, reject_pin: j_pin, logical_id: logical_id)
}

/// Returns the live JS Promise object `word.Value` for `h` (always up-to-date across moving GC).
export Inside.PromiseValue(&self, h: &PromiseHandle): word.Value {
    return runtime.GetPinnedJobRootGen(&self.env, h.promise_pin)
}

/// Resolves `h` with `val` (enqueuing reaction jobs, waking `HostEventLoopHooks`, and invoking replay hooks if installed).
export Inside.ResolvePromise(mut self, h: &PromiseHandle, val: word.Value): EvalError!void {
    try self.SettlePromiseWithReplay(h.resolve_pin, val, h.logical_id, false)
}

/// Resolves `h` with `val` using an explicit replay `logical_id` override.
export Inside.ResolvePromiseWithId(mut self, h: &PromiseHandle, logical_id: u64, val: word.Value): EvalError!void {
    try self.SettlePromiseWithReplay(h.resolve_pin, val, logical_id, false)
}

/// Rejects `h` with `reason` (invoking `HostPromiseRejectionTracker` if unhandled, waking `HostEventLoopHooks`, and invoking replay hooks if installed).
export Inside.RejectPromise(mut self, h: &PromiseHandle, reason: word.Value): EvalError!void {
    try self.SettlePromiseWithReplay(h.reject_pin, reason, h.logical_id, true)
}

/// Rejects `h` with `reason` using an explicit replay `logical_id` override.
export Inside.RejectPromiseWithId(mut self, h: &PromiseHandle, logical_id: u64, reason: word.Value): EvalError!void {
    try self.SettlePromiseWithReplay(h.reject_pin, reason, logical_id, true)
}

/// Consumes `h` and releases its generation-tagged pinned root slots.
export Inside.ReleasePromise(mut self, h: PromiseHandle) {
    PromiseHandle(promise_pin, resolve_pin, reject_pin, logical_id: _) := h
    _ = runtime.UnpinJobRootGen(mut self.env, promise_pin)
    _ = runtime.UnpinJobRootGen(mut self.env, resolve_pin)
    _ = runtime.UnpinJobRootGen(mut self.env, reject_pin)
}

/// Returns the `PromiseState` of `val`, or `none` if `val` is not a Promise object.
export Inside.PromiseState(mut self, val: word.Value): ?PromiseState {
    t := runtime.ReserveTopWith(mut self.env, &[val]) else { return none }
    defer runtime.Release(mut self.env, t)
    if !runtime.IsPromise(mut self.env, t.Load(&*self.env.vs, 0)) {
        return none
    }
    st := runtime.PromiseStateOf(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)))
    if st == runtime.PromisePending {
        return some(PromiseState.Pending)
    }
    if st == runtime.PromiseFulfilled {
        return some(PromiseState.Fulfilled)
    }
    return some(PromiseState.Rejected)
}

/// Returns the settled `[[PromiseResult]]` of `val` (`word.Undefined` when pending or not a Promise).
export Inside.PromiseResult(mut self, val: word.Value): word.Value {
    t := runtime.ReserveTopWith(mut self.env, &[val]) else { return word.Undefined }
    defer runtime.Release(mut self.env, t)
    if !runtime.IsPromise(mut self.env, t.Load(&*self.env.vs, 0)) {
        return word.Undefined
    }
    return runtime.PromiseResultOf(mut self.env, word.RefIndex(t.Load(&*self.env.vs, 0)))
}

/// Installs a `HostPromiseRejectionTracker` callback with safe `dyn.SharedRef` host state.
export Inside.SetPromiseRejectionTracker(
    mut self,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    track: ?HostPromiseRejectionFn,
) {
    self.env.realm.SetPromiseRejectionHookWithHost(host, ctx, track)
}
