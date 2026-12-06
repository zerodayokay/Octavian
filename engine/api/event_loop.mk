// Why: hosts integrating external event loops need microtask hooks, AsyncContext propagation, and pre-entry hook lifetimes.
// What: HostEventLoopHooks, EnterHooks, NoEnterHooks, Cluster.EnterWithHooks, and Inside.{SetHostEventLoopHooks, DrainMicrotasks, HasPendingMicrotasks, PendingMicrotaskCount, WakeEventLoop, SnapshotAsyncContext, EnterAsyncContext, LeaveAsyncContext}.
// How: passes EnterHooks before Cluster.Enter so dyn.SharedRef host handles outlive Inside without borrow conflicts.

import oct_exec.runtime
import oct_heap.trusted
import oct_object.realm
import std.dyn

/// Re-exported host event-loop and AsyncContext hook table.
export type HostEventLoopHooks = runtime.HostEventLoopHooks

/// Pre-entry embedder hook bundle passed to `Cluster.EnterWithHooks` so `dyn.SharedRef`-backed
/// event-loop, module/CSP, promise-rejection, and external-buffer host handles strictly outlive `Inside`
/// without `E0608` flow conflicts.
export plain view struct EnterHooks {
    export event_loop: ?runtime.HostEventLoopHooks
    export module_hooks: ?runtime.HostModuleHooks
    export promise_rejection: ?realm.PromiseRejectionHooks
    export buffer_host: ?dyn.SharedRef
}

/// Empty `EnterHooks` bundle.
export const NoEnterHooks: EnterHooks = EnterHooks(
    event_loop: none,
    module_hooks: none,
    promise_rejection: none,
    buffer_host: none,
)

/// Enters the cluster's agent with pre-installed `EnterHooks` (event loop, module loader, CSP, promise rejection tracker),
/// ensuring all `dyn.SharedRef` host loans strictly outlive `Inside` cleanly.
export Cluster.EnterWithHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    seed: ?u64,
    hooks: EnterHooks into a,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    return try self.EnterWithBlockAndHooks(e, a, SecretOf(seed), none, hooks, mut blk, ctx, body)
}

/// Installs or clears `HostEventLoopHooks` on an entered agent.
export Inside.SetHostEventLoopHooks(mut self, hooks: ?runtime.HostEventLoopHooks into self) {
    self.env.host_event_loop = hooks
}

/// Explicit microtask checkpoint (`Inside.DrainMicrotasks`): drains all pending microtasks (preserving
/// snapshotted `AsyncContext` tokens across reactions and honoring any host `drain_microtasks` hook) and polls
/// external `ArrayBuffer` finalizers.
export Inside.DrainMicrotasks(mut self): EvalError!void {
    try runtime.DrainJobs(mut self.env)
    _ = self.PollBufferFinalizers()
}

/// Returns `true` when at least one microtask is waiting in the agent's job queue.
export Inside.HasPendingMicrotasks(&self): bool {
    return self.env.jobs.HasPendingJobs()
}

/// Returns the number of microtasks waiting in the agent's job queue.
export Inside.PendingMicrotaskCount(&self): u64 {
    return self.env.jobs.PendingJobCount()
}

/// Explicitly signals the installed `HostEventLoopHooks.wake` callback (no-op if unset).
export Inside.WakeEventLoop(&self) {
    if hel := self.env.host_event_loop {
        hel.Wake()
    }
}

/// Captures the current host `AsyncContext` snapshot token (`0` when no hook is installed).
export Inside.SnapshotAsyncContext(&self): u64 {
    if hel := self.env.host_event_loop {
        return hel.SnapshotAsyncContext()
    }
    return 0
}

/// Enters `token` on the host `AsyncContext` stack and returns the prior token (`0` when unset).
export Inside.EnterAsyncContext(&self, token: u64): u64 {
    if hel := self.env.host_event_loop {
        return hel.EnterAsyncContext(token)
    }
    return 0
}

/// Restores `prior_token` on the host `AsyncContext` stack (no-op when unset).
export Inside.LeaveAsyncContext(&self, prior_token: u64) {
    if hel := self.env.host_event_loop {
        hel.LeaveAsyncContext(prior_token)
    }
}
