// Why: the runtime must enqueue Promise jobs and notify unhandled rejections without
// hardcoding host event-loop policy inside oct_exec.
// What: RejectionOp, PromiseHost, PromiseHost.Default, PromiseHost.Enqueue, and
// PromiseHost.Track.
// How: pairs an opaque context word with function pointers installed by the host and
// provides default queue-only fallback behavior for standalone environments.

import oct_heap.word

/// HostPromiseRejectionTracker's operation (ECMA-262 27.5.1.9): `reject` when a promise is rejected with no handler,
/// `handle` when a handler is added to a promise that was rejected with none.
export enum RejectionOp {
    Reject
    Handle
}

/// The promise hooks (06 6.1). `enqueue(ctx, env, job)` submits one job record through `EnqueueJob`, which records
/// it as a collector root on the agent's FIFO. `track(ctx, env, promise, op)` reports a rejection or handling
/// (27.5.1.9). A hook that keeps its argument alive across a script call roots it before that call.
export struct PromiseHost {
    export ctx: uint
    export enqueue: fn(uint, mut Env, word.Value): OutOfMemory!void
    export track: fn(uint, mut Env, word.Value, RejectionOp): void
}

// HostEnqueuePromiseJob's default (06 6.1: "the agent's microtask queue").
DefaultEnqueue(ctx: uint, env: mut Env, job: word.Value): OutOfMemory!void {
    _ = ctx
    try EnqueueJob(env, job)
}

// HostPromiseRejectionTracker's default in the runtime: it tracks nothing. The shell's default (record unhandled
// rejections and print them at the end of the job, 06 6.1) is octavian's, filled by AP1a.
DefaultTrack(ctx: uint, env: mut Env, promise: word.Value, op: RejectionOp) {
    _ = ctx
    _ = env
    _ = promise
    _ = op
}

/// The hooks an environment without a host gets: jobs go on the agent's microtask queue, rejections are not tracked.
export PromiseHost.Default(): PromiseHost {
    return PromiseHost(ctx: 0, enqueue: DefaultEnqueue, track: DefaultTrack)
}

/// HostEnqueuePromiseJob(job, realm) (ECMA-262 9.5.5) onto the agent's queue. The job record carries its handler.
export PromiseHost.Enqueue(&self, env: mut Env, job: word.Value): OutOfMemory!void {
    try self.enqueue(self.ctx, env, job)
}

/// HostPromiseRejectionTracker(promise, operation) (ECMA-262 27.5.1.9).
export PromiseHost.Track(&self, env: mut Env, promise: word.Value, op: RejectionOp) {
    self.track(self.ctx, env, promise, op)
}
