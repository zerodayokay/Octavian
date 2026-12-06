// Why: embedders and profilers need start/stop/query controls for nursery allocation sampling.
// What: AllocTrackingReport, StartAllocTrackingOnNursery*, StopAllocTrackingOnNursery, GetAllocTrackingStats, IsAllocTrackingEnabled, StartAllocTracking*, StopAllocTracking, and AllocTrackingStats.
// How: wraps Halo nursery sampling counters and optional sample callbacks behind a safe Env/Nursery API.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo

/// Summary report returned when stopping HW4 allocation tracking.
export struct AllocTrackingReport {
    /// True iff allocation tracking was active prior to stopping.
    export was_enabled: bool
    /// Cumulative HW4 sampling counters (`samples`, `sampled_bytes`, `total_bytes`, `slow_hits`).
    export stats: halo.AllocSamplingStats
}

/// Enables HW4 allocation sampling on `nursery` with `mean_interval` bytes.
/// Returns `false` if `mean_interval == 0`.
export StartAllocTrackingOnNursery(
    nursery: mut halo.Nursery,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
    mean_interval: u64,
    ctx: uint,
    on_sample: ?halo.AllocSampleFn,
    on_stack: ?halo.AllocSampleStackFn,
): bool {
    return nursery.EnableSampling(c, mut *agent_cx, mean_interval, ctx, on_sample, on_stack)
}

/// Enables HW4 allocation sampling on `nursery` with an explicit PRNG `seed`.
export StartAllocTrackingOnNurseryWithSeed(
    nursery: mut halo.Nursery,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
    mean_interval: u64,
    seed: u64,
    ctx: uint,
    on_sample: ?halo.AllocSampleFn,
    on_stack: ?halo.AllocSampleStackFn,
): bool {
    return nursery.EnableSamplingWithSeed(c, mut *agent_cx, mean_interval, seed, ctx, on_sample, on_stack)
}

/// Disables HW4 allocation sampling on `nursery` and returns the final `AllocTrackingReport`.
export StopAllocTrackingOnNursery(
    nursery: mut halo.Nursery,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
): AllocTrackingReport {
    was := nursery.SamplingEnabled()
    stats := nursery.SamplingStats()
    nursery.DisableSampling(c, mut *agent_cx)
    return AllocTrackingReport(was_enabled: was, stats: stats)
}

/// Returns cumulative HW4 allocation sampling counters from `nursery` without stopping tracking.
export GetAllocTrackingStats(nursery: &halo.Nursery): halo.AllocSamplingStats {
    return nursery.SamplingStats()
}

/// True iff HW4 allocation tracking is currently enabled on `nursery`.
export IsAllocTrackingEnabled(nursery: &halo.Nursery): bool {
    return nursery.SamplingEnabled()
}

/// Enables HW4 allocation tracking on `env`'s agent nursery.
export StartAllocTracking(env: mut runtime.Env, mean_interval: u64): bool {
    return env.s.nursery.EnableSampling(env.s.c, mut *env.s.agent_cx, mean_interval, 0, none, none)
}

/// Enables HW4 allocation tracking on `env`'s agent nursery with custom sample/stack callbacks.
export StartAllocTrackingWithHooks(
    env: mut runtime.Env,
    mean_interval: u64,
    seed: u64,
    ctx: uint,
    on_sample: ?halo.AllocSampleFn,
    on_stack: ?halo.AllocSampleStackFn,
): bool {
    return env.s.nursery.EnableSamplingWithSeed(env.s.c, mut *env.s.agent_cx, mean_interval, seed, ctx, on_sample, on_stack)
}

/// Disables HW4 allocation tracking on `env`'s agent nursery and returns cumulative statistics.
export StopAllocTracking(env: mut runtime.Env): AllocTrackingReport {
    return StopAllocTrackingOnNursery(mut *env.s.nursery, env.s.c, mut *env.s.agent_cx)
}

/// Reads cumulative HW4 allocation tracking counters from `env`'s agent nursery.
export AllocTrackingStats(env: &runtime.Env): halo.AllocSamplingStats {
    return env.s.nursery.SamplingStats()
}
