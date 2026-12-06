// Why: oct_exec.agents must remain Io-free while still letting agent loops yield, park with deadlines, read monotonic time, and dispatch blocking host calls.
// What: SchedulerHooks (with Default), CooperativeYieldIfNeeded, WaitAtomicEq, and default task-Io hook adapters.
// How: stores plain function pointers plus an opaque ctx word on each agent record; default hooks fetch the current task's Io via std.runtime.TaskIo() and read MonotonicNowNs directly.

import oct_platform.native
import std.atomic
import std.time
import stdrt = std.runtime

/// Io-free scheduler hooks carried on each agent record.
/// Embedders (or a test harness) fill these callbacks; `oct_exec.agents` holds no `Io`.
export struct SchedulerHooks {
    /// Opaque plain context word passed as the first argument to every hook.
    export ctx: uint
    /// Cooperative carrier yield hook (`Io.Yield`).
    export yield_fn: fn(uint): void
    /// Parks on the agent's `Waker` inside a `CancelAfter(deadline)` scope.
    export park_fn: fn(uint, &stdrt.Waker, ?u64): ParkResult
    /// Returns the monotonic clock in nanoseconds without an `Io` (`oct_platform.native.MonotonicNowNs`).
    export now_fn: fn(uint): u64
    /// Starts a child task running `runtime.Blocking` for a blocking host function.
    export run_blocking_fn: fn(uint, uint): bool
}

// Default yield hook reaching the task's Io via runtime.TaskIo().
DefaultYieldHook(ctx: uint) {
    _ = ctx
    if io := stdrt.TaskIo() {
        _ = stdrt.YieldIfNeeded(io) else {}
        _ = io.Yield() else {}
    }
}

/// Cooperative yield at long-running non-forced poll sites using `std.runtime.YieldIfNeeded`.
export CooperativeYieldIfNeeded() {
    if io := stdrt.TaskIo() {
        _ = stdrt.YieldIfNeeded(io) else {}
    }
}

// Default park hook waiting on `waker` with optional absolute monotonic deadline in nanoseconds.
DefaultParkHook(ctx: uint, waker: &stdrt.Waker, deadline_ns: ?u64): ParkResult {
    _ = ctx
    io := stdrt.TaskIo() else {
        return ParkResult.Cancelled
    }
    if dl := deadline_ns {
        now := native.MonotonicNowNs()
        if dl <= now {
            return ParkResult.TimedOut
        }
        diff := dl -% now
        max_i64: u64 = 0x7FFF_FFFF_FFFF_FFFF
        dur_ns: i64 = if diff > max_i64 { Trunc[i64](max_i64) } else { Trunc[i64](diff) }
        scope s := io.Scope() {
            s.CancelAfter(time.Nanos(dur_ns))
            waker.Wait(io) else {
                if s.Expired() {
                    return ParkResult.TimedOut
                }
                return ParkResult.Cancelled
            }
        }
        return ParkResult.Woken
    }
    waker.Wait(io) else {
        return ParkResult.Cancelled
    }
    return ParkResult.Woken
}

// Default monotonic clock hook reading `oct_platform.native.MonotonicNowNs()` without an Io.
DefaultNowHook(ctx: uint): u64 {
    _ = ctx
    return native.MonotonicNowNs()
}

// Default `run_blocking` fallback until an embedder wires `runtime.Blocking` child tasks.
DefaultRunBlockingHook(ctx: uint, req: uint): bool {
    _ = ctx
    _ = req
    return false
}

/// Waits until `a` changes from `expected` using the current task's `Io`, returning `false` if cancelled/no `Io`.
export WaitAtomicEq(a: &atomic.Atomic[u32], expected: u32): bool {
    io := stdrt.TaskIo() else {
        return false
    }
    a.Wait(io, expected) else {
        return false
    }
    return true
}

/// Returns default SchedulerHooks using `runtime.TaskIo()` (Probe F2) and `native.MonotonicNowNs()`.
export SchedulerHooks.Default(): SchedulerHooks {
    return SchedulerHooks(
        ctx: 0,
        yield_fn: DefaultYieldHook,
        park_fn: DefaultParkHook,
        now_fn: DefaultNowHook,
        run_blocking_fn: DefaultRunBlockingHook,
    )
}
