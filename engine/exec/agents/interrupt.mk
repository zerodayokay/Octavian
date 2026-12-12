// Why: agent interrupt polling needs fixed priority bit assignments, idle/job deferral rules, and one shared poll entry point.
// What: interrupt bit constants (InterruptTermBit..InterruptStepBit, InterruptAllBits), StressPokeCount, FlagSoftFired, PollSite, Disposition, Dispose, and HandleAtPoll.
// How: Dispose prioritizes TERM above all other bits and defers SOFT, STEP, or C-frame-blocked bits via Agent.Defer; HandleAtPoll executes the engine's Sync path over trusted.Agent views.

import exec_rt = runtime
import oct_base.sync
import oct_heap.cx
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word

// The interrupt bits of the poke record's `interrupt` word and interrupt-handling decisions.
// Poke, take, and `Defer` live in `oct_heap.trusted` (`AgentGate.Poke`, `Agent.Take`, `Agent.Defer`),
// generic over `oct_base.sync.Sync` so both deterministic protocol tests and the engine's `EngineSync`
// execute the same protocol.

/// Bit 0 of `cx.interrupt`, priority 1: end the agent (triggers teardown).
export const InterruptTermBit: u32 = trusted.TermInterruptMask

/// Bit 1, priority 2: the public collector's handshake.
export const InterruptGcBit: u32 = 1 << 1

/// Bit 2, priority 3: a collection at this safepoint (the cluster's memory-pressure path).
export const InterruptMemoryBit: u32 = 1 << 2

/// Bit 3, priority 4: run the queued host interrupt callbacks.
export const InterruptHostBit: u32 = 1 << 3

/// Bit 4, priority 5: a debugger pause.
export const InterruptDebugBit: u32 = 1 << 4

/// Bit 5, priority 6: the soft deadline's catchable `RangeError`, once per agent.
export const InterruptSoftBit: u32 = 1 << 5

/// Bit 6, priority 7: record a profiler sample.
export const InterruptSampleBit: u32 = 1 << 6

/// Bit 7, priority 8: yield the carrier at the next poll.
export const InterruptYieldBit: u32 = 1 << 7

/// Bit 8, priority 9: the debugger's step.
export const InterruptStepBit: u32 = 1 << 8

/// The number of interrupt bits assigned; bit `i` has priority `i + 1`, so ascending bit order is priority order.
export const InterruptBitCount: int = trusted.PokeCountBits

/// Every assigned interrupt bit; bits outside this mask are ignored and dropped on take.
export const InterruptAllBits: u32 = (InterruptStepBit << 1) - 1

/// Stress bit in `cx.stress`: enables interrupt raise/handle counting across runtime pokes.
export const StressPokeCount: u32 = 1 << 4

/// Where interrupt handling runs: the event loop's turn or its return from `park`, or a poll inside a job.
export enum PollSite {
    /// The event loop, with no job running.
    Idle
    /// A poll inside a running job.
    Job
}

/// What one take decides: whether `TERM` ends the handling, the bits to act on in priority order,
/// and the bits `Defer` writes back.
export struct Disposition {
    /// `TERM` was taken: every other bit is dropped and teardown begins at this poll.
    export term: bool
    /// Bits to act on now, handled in ascending bit order.
    export act: u32
    /// Bits written back by `Defer` for a later poll.
    export deferred: u32
}

/// Decides what a take of `bits` does at `site`. When `c_frame_live` is true (an active native C frame),
/// `YIELD` and `DEBUG` wait for the first poll after it returns.
export Dispose(bits: u32, site: PollSite, c_frame_live: bool): Disposition {
    known := bits & InterruptAllBits
    // TERM is handled first and ends the handling: the bits after it are dropped and never deferred.
    if (known & InterruptTermBit) != 0 {
        return Disposition(term: true, act: InterruptTermBit, deferred: 0)
    }
    var act := known
    var deferred: u32 = 0
    if site == PollSite.Idle {
        // SOFT waits for a job to throw into and STEP for a step to complete; YIELD is dropped, since the agent
        // is about to park.
        deferred = known & (InterruptSoftBit | InterruptStepBit)
        act &= ~(deferred | InterruptYieldBit)
    } else {
        // STEP is handled and re-armed until the step completes.
        deferred = known & InterruptStepBit
        if c_frame_live {
            held := known & (InterruptYieldBit | InterruptDebugBit)
            deferred |= held
            act &= ~held
        }
    }
    return Disposition(term: false, act: act, deferred: deferred)
}

/// Bit 4 of `cx.flags`: set once `SOFT` throws a catchable `RangeError` on this agent.
export const FlagSoftFired: u32 = 1 << 4

/// The interrupt handler Ray's and the builtins' polls reach through `trusted.InterruptHooks`, installed at cluster
/// creation. Works through the agent's views: takes on the poke record (counted when stress counting is on);
/// `TERM` sets the agent's sticky terminate bit in its tail; `GC`/`MEMORY` set `collect_due = 1`; `SOFT` throws a
/// catchable `RangeError` once per agent; `YIELD` yields through the agent's own `yield` hook.
/// Returns `word.Term` to end the job, `word.Exc` with `cx.pending` set on `SOFT`, else `word.Undefined`.
export HandleAtPoll(ctx: uint, views: trusted.Agent): word.Value {
    _ = ctx
    var a := views
    var s := sync.EngineSync.New()
    // OCT: no live C frame reaches this poll directly yet, so YIELD and DEBUG are not held here.
    d := Dispose(a.Take(mut s), PollSite.Job, false)
    if d.term || a.Tail().Terminated() || (a.Cx().flags & cx.FlagIntegrity) != 0 {
        a.TailMut().MarkTerminated()
        return word.Term
    }
    if (d.act & (InterruptGcBit | InterruptMemoryBit)) != 0 {
        // Wake next loop back-edge / call safepoint immediately for public or memory-pressure GC.
        a.CxMut().collect_due = 1
    }
    if (d.act & InterruptYieldBit) != 0 && !a.TailMut().Yield() {
        // Fallback for an agent whose loop installed no yield hook: use the task's own Io.
        DefaultYieldHook(0)
    }
    if d.deferred != 0 {
        _ = a.Defer(mut s, d.deferred)
    }
    // SOFT throws a catchable RangeError once per agent at a poll.
    if (d.act & InterruptSoftBit) != 0 && (a.Cx().flags & FlagSoftFired) == 0 {
        a.CxMut().flags = a.Cx().flags | FlagSoftFired
        var h := roots.Heap.Of(mut a)
        return exec_rt.ThrowRangeError(mut h, "soft deadline passed")
    }
    return word.Undefined
}
