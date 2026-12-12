// Why: background watchdogs, GC handshakes, termination requests, and debugger stepping
// interrupt running agents through a shared atomic poke record.
// What: Interrupt*Bit constants, DebugInterruptDisposition, DisposeDebugInterrupts,
// ArmStepInterrupt, ArmDebugPause, ClearStepInterrupt, HasStepInterrupt,
// HandleDebugInterrupts, TermPending, and RaiseTermForTest.
// How: resolves pending bits in fixed priority order, defers debug/yield bits under live
// C frames, keeps STEP armed while stepping, and verifies Cx/AgentPoke pairing.

import oct_base.sync
import oct_heap.cx
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word

/// Bit 0 of `cx.interrupt`, priority 1: end the agent (teardown).
export const InterruptTermBit: u32 = trusted.TermInterruptMask

/// Bit 1, priority 2: the public collector's handshake.
export const InterruptGcBit: u32 = 1 << 1

/// Bit 2, priority 3: a collection at this safepoint (the cluster's memory-pressure path).
export const InterruptMemoryBit: u32 = 1 << 2

/// Bit 3, priority 4: run the queued host interrupt callbacks.
export const InterruptHostBit: u32 = 1 << 3

/// Bit 4, priority 5: a debugger pause.
export const InterruptDebugBit: u32 = 1 << 4

/// Bit 5, priority 6: the soft deadline's catchable `RangeError`, once per agent (A43).
export const InterruptSoftBit: u32 = 1 << 5

/// Bit 6, priority 7: record a profiler sample.
export const InterruptSampleBit: u32 = 1 << 6

/// Bit 7, priority 8: yield the carrier at the next poll.
export const InterruptYieldBit: u32 = 1 << 7

/// Bit 8, priority 9: the debugger's step.
export const InterruptStepBit: u32 = 1 << 8

/// Every interrupt bit recognized by the runtime interrupt handler.
export const InterruptAllBits: u32 = (InterruptStepBit << 1) - 1

// TERM's bit in the interrupt word (`InterruptTermBit`).
const TermBit: u32 = InterruptTermBit

/// Decision produced by `DisposeDebugInterrupts`.
export struct DebugInterruptDisposition {
    /// True iff `TERM` was taken (priority 1): all lower-priority bits are dropped and never deferred.
    export term: bool
    /// Bits to act on at this poll, in priority order.
    export act: u32
    /// Bits re-armed via `Defer` for subsequent polls (includes `STEP` while stepping is active).
    export deferred: u32
}

/// Decides interrupt priority ordering and deferral for a job poll with `STEP` support.
/// `TERM` has priority 1 and drops every lower-priority bit (including `STEP`); `YIELD` and `DEBUG` are
/// deferred under a live C frame; `STEP` (priority 9) is re-armed while `step_active`.
export DisposeDebugInterrupts(bits: u32, c_frame_live: bool, step_active: bool): DebugInterruptDisposition {
    known := bits & InterruptAllBits
    // 1. TERM (priority 1) ends handling and drops every lower-priority bit (A42).
    if (known & InterruptTermBit) != 0 {
        return DebugInterruptDisposition(term: true, act: InterruptTermBit, deferred: 0)
    }
    var act := known
    var deferred: u32 = 0
    if c_frame_live {
        held := known & (InterruptYieldBit | InterruptDebugBit)
        deferred |= held
        act &= ~held
    }
    if step_active && (known & InterruptStepBit) != 0 {
        // STEP (priority 9) stays re-armed across polls until the active step completes.
        deferred |= InterruptStepBit
    }
    return DebugInterruptDisposition(term: false, act: act, deferred: deferred)
}

/// Arms `InterruptStepBit` (`1 << 8`) on the agent's poke record via `Defer`, forcing `native_limit`
/// to `PokedNativeLimit` as the watchdog does.
export ArmStepInterrupt(h: mut roots.Heap): bool {
    pk := h.AgentPoke()
    var views := trusted.LendAgent(h.CxMut(), pk) else {
        return false
    }
    var sy := sync.EngineSync.New()
    _ = views.Defer(mut sy, InterruptStepBit)
    return true
}

/// Arms `InterruptDebugBit | InterruptStepBit` on `env`'s agent poke record (`Debugger.pause`).
export ArmDebugPause(env: mut Env): bool {
    var views := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else {
        return false
    }
    var sy := sync.EngineSync.New()
    _ = views.Defer(mut sy, InterruptDebugBit | InterruptStepBit)
    return true
}

/// Clears `InterruptStepBit` once a step completes (or aborts), preserving any non-`STEP` pending bits
/// and restoring `native_limit = stack_limit` when no pending bit remains.
export ClearStepInterrupt(h: mut roots.Heap) {
    if !h.AgentPoke().Has(InterruptStepBit) {
        return
    }
    pk := h.AgentPoke()
    var views := trusted.LendAgent(h.CxMut(), pk) else {
        return
    }
    var sy := sync.EngineSync.New()
    taken := views.Take(mut sy)
    if (taken & InterruptTermBit) != 0 || views.Tail().Terminated() {
        views.TailMut().MarkTerminated()
        return
    }
    keep := (taken & InterruptAllBits) & ~InterruptStepBit
    if keep != 0 {
        _ = views.Defer(mut sy, keep)
    }
}

/// True iff `InterruptStepBit` (`1 << 8`) is currently armed on the agent's poke record.
export HasStepInterrupt(h: &roots.Heap): bool {
    return h.AgentPoke().Has(InterruptStepBit)
}

/// Handles pending agent interrupts at a Ray debug entry or loop poll,
/// acting in ascending priority order and keeping `InterruptStepBit` re-armed via `Defer` while
/// `agent.IsStepping()` is true. Returns `word.Term` on `TERM` / integrity failure, else `word.Undefined`.
export HandleDebugInterrupts(h: mut roots.Heap, agent: &AgentDebugState): word.Value {
    pk := h.AgentPoke()
    var views := trusted.LendAgent(h.CxMut(), pk) else {
        return word.Undefined
    }
    var sy := sync.EngineSync.New()
    taken := views.Take(mut sy)
    if (taken & InterruptTermBit) != 0 || views.Tail().Terminated() || (views.Cx().flags & cx.FlagIntegrity) != 0 {
        views.TailMut().MarkTerminated()
        return word.Term
    }
    stepping := agent.IsStepping()
    d := DisposeDebugInterrupts(taken, agent.InCFrame(), stepping)
    // Priority 2: GC handshake.
    if (d.act & InterruptGcBit) != 0 {
        views.CxMut().collect_due = 1
    }
    // Priority 8: YIELD (only when not deferred under a live C frame).
    if (d.act & InterruptYieldBit) != 0 {
        _ = views.TailMut().Yield()
    }
    // Priority 9: STEP stays re-armed across polls until the active step completes,
    // and all unhandled active interrupt bits (HOST/DEBUG/MEMORY/SOFT/SAMPLE) are preserved per A42b.
    preserve := d.act & ~(InterruptGcBit | InterruptYieldBit | InterruptStepBit)
    var rearm := d.deferred | preserve
    if stepping {
        rearm |= InterruptStepBit
    }
    if rearm != 0 {
        _ = views.Defer(mut sy, rearm)
    }
    return word.Undefined
}

/// True when `TERM` is pending on the environment's agent: the builtins' poll (13 1.4 BI3), one relaxed load, and the
/// pair's address compare only when the bit is set. An environment whose token is not its Cx's block's (a forged
/// pair: its Heaps are refused too) polls nothing.
export TermPending(env: &Env): bool {
    return env.pk.Has(TermBit) && env.pk.Pairs(&*env.s.agent_cx)
}

/// Test support (as `oct_object.string`'s fuzz.mk): raises `TERM` on the environment's own agent by CT11.7's poke
/// protocol, counted by `poke-count` (`trusted.AgentPoke.RaiseForTest`), so a test drives the builtins' poll; the
/// engine never calls it. A take is private to the agent's views (K3), so the bit stays raised for the test's life.
/// A forged pair raises nothing, as `TermPending` polls nothing.
export RaiseTermForTest(env: &Env) {
    if !env.pk.Pairs(&*env.s.agent_cx) {
        return
    }
    var sy := sync.EngineSync.New()
    _ = env.pk.RaiseForTest(mut sy, TermBit)
}
