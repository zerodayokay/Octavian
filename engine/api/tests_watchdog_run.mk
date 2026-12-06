// Why: the engine watchdog loop must run on its carrier, respond to signals, and stop cleanly when Engine exits.
// What: test verifying watchdog tick progression before/after Signal and clean stop on Run exit.
// How: polls WatchdogScope.Ticks inside a bounded timeout from an octavian.Run body.

import std.atomic
import oct_exec.agents.watchdog
import oct_platform.native

// What the body saw of the watchdog's loop: the turns counted before and after its Signal, and whether it was active.
struct WatchdogSeen {
    active: atomic.Atomic[u32]
    first: atomic.Atomic[u64]
    after_signal: atomic.Atomic[u64]
}

// Yields until the watchdog has counted more than `past` turns, or 10 s passed (the test then fails on the count,
// never hangs); returns the count.
TurnsPast(io: Io, wd: &watchdog.WatchdogScope, past: u64): u64 {
    until := native.MonotonicNowNs() + 10_000_000_000
    for wd.Ticks() <= past && native.MonotonicNowNs() < until {
        io.Yield() else {}
    }
    return wd.Ticks()
}

BodySignalsWatchdog(e: mut Engine, sc: &Scope, st: &WatchdogSeen into sc) {
    _ = sc
    io := e.Io()
    wd := e.Watchdog()
    first := TurnsPast(io, wd, 0)
    // release; pairs with the test's acquire loads after Run returns.
    st.first.Store(first, atomic.Release)
    st.active.Store(if wd.IsActive() { 1 } else { 0 }, atomic.Release)
    // With nothing watched the loop parks with no timeout (16.2's idle rule): only the wake gives it another turn.
    wd.Signal()
    st.after_signal.Store(TurnsPast(io, wd, first), atomic.Release)
}

test "octavian.Run runs the watchdog's loop on its carrier: a turn at start, one per wake, and RequestStop ends it (16.2)" (sys: &System) {
    st := WatchdogSeen(active: atomic.Atomic[u32].New(0), first: atomic.Atomic[u64].New(0), after_signal: atomic.Atomic[u64].New(0))
    Run[&WatchdogSeen](sys.arena, sys.io, Options.Default(), &st, BodySignalsWatchdog) else {
        Assert(false)
        return
    }
    // Run returned, so the stop woke the park and the loop left (a lost wake would hang here).
    Assert(st.active.Load(atomic.Acquire) == 1)
    first := st.first.Load(atomic.Acquire)
    Assert(first >= 1)
    Assert(st.after_signal.Load(atomic.Acquire) > first)
}
