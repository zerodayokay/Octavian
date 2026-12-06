// Why: the cluster watchdog needs a lock-free shared control scope to monitor agent deadlines and wake on earlier arming or shutdown.
// What: Layer and WatchdogScope (New, Enter, Tick, Leave, IsActive, Ticks, RequestStop, Signal, ShouldStop, Waker, StopWord, Turn, Run).
// How: coordinates with hosts and agents solely through atomic state/tick/stop words and a Waker, parking until the earliest remaining deadline or indefinitely when idle.

import agents
import std.atomic
import stdrt = std.runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + agents.Layer()
}

/// The watchdog's shared state: its loop, `Run`,
/// runs on a dedicated carrier (or the host's Io when simulated); hosts and agents reach it
/// only through these atomics and its wake.
export view struct WatchdogScope {
    /// True when the engine runs under a simulated Io (no dedicated carrier acquired).
    export simulated: bool
    wd_active: atomic.Atomic[u32]
    // The scan epoch: one per turn, counting the watchdog's wakes.
    wd_ticks: atomic.Atomic[u64]
    wd_stop: atomic.Atomic[u32]
    // The watchdog's wake event: signalled for an earlier deadline and for stop.
    wd_wake: stdrt.Waker
}

/// Creates an initial WatchdogScope state for an engine.
export WatchdogScope.New(simulated: bool): WatchdogScope {
    return WatchdogScope(
        simulated: simulated,
        wd_active: atomic.Atomic[u32].New(0),
        wd_ticks: atomic.Atomic[u64].New(0),
        wd_stop: atomic.Atomic[u32].New(0),
        wd_wake: stdrt.Waker.New(),
    )
}

/// Marks the watchdog empty scope as entered.
export WatchdogScope.Enter(&self) {
    // release; pairs with IsActive's acquire load.
    self.wd_active.Store(1, atomic.Release)
}

/// Records one watchdog heartbeat tick.
export WatchdogScope.Tick(&self) {
    // acq_rel; pairs with Ticks's acquire load.
    _ = self.wd_ticks.FetchAdd(1, atomic.AcqRel)
}

/// Marks the watchdog empty scope as closed.
export WatchdogScope.Leave(&self) {
    // release; pairs with IsActive's acquire load.
    self.wd_active.Store(0, atomic.Release)
}

/// Returns true while the watchdog scope is active on its carrier.
export WatchdogScope.IsActive(&self): bool {
    // acquire; pairs with Enter and Leave's release stores.
    return self.wd_active.Load(atomic.Acquire) != 0
}

/// Returns the number of heartbeat ticks observed by this watchdog scope.
export WatchdogScope.Ticks(&self): u64 {
    // acquire; pairs with Tick's acq_rel fetch-add.
    return self.wd_ticks.Load(atomic.Acquire)
}

/// Requests shutdown of the watchdog scope and wakes any waiter on StopWord.
export WatchdogScope.RequestStop(&self) {
    // release; pairs with ShouldStop's acquire load and Atomic.Wait in octavian.
    self.wd_stop.Store(1, atomic.Release)
    self.wd_stop.Wake(true)
    self.wd_wake.Wake()
}

/// Wakes the watchdog for a new turn: a host or agent that armed a deadline earlier than its next wake calls it, as
/// an agent's move to `running` into an empty running set will (16.2). Safe from any task or foreign thread (F1).
export WatchdogScope.Signal(&self) {
    self.wd_wake.Wake()
}

/// Returns true once shutdown of the watchdog scope has been requested.
export WatchdogScope.ShouldStop(&self): bool {
    // acquire; pairs with RequestStop's release store.
    return self.wd_stop.Load(atomic.Acquire) != 0
}

/// Returns a shared borrow of the watchdog's `Waker` so the caller's watchdog loop can park until the next deadline.
export WatchdogScope.Waker(&self): &stdrt.Waker from self {
    return &self.wd_wake
}

/// Returns a shared borrow of the 4-byte atomic stop word for Io-bearing callers to wait on.
export WatchdogScope.StopWord(&self): &atomic.Atomic[u32] from self {
    return &self.wd_stop
}

/// One turn of the watchdog at `now_ns` over `watched`: fires each agent's passed
/// deadlines (`TERM` for a hard one, `SOFT` for a soft one, with the park's wake), counts the
/// scan epoch, and returns its next wake, the earliest deadline still armed, or none for no timeout.
/// Scans `watched` linearly per turn.
export WatchdogScope.Turn(&self, watched: []agents.InboxSender, now_ns: u64): ?u64 {
    var next: ?u64 = none
    for i in 0..watched.Len() {
        next = agents.EarlierNs(next, watched[i].FireDeadlines(now_ns))
    }
    self.Tick()
    return next
}

/// The watchdog's loop on its carrier until `RequestStop`:
/// each turn (`Turn`), then a park on its wake until the next deadline, through `hooks`' clock and park (keeping
/// `Io` out of `oct_exec.agents`). With nothing armed the park has no timeout, so an idle process gets no periodic
/// wake.
export WatchdogScope.Run(&self, watched: []agents.InboxSender, hooks: &agents.SchedulerHooks) {
    self.Enter()
    for !self.ShouldStop() {
        next := self.Turn(watched, hooks.now_fn(hooks.ctx))
        // A cancelled park (its task's scope ends, or no Io) ends the loop rather than spinning without a wait.
        if hooks.park_fn(hooks.ctx, &self.wd_wake, next) == agents.ParkResult.Cancelled {
            break
        }
    }
    self.Leave()
}
