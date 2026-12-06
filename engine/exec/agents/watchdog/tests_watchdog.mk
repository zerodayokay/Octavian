// Why: WatchdogScope lifecycle transitions, soft/hard deadline firing, and hard-deadline termination of spinning jobs must work deterministically.
// What: helpers (WatchedId, WatchedBlock, CountedViews, SpinJob, WatchdogTask) and 3 tests covering WatchdogScope state, Turn, and Run.
// How: drives a watched AgentLoop with poke-count instrumentation enabled and checks exact SOFT/TERM counts and ExitReason.Deadline.

import agents
import oct_heap.trusted

test "watchdog empty scope state enters, ticks, stops, and leaves cleanly" {
    Assert(Layer() > 0)
    wd := WatchdogScope.New(false)
    Assert(!wd.simulated)
    Assert(!wd.IsActive())
    Assert(wd.Ticks() == 0)
    Assert(!wd.ShouldStop())
    wd.Enter()
    Assert(wd.IsActive())
    wd.Tick()
    Assert(wd.Ticks() == 1)
    wd.RequestStop()
    Assert(wd.ShouldStop())
    wd.Leave()
    Assert(!wd.IsActive())
}

// The watched agent: slot 0's first generation, as `WatchedBlock` claims it.
WatchedId(): agents.AgentId {
    return agents.NewAgentId(1, 0, agents.MakeSignifier(1, 0))
}

// Claims `slot` for the watched agent and makes its block on this task (K5, K6).
WatchedBlock(slot: &agents.AgentSlot): trusted.AgentBlock from slot {
    // INVARIANT TEST-SLOT: a fresh slot's first claim succeeds unless the page cannot be committed.
    return trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
}

// The block's views with `poke-count` enabled.
CountedViews(blk: mut trusted.AgentBlock): trusted.Agent from blk {
    var ag := blk.Split()
    ag.CxMut().stress = agents.StressPokeCount
    return ag
}

// The interrupt bits' indexes in poke-count's tables (16.1).
const TermIndex: int = 0
const SoftIndex: int = 5

test "watchdog turn: each passed deadline fires once, SOFT then TERM, and the next wake is the earliest armed (16.2, 16.3)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := agents.AgentSlot.New()
    var blk := WatchedBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try agents.AgentInbox.New(sys.heap, agents.DefaultQueueLimit)
    defer inbox.Close()
    rec := agents.NewAgentRecordWithOptions(WatchedId(), true, true, agents.SchedulerHooks.Default())
    ag := CountedViews(mut blk)
    counts := ag.Counts()
    var loop := agents.AgentLoop.New(&a, rec, ag, &slot, &inbox)
    sender := inbox.Sender(WatchedId(), &slot)
    watched := [sender]
    wd := WatchdogScope.New(true)

    // Idle: nothing armed, so no timeout (16.2's rule: no periodic wake).
    Assert(wd.Turn(watched[..], 10).IsNone())
    Assert(watched[0].ArmDeadlines(200, 100))
    Assert(wd.Turn(watched[..], 50).Must() == 100)
    Assert(counts.RaisedOf(SoftIndex) == 0)
    // The soft deadline raises SOFT once (A43), the hard one TERM, and nothing is left to wake for.
    Assert(wd.Turn(watched[..], 100).Must() == 200)
    Assert(counts.RaisedOf(SoftIndex) == 1 && counts.RaisedOf(TermIndex) == 0)
    Assert(wd.Turn(watched[..], 150).Must() == 200)
    Assert(counts.RaisedOf(SoftIndex) == 1)
    Assert(wd.Turn(watched[..], 200).IsNone())
    Assert(counts.RaisedOf(TermIndex) == 1)
    Assert(wd.Turn(watched[..], 300).IsNone())
    Assert(counts.RaisedOf(SoftIndex) == 1 && counts.RaisedOf(TermIndex) == 1)
    Assert(wd.Ticks() == 6)
    // A host's re-arm is the next wake.
    Assert(watched[0].ArmDeadlines(0, 400))
    Assert(wd.Turn(watched[..], 300).Must() == 400)
    // The agent's poll takes TERM first and ends it; every bit raised is handled once (CT11.7's counts).
    Assert(loop.Poll() == agents.JobStatus.Term)
    Assert(counts.HandledOf(TermIndex) == 1 && counts.HandledOf(SoftIndex) == 1)
    // An ended agent's slot refuses the watchdog: nothing fires and nothing is armed.
    slot.CloseUsers()
    Assert(wd.Turn(watched[..], 500).IsNone() && counts.RaisedOf(SoftIndex) == 1)
    Assert(!watched[0].ArmDeadlines(600, 0))
}

// A job that polls as Ray's call-free loop does and ignores what it takes but TERM: the soft error's `catch` that
// loops forever (A43). Yields every 256 polls, so the watchdog's task gets a shared carrier in the test (the
// dedicated carrier is `octavian`'s, A44).
SpinJob(loop: mut agents.AgentLoop, arg: u64): agents.JobStatus {
    _ = arg
    var spins: u64 = 0
    for spins < 20_000_000_000 {
        if loop.Poll() == agents.JobStatus.Term {
            return agents.JobStatus.Term
        }
        spins += 1
        if (spins & 255) == 0 {
            loop.YieldTurn()
        }
    }
    loop.rec.user_data = 0xBAD
    return agents.JobStatus.Continue
}

// The watchdog's task in the test: its loop over the one watched agent until the test stops it.
WatchdogTask(wd: &WatchdogScope, sender: agents.InboxSender, hooks: agents.SchedulerHooks) {
    watched := [sender]
    wd.Run(watched[..], &hooks)
}

test "watchdog: a spinning job that swallows SOFT is still ended at the hard deadline, once each (A43, CT11.5, CT11.7)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := agents.AgentSlot.New()
    var blk := WatchedBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try agents.AgentInbox.New(sys.heap, agents.DefaultQueueLimit)
    defer inbox.Close()
    hooks := agents.SchedulerHooks.Default()
    rec := agents.NewAgentRecordWithOptions(WatchedId(), true, true, hooks)
    ag := CountedViews(mut blk)
    counts := ag.Counts()
    var loop := agents.AgentLoop.New(&a, rec, ag, &slot, &inbox)
    try loop.EnqueueTask(SpinJob, 0)
    sender := inbox.Sender(WatchedId(), &slot)
    wd := WatchdogScope.New(false)
    // A 10 ms soft and a 50 ms hard deadline (A44's), from the watchdog's clock.
    start := hooks.now_fn(hooks.ctx)
    hard := start + 50_000_000
    Assert(sender.ArmDeadlines(hard, start + 10_000_000))

    var exit := agents.ExitRecord(reason: agents.ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    var end: u64 = 0
    scope sc := sys.io.Scope() {
        sc.go WatchdogTask(&wd, sender, hooks)
        exit = loop.Run()
        end = hooks.now_fn(hooks.ctx)
        wd.RequestStop()
    }
    Assert(!wd.IsActive() && wd.Ticks() >= 1)
    // The watchdog noted the hard deadline before its TERM, so the agent ends with Deadline, not Terminated (16.3).
    Assert(exit.reason == agents.ExitReason.Deadline && loop.rec.user_data == 0)
    // Ended at the hard deadline, not before it, and not a second late (the tick's bound is A44's measurement).
    Assert(end >= hard && end - hard < 1_000_000_000)
    Assert(counts.RaisedOf(SoftIndex) == 1 && counts.HandledOf(SoftIndex) == 1)
    Assert(counts.RaisedOf(TermIndex) == 1 && counts.HandledOf(TermIndex) == 1)
}
