// Why: interrupt bit priorities, Dispose idle/job/C-frame deferral rules, HandleAtPoll, and sticky TERM behavior must hold across event-loop and poll entrypoints.
// What: test helpers (TestBlock, TestViews, TestPoke, CountingJob, RayRouteTermJob, DropTermJob) and 18 tests covering Dispose, HandleInterrupts, Poll, HandleAtPoll, and sticky termination.
// How: pokes interrupt combinations onto AgentSlot/AgentLoop fixtures with poke-count instrumentation and verifies priority ordering, deferrals, and exit reasons.

import oct_base.sync
import oct_heap.trusted
import oct_heap.word
import oct_object.shape
import std.atomic
import std.time

// Interrupt bits, HandleInterrupts, Defer, and cross-thread poke behavior with `poke-count` instrumentation.

// The non-TERM bits of 16.1, in priority order.
const OtherBits: [8]u32 = [
    InterruptGcBit,
    InterruptMemoryBit,
    InterruptHostBit,
    InterruptDebugBit,
    InterruptSoftBit,
    InterruptSampleBit,
    InterruptYieldBit,
    InterruptStepBit,
]

// A distinct real limit, so the tests see `native_limit` restored rather than left at a default.
const TestStackLimit: u64 = 0x0000_7FFF_0000_1000

// The test agent's identity: slot 0's first generation, as `TestBlock` claims it.
const TestId: AgentId = AgentId(cluster: 1, slot: 0, signifier: 0x1_0000)

// Claims `slot` for the test agent and makes its block on this task (K5, K6).
TestBlock(slot: &AgentSlot): trusted.AgentBlock from slot {
    // INVARIANT TEST-SLOT: a fresh slot's first claim succeeds unless the page cannot be committed.
    return trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
}

// The block's views with the test's stack limit and `stress` bits set.
TestViews(blk: mut trusted.AgentBlock, stress: u32): trusted.Agent from blk {
    var ag := blk.Split()
    ag.SetStackLimit(TestStackLimit)
    ag.CxMut().stress = stress
    return ag
}

// Pokes the test agent through its slot's gate, as another task does.
TestPoke(slot: &AgentSlot, bits: u32): bool {
    var s := sync.EngineSync.New()
    return slot.Gate().Poke(mut s, TestId.signifier, bits)
}

test "agents interrupt: interrupt bits are 16.1's nine, in priority order, and poke-count takes a free stress bit" {
    Assert(InterruptTermBit == 1 && InterruptStepBit == 256)
    var all: u32 = InterruptTermBit
    for b in OtherBits {
        Assert((all & b) == 0)
        Assert(b > all)
        all |= b
    }
    Assert(all == InterruptAllBits)
    Assert((StressPokeCount & (StressAgentsA21 | StressAgentsA22 | shape.StressShapes)) == 0)
    // oct_checking.stress's two modes sit above oct_exec, so their bits (0 and 1) are spelled here.
    Assert((StressPokeCount & ((1 << 0) | (1 << 1))) == 0)
}

test "agents interrupt: Dispose: TERM with each other bit is handled alone and first, at both sites (A42)" {
    for b in OtherBits {
        for site in [PollSite.Idle, PollSite.Job] {
            d := Dispose(InterruptTermBit | b, site, false)
            Assert(d.term && d.act == InterruptTermBit && d.deferred == 0)
            dc := Dispose(InterruptTermBit | b, site, true)
            Assert(dc.term && dc.act == InterruptTermBit && dc.deferred == 0)
        }
    }
    all := Dispose(InterruptAllBits, PollSite.Job, true)
    Assert(all.term && all.act == InterruptTermBit && all.deferred == 0)
}

test "agents interrupt: Dispose: 12.3's idle rules and the job site's STEP and C-frame rules" {
    // Idle: SOFT and STEP are deferred, YIELD dropped, the rest acted on.
    idle := Dispose(InterruptAllBits & ~InterruptTermBit, PollSite.Idle, false)
    Assert(!idle.term)
    Assert(idle.deferred == (InterruptSoftBit | InterruptStepBit))
    Assert(idle.act == (InterruptGcBit | InterruptMemoryBit | InterruptHostBit | InterruptDebugBit | InterruptSampleBit))
    // Job: everything is acted on, and STEP is also re-armed.
    job := Dispose(InterruptAllBits & ~InterruptTermBit, PollSite.Job, false)
    Assert(job.act == (InterruptAllBits & ~InterruptTermBit))
    Assert(job.deferred == InterruptStepBit)
    // Job under a live C frame: YIELD and DEBUG wait for the first poll after it returns.
    held := Dispose(InterruptYieldBit | InterruptDebugBit | InterruptGcBit, PollSite.Job, true)
    Assert(held.act == InterruptGcBit)
    Assert(held.deferred == (InterruptYieldBit | InterruptDebugBit))
    // Bits outside 16.1 are dropped.
    junk := Dispose(0xFFFF_FE00, PollSite.Job, false)
    Assert(!junk.term && junk.act == 0 && junk.deferred == 0)
}

// --- A42 through the event loop ---

CountingJob(loop: mut AgentLoop, arg: u64): JobStatus {
    loop.rec.user_data +%= arg
    return JobStatus.Continue
}

// Pokes the job's own agent through its slot's gate, as another task does (CT11.7; the gate's one-step poke).
PokeSelf(loop: &AgentLoop, bits: u32) {
    var s := sync.EngineSync.New()
    // INVARIANT TEST-POKE: the agent's slot is open while its loop runs a job.
    Assert(loop.slot.Gate().Poke(mut s, loop.rec.id.signifier, bits))
}

test "agents interrupt: A42 idle: TERM set with each other bit ends the agent at the first poll, before any other bit" (sys: &System) {
    for b in OtherBits {
        var a := try Arena.New(sys.heap)
        defer a.Free()
        var slot := AgentSlot.New()
        var blk := TestBlock(&slot)
        defer {
            _ = blk.Free()
        }
        var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
        defer inbox.Close()
        var ag := TestViews(mut blk, StressPokeCount)
        Assert(TestPoke(&slot, InterruptTermBit | b))
        var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), ag, &slot, &inbox)
        try loop.EnqueueTask(CountingJob, 1)

        exit := loop.Run()
        Assert(exit.reason == ExitReason.Terminated && loop.Terminated())
        // Teardown began at the first poll: no task ran, no yield happened, YIELD and STEP were not deferred.
        Assert(loop.rec.poll_count == 1)
        Assert(exit.tasks_run == 0 && loop.rec.user_data == 0)
        Assert(loop.YieldCount() == 0)
        Assert(!loop.ag.Pending() && loop.ag.NativeLimit() == TestStackLimit)
        counts := loop.PokeCounts()
        Assert(counts.HandledOf(0) == 1)
        Assert(counts.Totals().handled == 2)
    }
}

test "agents interrupt: with nothing pending the event loop's polls take nothing" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var ag := TestViews(mut blk, 0)
    // `native_limit` differs from `stack_limit` with no bit pending, so any take (which restores the one from the
    // other) would show.
    ag.CxMut().stack_limit = TestStackLimit + 0x1000
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, SchedulerHooks.Default()), ag, &slot, &inbox)
    try loop.EnqueueTask(CountingJob, 1)

    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned && !loop.Terminated() && exit.tasks_run == 1)
    // Two turns' polls, before and after the task: neither took, so neither restored the limit.
    Assert(loop.rec.poll_count == 2)
    Assert(loop.ag.NativeLimit() == TestStackLimit)
}

// Raises TERM with the bit in `arg` on its own agent, then polls as Ray would: the poll must end the job.
TermWithBitJob(loop: mut AgentLoop, arg: u64): JobStatus {
    PokeSelf(&*loop, InterruptTermBit | Trunc[u32](arg))
    if loop.Poll() == JobStatus.Term {
        return JobStatus.Term
    }
    loop.rec.user_data = 0xBAD
    return JobStatus.Continue
}

test "agents interrupt: A42 job: a poll that takes TERM with each other bit returns Term and teardown begins there" (sys: &System) {
    for b in OtherBits {
        var a := try Arena.New(sys.heap)
        defer a.Free()
        var slot := AgentSlot.New()
        var blk := TestBlock(&slot)
        defer {
            _ = blk.Free()
        }
        var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
        defer inbox.Close()
        var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
        try loop.EnqueueTask(TermWithBitJob, u64(b))
        try loop.EnqueueTask(CountingJob, 1)
        try loop.EnqueueMicrotask(CountingJob, 10)

        exit := loop.Run()
        Assert(exit.reason == ExitReason.Terminated && loop.Terminated())
        Assert(loop.rec.user_data == 0)
        Assert(exit.tasks_run == 1 && exit.microtasks_run == 0)
        Assert(loop.YieldCount() == 0 && !loop.ag.Pending())
        // With `poke-count` off the job's take of TERM and the bit is not counted.
        t := loop.PokeCounts().Totals()
        Assert(t.raised == 0 && t.handled == 0)
    }
}

// --- each bit of 16.1 set by another task on an idle agent is handled (A22's check at L1) ---

// Waits up to five seconds for `bit` to be handled once more than `before`.
AwaitHandled(io: Io, counts: &trusted.PokeCounts, bit: int, before: u64): bool {
    for _ in 0..5000 {
        if counts.HandledOf(bit) > before {
            return true
        }
        _ = io.Sleep(time.Millis(1)) else {}
    }
    return false
}

IdlePokerTask(io: Io, sender: InboxSender, counts: &trusted.PokeCounts, failed: &atomic.Atomic[u32]) {
    _ = io.Sleep(time.Millis(5)) else {}
    for i in 0..8 {
        bit := i + 1
        before := counts.HandledOf(bit)
        // INVARIANT TEST-POKE: the slot stays live until this task sends TERM below.
        Assert(sender.PokeInterrupt(OtherBits[i]))
        if !AwaitHandled(io, counts, bit, before) {
            // release; read by the test after the scope joins
            failed.Store(1, atomic.Release)
        }
    }
    // INVARIANT TEST-POKE: the slot stays live until this TERM ends the agent.
    Assert(sender.PokeInterrupt(InterruptTermBit))
}

test "agents interrupt: each bit of 16.1 poked by another task on an idle keepAlive agent is handled; TERM ends it" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    sender := inbox.Sender(TestId, &slot)
    failed := atomic.Atomic[u32].New(0)
    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    var ag := TestViews(mut blk, StressPokeCount)
    counts := ag.Counts()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), ag, &slot, &inbox)
    scope sc := sys.io.Scope() {
        sc.go IdlePokerTask(sys.io, sender, counts, &failed)
        exit = loop.Run()
    }
    Assert(loop.Terminated())
    // YIELD on an idle agent is dropped, never a yield (12.3).
    Assert(loop.YieldCount() == 0)
    Assert(failed.Load(atomic.Acquire) == 0)
    Assert(exit.reason == ExitReason.Terminated && exit.tasks_run == 0)
    Assert(counts.HandledOf(0) == 1)
    for i in 0..InterruptBitCount {
        Assert(counts.RaisedOf(i) == counts.HandledOf(i))
    }
    // The bits idle can act on are handled once; SOFT and STEP are re-armed by Defer until TERM drops them.
    Assert(counts.HandledOf(1) == 1 && counts.HandledOf(2) == 1 && counts.HandledOf(3) == 1)
    Assert(counts.HandledOf(4) == 1 && counts.HandledOf(6) == 1 && counts.HandledOf(7) == 1)
    Assert(counts.HandledOf(5) >= 1 && counts.HandledOf(8) >= 1)
}

// --- poke-count with a job polling as Ray's call-free loop does while another task pokes ---

struct SpinState {
    pokes: u32
    stopped: atomic.Atomic[u32]
}

SpinUntilTermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    var spins: u64 = 0
    for spins < 2_000_000_000 {
        if loop.Poll() == JobStatus.Term {
            return JobStatus.Term
        }
        spins += 1
        if (spins & 255) == 0 {
            loop.YieldTurn()
        }
    }
    loop.rec.user_data = 0xBAD
    return JobStatus.Continue
}

JobPokerTask(io: Io, sender: InboxSender, st: &SpinState) {
    _ = io.Sleep(time.Millis(2)) else {}
    for i in 0..st.pokes {
        // INVARIANT TEST-POKE: the slot stays live until this task sends TERM below.
        Assert(sender.PokeInterrupt(OtherBits[Cast[int](i % 8)]))
        if (i & 7) == 0 {
            _ = io.Yield() else {}
        }
    }
    // INVARIANT TEST-POKE: the slot stays live until this TERM ends the agent.
    Assert(sender.PokeInterrupt(InterruptTermBit))
    // release; read by the test after the scope joins
    st.stopped.Store(1, atomic.Release)
}

test "agents interrupt: poke-count: a job's polls handle every bit another task raises, and the counts match" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, StressPokeCount), &slot, &inbox)
    try loop.EnqueueTask(SpinUntilTermJob, 0)
    sender := inbox.Sender(TestId, &slot)
    st := SpinState(pokes: 4000, stopped: atomic.Atomic[u32].New(0))

    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go JobPokerTask(sys.io, sender, &st)
        exit = loop.Run()
    }
    Assert(st.stopped.Load(atomic.Acquire) == 1)
    Assert(exit.reason == ExitReason.Terminated && loop.Terminated() && loop.rec.user_data == 0)
    // The TERM poke's all-ones store may land after the take that took its bit (CT11.7: or, take, then the store), so
    // `native_limit` may be left poked with nothing pending: CT11.7's spurious slow path, whose take takes nothing
    // and restores it.
    var s := sync.EngineSync.New()
    Assert(!loop.ag.Pending() && loop.ag.Take(mut s) == 0 && loop.ag.NativeLimit() == TestStackLimit)
    counts := blk.Counts()
    t := counts.Totals()
    Assert(t.raised == t.handled)
    for i in 0..InterruptBitCount {
        Assert(counts.RaisedOf(i) == counts.HandledOf(i))
    }
    Assert(counts.RaisedOf(0) == 1 && counts.HandledOf(0) == 1)
    // STEP was re-armed at each job poll that took it and was still pending when TERM dropped it.
    Assert(counts.HandledOf(8) >= 1)
}

// --- the hooks block's interrupt slot, as Ray's poll reaches it ---

test "agents interrupt: the hooks block's interrupt slot runs HandleAtPoll: TERM first, STEP re-armed, native_limit restored" {
    var hb := trusted.NewHooksBlock()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := TestViews(mut blk, StressPokeCount)
    var s := sync.EngineSync.New()

    // With no handler installed the poll goes on and the bit stays pending.
    _ = ag.Defer(mut s, InterruptGcBit)
    Assert(hb.interrupt.Invoke(ag.Lend()) == word.Undefined)
    Assert(ag.Pending())
    _ = ag.Take(mut s)

    hb.interrupt = trusted.InterruptHooks(ctx: 0x77, handle: some(HandleAtPoll))
    _ = ag.Defer(mut s, InterruptYieldBit | InterruptSampleBit | InterruptStepBit)
    r := hb.interrupt.Invoke(ag.Lend())
    Assert(!word.IsSentinel(r))
    // STEP is re-armed; YIELD went through the default hook (no loop installed one), counted nowhere.
    Assert(ag.Pending() && ag.NativeLimit() == trusted.PokedNativeLimit && ag.Tail().YieldCount() == 0)
    _ = ag.Take(mut s)
    Assert(hb.interrupt.Invoke(ag.Lend()) == word.Undefined)
    Assert(ag.NativeLimit() == TestStackLimit && !ag.Tail().Terminated())
    // Every bit the handler took was counted handled, every bit raised was counted raised (poke-count through the views).
    Assert(ag.Counts().Totals().raised == ag.Counts().Totals().handled)

    // TERM with each other bit: handled first and alone; it sets the sticky bit, so every later take answers TERM.
    for b in OtherBits {
        _ = ag.Defer(mut s, InterruptTermBit | b)
        Assert(hb.interrupt.Invoke(ag.Lend()) == word.Term)
        Assert(!ag.Pending() && ag.NativeLimit() == TestStackLimit && ag.Tail().Terminated())
    }
    _ = ag.Defer(mut s, InterruptYieldBit)
    Assert(hb.interrupt.Invoke(ag.Lend()) == word.Term && ag.Tail().YieldCount() == 0)
}

// A job ended by TERM from Ray's route: the poll reaches HandleAtPoll through the hooks block with the agent's views.
RayRouteTermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    hooks := trusted.InterruptHooks(ctx: 0, handle: some(HandleAtPoll))
    PokeSelf(&*loop, InterruptTermBit | InterruptGcBit)
    if loop.ag.Pending() && word.IsTerm(hooks.Invoke(loop.Views())) {
        return JobStatus.Term
    }
    loop.rec.user_data = 0xBAD
    return JobStatus.Continue
}

test "agents interrupt: TERM taken through the hooks slot inside a job ends the agent as terminated" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueTask(RayRouteTermJob, 0)
    try loop.EnqueueTask(CountingJob, 1)

    exit := loop.Run()
    Assert(exit.reason == ExitReason.Terminated && loop.Terminated())
    Assert(exit.tasks_run == 1 && loop.rec.user_data == 0 && !loop.ag.Pending())
}

// --- Sticky terminate bit ---

// Takes TERM at a poll and drops the `Term`, then raises YIELD and polls again: the sticky bit answers the second poll
// with `Term` and the YIELD is not acted on. Records each poll's answer in `user_data` and returns `Continue`.
DropTermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    PokeSelf(&*loop, InterruptTermBit)
    if loop.Poll() == JobStatus.Term {
        loop.rec.user_data |= 0x100
    }
    // A later poke, and the take's restore of `native_limit` that answers it, cannot clear the sticky bit.
    PokeSelf(&*loop, InterruptYieldBit)
    if loop.Poll() == JobStatus.Term {
        loop.rec.user_data |= 0x200
    }
    return JobStatus.Continue
}

test "agents interrupt: Q3 sticky TERM: a later poke cannot clear it, and a job that drops Term still ends the agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    Assert(!loop.Terminated())
    try loop.EnqueueTask(DropTermJob, 0)
    try loop.EnqueueTask(CountingJob, 1)
    try loop.EnqueueMicrotask(CountingJob, 10)

    exit := loop.Run()
    // Both polls answered `Term`; the dropped `Term` ended the agent before the microtask and the next task.
    Assert(loop.rec.user_data == 0x300)
    Assert(loop.Terminated() && exit.reason == ExitReason.Terminated)
    Assert(exit.tasks_run == 1 && exit.microtasks_run == 0)
    // The later YIELD was taken (native_limit restored) but not acted on.
    Assert(loop.YieldCount() == 0 && !loop.ag.Pending() && loop.ag.NativeLimit() == TestStackLimit)
}

// Takes TERM through the hooks slot, as Ray's poll does, and drops the `Term` the slot answered: the sticky bit the
// handler set through the views (agents Q3's second half) still ends the agent.
DropRayTermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    hooks := trusted.InterruptHooks(ctx: 0, handle: some(HandleAtPoll))
    PokeSelf(&*loop, InterruptTermBit)
    if word.IsTerm(hooks.Invoke(loop.Views())) {
        loop.rec.user_data |= 0x100
    }
    // A later poll on the event loop's route answers `Term` from the sticky bit alone.
    PokeSelf(&*loop, InterruptGcBit)
    if loop.Poll() == JobStatus.Term {
        loop.rec.user_data |= 0x200
    }
    return JobStatus.Continue
}

test "agents interrupt: Q3 sticky TERM through the views: a job that drops Ray's Term still ends the agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueTask(DropRayTermJob, 0)
    try loop.EnqueueMicrotask(CountingJob, 10)
    try loop.EnqueueTask(CountingJob, 1)

    exit := loop.Run()
    Assert(loop.rec.user_data == 0x300)
    Assert(loop.Terminated() && exit.reason == ExitReason.Terminated)
    Assert(exit.tasks_run == 1 && exit.microtasks_run == 0)
}

// A yield hook that does nothing: the agent tail counts the yields made through it.
CountYield(ctx: uint) {
    _ = ctx
}

// Raises YIELD on its own agent and takes it through the hooks slot: the handler yields through the loop's own hook.
RayYieldJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    hooks := trusted.InterruptHooks(ctx: 0, handle: some(HandleAtPoll))
    PokeSelf(&*loop, InterruptYieldBit)
    _ = hooks.Invoke(loop.Views())
    return JobStatus.Continue
}

test "agents interrupt: Ray's poll yields through the agent's own yield hook, counted with the loop's yields" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var hooks := SchedulerHooks.Default()
    hooks.yield_fn = CountYield
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, hooks), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueTask(RayYieldJob, 0)
    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned && loop.YieldCount() == 1 && !loop.ag.Pending())
}

// A microtask that takes TERM at a poll and drops the `Term`.
DropTermMicrotask(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    PokeSelf(&*loop, InterruptTermBit)
    _ = loop.Poll()
    return JobStatus.Continue
}

test "agents interrupt: Q3 sticky TERM: a microtask that drops Term ends the checkpoint and the agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, true, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueTask(CountingJob, 1)
    try loop.EnqueueMicrotask(DropTermMicrotask, 0)
    try loop.EnqueueMicrotask(CountingJob, 10)
    try loop.EnqueueTask(CountingJob, 100)

    exit := loop.Run()
    Assert(loop.Terminated() && exit.reason == ExitReason.Terminated)
    Assert(loop.rec.user_data == 1)
    Assert(exit.tasks_run == 1 && exit.microtasks_run == 1)
}

// An after-task hook that takes TERM at a poll and drops the `Term`, which a hook cannot return.
DropTermAfterTask(loop: mut AgentLoop) {
    PokeSelf(&*loop, InterruptTermBit)
    _ = loop.Poll()
}

test "agents interrupt: Q3 sticky TERM: an after-task hook that drops Term ends the agent at the next turn" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    loop.SetAfterTaskHook(some(DropTermAfterTask))
    try loop.EnqueueTask(CountingJob, 1)
    try loop.EnqueueTask(CountingJob, 100)

    exit := loop.Run()
    // The next turn's poll answers `Term`: the second task never runs, and the end is not taken for a return.
    Assert(loop.Terminated() && exit.reason == ExitReason.Terminated)
    Assert(exit.tasks_run == 1 && loop.rec.user_data == 1)
}

// A job or microtask that returns `Term`, as one does that got it from Ray's poll through the hooks slot.
ReturnTermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = loop
    _ = arg
    return JobStatus.Term
}

test "agents interrupt: Q3 sticky TERM: RunJob called directly sets the bit on a returned Term, and no microtask runs" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueMicrotask(CountingJob, 1)

    Assert(loop.RunJob(AgentJob(run: ReturnTermJob, arg: 0)) == JobStatus.Term)
    Assert(loop.Terminated() && loop.rec.exit_reason == ExitReason.Terminated)
    Assert(loop.MicrotaskCheckpoint() == JobStatus.Term)
    Assert(loop.microtasks_run == 0 && loop.rec.user_data == 0)
}

test "agents interrupt: Q3 sticky TERM: a checkpoint called directly sets the bit on a returned Term and stops" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    try loop.EnqueueMicrotask(ReturnTermJob, 0)
    try loop.EnqueueMicrotask(CountingJob, 1)

    Assert(loop.MicrotaskCheckpoint() == JobStatus.Term)
    Assert(loop.Terminated() && loop.rec.exit_reason == ExitReason.Terminated)
    // A second checkpoint runs nothing: the bit is set.
    Assert(loop.MicrotaskCheckpoint() == JobStatus.Term)
    Assert(loop.microtasks_run == 1 && loop.rec.user_data == 0)
}

test "agents interrupt: a poke of a finished agent, or through a stale signifier, is refused and raises nothing" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(TestId, true, false, SchedulerHooks.Default()), TestViews(mut blk, 0), &slot, &inbox)
    sender := inbox.Sender(TestId, &slot)
    // A handle whose signifier names another generation of the same slot.
    stale := inbox.Sender(NewAgentId(1, 0, MakeSignifier(2, 0)), &slot)
    Assert(!stale.PokeInterrupt(InterruptTermBit))

    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned && !loop.Terminated())
    // Teardown closed the slot's users (A24): the poke is refused before it touches the agent's words.
    Assert(!sender.PokeInterrupt(InterruptTermBit) && !stale.PokeInterrupt(InterruptYieldBit))
    Assert(!loop.ag.Pending())
}
