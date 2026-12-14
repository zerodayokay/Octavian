// Why: AgentRecord, AgentSlot, AgentRegistry, AgentLoop turn ordering, queueLimit back-pressure, Waker wakeups, and stress modes must uphold core concurrency invariants.
// What: 16 unit and multi-task tests covering AgentId/AgentSlot offsets, state transitions, turn order, keepAlive, back-pressure, Waker migration, spurious wakes, poll yields, and monotonic clocks.
// How: drives AgentLoop and AgentSlot fixtures across dedicated carriers and foreign OS threads with atomic handshake counters.

import oct_base.sync
import oct_heap.trusted
import oct_platform.native
import std.atomic
import std.mem
import stdrt = std.runtime
import std.time

test "agents AgentId is 16 bytes and AgentRecord lifecycle transitions cleanly" {
    Assert(Layer() > 0)
    Assert(SizeOf[AgentId]() == 16)
    id := NewAgentId(1, 2, 0x0102_0304_0506_0708)
    Assert(id.cluster == 1)
    Assert(id.slot == 2)
    Assert(id.signifier == 0x0102_0304_0506_0708)
    var rec := NewAgentRecord(id)
    Assert(rec.active)
    Assert(rec.state == AgentState.Starting)
    Assert(!rec.keep_alive)
    Assert(rec.can_block)
    Assert(rec.little_endian)
    Assert(rec.is_lock_free_1 && rec.is_lock_free_2 && rec.is_lock_free_8)
    Assert(rec.queue_limit == DefaultQueueLimit)
    rec.End()
    Assert(!rec.active)
    Assert(rec.state == AgentState.Dead)
}

test "agents AgentSlot is 128 bytes with exact AES A-5 field offsets" {
    Assert(SizeOf[AgentSlot]() == 128)
    Assert(mem.OffsetOf[AgentSlot]("state") == 0)
    Assert(mem.OffsetOf[AgentSlot]("flags") == 4)
    Assert(mem.OffsetOf[AgentSlot]("reserved8") == 8)
    Assert(mem.OffsetOf[AgentSlot]("run_since") == 16)
    Assert(mem.OffsetOf[AgentSlot]("deadline") == 24)
    Assert(mem.OffsetOf[AgentSlot]("soft_deadline") == 32)
    Assert(mem.OffsetOf[AgentSlot]("wait") == 40)
    // Cross-thread gate words: users 48, signifier 56, park 64, occupant's block 72
    // (the gate's own offsets are verified in oct_heap.trusted).
    Assert(mem.OffsetOf[AgentSlot]("a24") == 48 && SizeOf[trusted.AgentGate]() == 32)
    Assert(mem.OffsetOf[AgentSlot]("reserved") == 80)
}

// True when the slot refuses a user count for `sig`; a count it grants is given back.
UserRefused(slot: &AgentSlot, sig: u64): bool {
    if count := slot.TryAcquireUser(sig) {
        count.Release()
        return false
    }
    return true
}

test "agents AgentSlot state machine, A25 claim guard, A24 users, wait sequence, and registry reuse" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 7, 4)
    defer reg.Close()
    Assert(reg.Capacity() == 4)

    claim1 := reg.SpawnSlot(true, false).Must()
    id1 := reg.IdOf(&claim1)
    var b1 := trusted.AgentBlock.New(claim1)
    Assert(id1.cluster == 7 && id1.slot == 0 && SignifierGen(id1.signifier) == 1)
    s0 := reg.LookupLive(id1).Must()
    Assert(s0.ReadState() == AgentState.Starting)
    Assert((s0.ReadFlags() & SlotFlagCanBlock) != 0)
    Assert((s0.ReadFlags() & SlotFlagPool) == 0)

    s0.SetDeadlines(1000, 500)
    dl := s0.Deadlines()
    Assert(dl.deadline == 1000 && dl.soft_deadline == 500)

    // Starting -> Idle -> Running -> Blocked -> Idle
    Assert(s0.SetStartingToIdle())
    Assert(s0.ReadState() == AgentState.Idle)
    Assert(s0.ReadRunSince() == 0)

    // A25: helper claim on Idle prevents agent from leaving Idle until cleared.
    Assert(s0.TryClaim())
    Assert(s0.IsClaimed())
    Assert(!s0.SetRunning(42))
    Assert(s0.ReadState() == AgentState.Idle)
    s0.ReleaseClaim()
    Assert(!s0.IsClaimed())

    Assert(s0.SetRunning(42))
    Assert(s0.ReadState() == AgentState.Running)
    Assert(s0.ReadRunSince() == 42)
    Assert(!s0.TryClaim())

    Assert(s0.SetBlocked())
    Assert(s0.ReadState() == AgentState.Blocked)
    Assert(s0.ReadRunSince() == 0)
    Assert(s0.TryClaim())
    Assert(!s0.SetIdle())
    s0.ReleaseClaim()
    Assert(s0.SetIdle())
    Assert(s0.ReadState() == AgentState.Idle)

    // Wait sequence CAS rejects stale tickets.
    s0.OpenWait(9)
    w0 := s0.ReadWait()
    Assert(w0.seq == 9 && w0.status == WaitStatus.Waiting)
    Assert(!s0.CompleteWait(8, WaitStatus.Ok))
    Assert(s0.CompleteWait(9, WaitStatus.Ok))
    Assert(!s0.CompleteWait(9, WaitStatus.Retry))
    w1 := s0.ReadWait()
    Assert(w1.seq == 9 && w1.status == WaitStatus.Ok)

    // A24: users refcount rejects stale signifier and blocks new users after CloseUsers.
    Assert(UserRefused(s0, id1.signifier +% 1))
    s0.TryAcquireUser(id1.signifier).Must().Release()

    Assert(s0.TransitionToTerminating())
    s0.CloseUsers()
    Assert(UserRefused(s0, id1.signifier))
    // The block is freed after the users drained (C6); a second spawn could not take the slot before (K5).
    Assert(b1.Free() == 0)
    Assert(s0.MarkDead())
    Assert(s0.MarkReaped())
    Assert(s0.ReclaimFree())
    Assert(s0.ReadState() == AgentState.Free)
    Assert(reg.LookupLive(id1).IsNone())

    // Reusing slot 0 produces generation 2 signifier.
    claim2 := reg.SpawnSlot(false, true).Must()
    id2 := reg.IdOf(&claim2)
    Assert(id2.slot == 0 && SignifierGen(id2.signifier) == 2)
    Assert(id2.signifier != id1.signifier)
    s0_new := reg.LookupLive(id2).Must()
    Assert((s0_new.ReadFlags() & SlotFlagCanBlock) == 0)
    Assert((s0_new.ReadFlags() & SlotFlagPool) != 0)
    Assert(claim2.Abandon() == 0)
}

// --- Event-loop turn order (one task -> drain microtasks -> fire due timers -> re-check end) & keepAlive: false ---

PushStep(loop: mut AgentLoop, code: u64) {
    loop.rec.user_data = loop.rec.user_data *% 10 +% code
}

OrderAfterTask(loop: mut AgentLoop) {
    PushStep(loop, 9)
}

OrderMicrotask1b(loop: mut AgentLoop, arg: u64): JobStatus {
    // Verify the in-job flag is set while inside the microtask checkpoint.
    if !loop.InsideJob() {
        return JobStatus.Term
    }
    PushStep(loop, arg)
    return JobStatus.Continue
}

OrderMicrotask1a(loop: mut AgentLoop, arg: u64): JobStatus {
    if !loop.InsideJob() {
        return JobStatus.Term
    }
    PushStep(loop, arg)
    // Enqueue a chained microtask; must drain before moving to the next turn's due timer or task.
    loop.EnqueueMicrotask(OrderMicrotask1b, 3) else { return JobStatus.Term }
    return JobStatus.Continue
}

OrderTimerDue(loop: mut AgentLoop, arg: u64): JobStatus {
    if !loop.InsideJob() {
        return JobStatus.Term
    }
    PushStep(loop, arg)
    loop.EnqueueMicrotask(OrderMicrotask1b, 6) else { return JobStatus.Term }
    return JobStatus.Continue
}

OrderTask1(loop: mut AgentLoop, arg: u64): JobStatus {
    if !loop.InsideJob() {
        return JobStatus.Term
    }
    PushStep(loop, arg)
    loop.EnqueueMicrotask(OrderMicrotask1a, 2) else { return JobStatus.Term }
    // Due timer at deadline 0: must NOT run until Task1 + all Microtasks + AfterTask finish!
    loop.ScheduleTimer(0, OrderTimerDue, 5) else { return JobStatus.Term }
    return JobStatus.Continue
}

OrderTask2(loop: mut AgentLoop, arg: u64): JobStatus {
    if !loop.InsideJob() {
        return JobStatus.Term
    }
    PushStep(loop, arg)
    return JobStatus.Continue
}

FixedZeroClock(ctx: uint): u64 {
    _ = ctx
    return 100
}

NoOpYield(ctx: uint) {
    _ = ctx
}

NoOpPark(ctx: uint, w: &stdrt.Waker, dl: ?u64): ParkResult {
    _ = ctx
    _ = w
    _ = dl
    return ParkResult.TimedOut
}

NoOpRunBlocking(ctx: uint, req: uint): bool {
    _ = ctx
    _ = req
    return false
}

test "agents 12.3 exact turn order (task -> microtask drain -> due timer) and keepAlive false clean exit" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    hooks := SchedulerHooks(
        ctx: 0,
        yield_fn: NoOpYield,
        park_fn: NoOpPark,
        now_fn: FixedZeroClock,
        run_blocking_fn: NoOpRunBlocking,
    )
    rec := NewAgentRecordWithOptions(id, true, false, hooks)
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    loop.SetAfterTaskHook(some(OrderAfterTask))

    // Queue Task1 -> Task2 -> already-due Timer at deadline 50.
    // Turn 1: FireTimers(100) queues Timer(50, 7) after Task2; Task1 (1) -> Microtask1a (2) -> chained Microtask1b (3) -> AfterTask (9).
    // Turn 2: FireTimers(100) queues Timer(0, 5) after Timer(50, 7); Task2 (4) -> AfterTask (9).
    // Turn 3: Pre-queued TimerDue(7) -> Microtask1b(6) -> AfterTask (9).
    // Turn 4: TimerDue(5) from Task1 -> Microtask1b(6) -> AfterTask (9).
    // Turn 5: queues empty, keepAlive == false -> Returned!
    try loop.EnqueueTask(OrderTask1, 1)
    try loop.EnqueueTask(OrderTask2, 4)
    try loop.ScheduleTimer(50, OrderTimerDue, 7)

    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned)
    Assert(exit.tasks_run == 4)
    Assert(exit.microtasks_run == 4)
    Assert(exit.timers_fired == 2)
    Assert(loop.Cx().entry_top == 0)
    Assert(loop.rec.user_data == 1_239_497_695_69)
    Assert(slot.ReadState() == AgentState.Reaped)
}

// --- keepAlive == false waits for future timer, pending_wait_async, pending_calls, and has_onmessage ---

FutureTimerJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    loop.rec.user_data += 1
    // Clear pending flags so agent can exit after timer fires.
    loop.rec.pending_wait_async = 0
    loop.rec.pending_calls = 0
    loop.rec.SetHasOnMessage(false)
    return JobStatus.Continue
}

test "agents 12.4 keepAlive false stays alive for future timer and clears cleanly" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    rec := NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    loop.rec.pending_wait_async = 1
    loop.rec.pending_calls = 1
    loop.rec.SetHasOnMessage(true)

    now := native.MonotonicNowNs()
    try loop.ScheduleTimer(now +% 10_000_000, FutureTimerJob, 0)

    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned)
    Assert(exit.timers_fired == 1)
    Assert(exit.tasks_run == 1)
    Assert(loop.rec.user_data == 1)
    Assert(loop.rec.park_count >= 1)
}

// --- Inbox back-pressure & remote TERM on idle keepAlive agent ---

NoOpJob(loop: mut AgentLoop, arg: u64): JobStatus {
    loop.rec.user_data +%= arg
    return JobStatus.Continue
}

RemotePokeTermTask(io: Io, sender: InboxSender) {
    _ = io.Sleep(time.Millis(10)) else {}
    // INVARIANT TEST-POKE: test keeps slot alive until Run() sees InterruptTermBit and tears down.
    Assert(sender.PokeInterrupt(InterruptTermBit))
}

test "agents inbox queueLimit back-pressure and remote TERM ends idle keepAlive agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, 100)
    defer inbox.Close()

    sender := inbox.Sender(id, &slot)
    Assert(sender.Push(InboxMessage(run: NoOpJob, arg: 10, bytes: 60)) == InboxPushStatus.Ok)
    Assert(sender.Push(InboxMessage(run: NoOpJob, arg: 20, bytes: 60)) == InboxPushStatus.WouldBlock)
    Assert(inbox.QueuedBytes() == 60)
    Assert(sender.Push(InboxMessage(run: NoOpJob, arg: 30, bytes: 40)) == InboxPushStatus.Ok)
    Assert(inbox.QueuedBytes() == 100)

    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)

    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go RemotePokeTermTask(sys.io, sender)
        exit = loop.Run()
    }
    Assert(exit.reason == ExitReason.Terminated)
    Assert(exit.tasks_run == 2)
    Assert(loop.rec.user_data == 40)
    Assert(inbox.QueuedBytes() == 0)
    // With `poke-count` off neither the other task's poke nor the agent's take is counted.
    t := loop.PokeCounts().Totals()
    Assert(t.raised == 0 && t.handled == 0)
}

// --- Waker.Wake across dedicated carrier + foreign OS thread under migration ---

struct F1State {
    waker: stdrt.Waker
    seq: atomic.Atomic[u64]
    ack: atomic.Atomic[u64]
    iters: u64
    wakes: atomic.Atomic[u64]
    failed: atomic.Atomic[u32]
}

F1DriveWakes(st: &F1State) {
    var i: u64 = 0
    for i < st.iters {
        target := i + 1
        // release; pairs with acquire load of seq in F1WaiterLoop
        st.seq.Store(target, atomic.Release)
        st.waker.Wake()
        for {
            // acquire; pairs with release store of ack in F1WaiterLoop
            if st.ack.Load(atomic.Acquire) >= target {
                break
            }
            atomic.Pause()
        }
        i += 1
    }
}

F1WaiterLoop(st: &F1State, io: Io) {
    var i: u64 = 0
    for i < st.iters {
        target := i + 1
        if (i & 7) == 0 {
            _ = io.Yield() else {}
        }
        scope s := io.Scope() {
            s.CancelAfter(time.Seconds(10))
            // acquire; pairs with release store of seq in F1DriveWakes
            for st.seq.Load(atomic.Acquire) < target {
                st.waker.Wait(io) else {
                    // release; pairs with acquire load in test assert
                    st.failed.Store(1, atomic.Release)
                    return
                }
            }
        }
        // release; pairs with acquire load of ack in F1DriveWakes
        st.ack.Store(target, atomic.Release)
        // acq_rel; counts completed wake handshakes
        _ = st.wakes.FetchAdd(1, atomic.AcqRel)
        i += 1
    }
}

F1NoiseTask(io: Io, stop: &atomic.Atomic[u32]) {
    // acquire; pairs with release store in F1 test
    for stop.Load(atomic.Acquire) == 0 {
        _ = io.Yield() else { return }
    }
}

F1DedicatedWakerTask(st: &F1State) {
    F1DriveWakes(st)
}

F1ForeignWakerEntry(st: &F1State) {
    F1DriveWakes(st)
}

F1ForeignLocalWaiter(st: &F1State, io: Io) {
    F1WaiterLoop(st, io)
}

test "agents AES S8 / F1 Waker.Wake from dedicated carrier and foreign OS thread under migration" (sys: &System) {
    iters: u64 = 10_000

    // Part A: Waker.Wake from a runtime.Dedicated carrier's task under migration.
    st1 := F1State(
        waker: stdrt.Waker.New(),
        seq: atomic.Atomic[u64].New(0),
        ack: atomic.Atomic[u64].New(0),
        iters: iters,
        wakes: atomic.Atomic[u64].New(0),
        failed: atomic.Atomic[u32].New(0),
    )
    stop1 := atomic.Atomic[u32].New(0)
    ded_io := stdrt.Dedicated(sys.io)
    scope s_noise1 := sys.io.Scope() {
        s_noise1.go F1NoiseTask(sys.io, &stop1)
        s_noise1.go F1NoiseTask(sys.io, &stop1)
        scope s_ded := ded_io.Scope() {
            s_ded.go F1DedicatedWakerTask(&st1)
            F1WaiterLoop(&st1, sys.io)
        }
        // release; pairs with acquire load in F1NoiseTask
        stop1.Store(1, atomic.Release)
    }
    Assert(st1.failed.Load(atomic.Acquire) == 0)
    Assert(st1.wakes.Load(atomic.Acquire) == iters)

    // Part B: Waker.Wake from a foreign host OS thread (CreateThread / clone) under migration.
    st2 := F1State(
        waker: stdrt.Waker.New(),
        seq: atomic.Atomic[u64].New(0),
        ack: atomic.Atomic[u64].New(0),
        iters: iters,
        wakes: atomic.Atomic[u64].New(0),
        failed: atomic.Atomic[u32].New(0),
    )
    stop2 := atomic.Atomic[u32].New(0)
    scope s_noise2 := sys.io.Scope() {
        s_noise2.go F1NoiseTask(sys.io, &stop2)
        s_noise2.go F1NoiseTask(sys.io, &stop2)
        ok := native.WithForeignThread(&st2, sys.io, F1ForeignWakerEntry, F1ForeignLocalWaiter)
        Assert(ok)
        // release; pairs with acquire load in F1NoiseTask
        stop2.Store(1, atomic.Release)
    }
    Assert(st2.failed.Load(atomic.Acquire) == 0)
    Assert(st2.wakes.Load(atomic.Acquire) == iters)
}

// --- Spurious wake permit before every park (StressAgentsA22) ---

A22ConditionTask(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    loop.rec.user_data = 99
    loop.rec.SetKeepAlive(false)
    return JobStatus.Continue
}

A22DelayedSender(io: Io, sender: InboxSender, ready_flag: &atomic.Atomic[u32]) {
    _ = io.Sleep(time.Millis(15)) else {}
    // release; pairs with acquire load after Run finishes
    ready_flag.Store(1, atomic.Release)
    // INVARIANT TEST-PUSH: inbox capacity exceeds one message and slot remains live during test.
    Assert(sender.Push(InboxMessage(run: A22ConditionTask, arg: 0, bytes: 0)) == InboxPushStatus.Ok)
}

test "agents agents-a22 spurious permits do not satisfy idle loop before real condition holds" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    loop.CxMut().stress = StressAgentsA22

    ready_flag := atomic.Atomic[u32].New(0)
    sender := inbox.Sender(id, &slot)
    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go A22DelayedSender(sys.io, sender, &ready_flag)
        exit = loop.Run()
    }
    // acquire; pairs with release store in A22DelayedSender
    Assert(ready_flag.Load(atomic.Acquire) == 1)
    Assert(exit.reason == ExitReason.Returned)
    Assert(loop.rec.user_data == 99)
    Assert(loop.rec.park_count >= 1)
    Assert(loop.rec.spurious_wake_count == loop.rec.park_count)
}

// --- Yield at every interrupt poll (StressAgentsA21) ---

A21Task(loop: mut AgentLoop, arg: u64): JobStatus {
    loop.rec.user_data += arg
    if arg > 1 {
        loop.EnqueueTask(A21Task, arg - 1) else { return JobStatus.Term }
    }
    return JobStatus.Continue
}

test "agents agents-a21 yields at every interrupt poll and finishes cleanly" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    rec := NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    loop.CxMut().stress = StressAgentsA21

    try loop.EnqueueTask(A21Task, 5)
    exit := loop.Run()
    Assert(exit.reason == ExitReason.Returned)
    Assert(exit.tasks_run == 5)
    Assert(loop.rec.user_data == 15)
    Assert(loop.rec.poll_count >= 5)
    Assert(loop.YieldCount() == loop.rec.poll_count)
}

// --- Monotonic now across carriers/tasks and park hook Woken/TimedOut/Cancelled ---

MonoWorker(io: Io, max_fail: &atomic.Atomic[u32]) {
    hooks := SchedulerHooks.Default()
    now_fn := hooks.now_fn
    var prev := now_fn(hooks.ctx)
    if prev == 0 {
        // release; pairs with acquire load in test
        max_fail.Store(1, atomic.Release)
        return
    }
    for i in 0..500 {
        cur := now_fn(hooks.ctx)
        if cur < prev {
            // release; pairs with acquire load in test
            max_fail.Store(1, atomic.Release)
            return
        }
        prev = cur
        if (i & 31) == 0 {
            _ = io.Yield() else {}
        }
    }
}

test "agents monotonic now hook never moves backwards across carriers and tasks" (sys: &System) {
    failed := atomic.Atomic[u32].New(0)
    ded_io := stdrt.Dedicated(sys.io)
    scope sc := sys.io.Scope() {
        sc.go MonoWorker(sys.io, &failed)
        sc.go MonoWorker(sys.io, &failed)
        scope sd := ded_io.Scope() {
            sd.go MonoWorker(ded_io, &failed)
        }
    }
    Assert(failed.Load(atomic.Acquire) == 0)
}

test "agents SchedulerHooks.Default park returns Woken, TimedOut, and Cancelled" (sys: &System) {
    hooks := SchedulerHooks.Default()
    park := hooks.park_fn
    now := hooks.now_fn

    // 1. TimedOut when deadline expires.
    w1 := stdrt.Waker.New()
    dl1 := now(hooks.ctx) +% 5_000_000
    r1 := park(hooks.ctx, &w1, some(dl1))
    Assert(r1 == ParkResult.TimedOut)

    // 2. Woken when pre-woken permit exists.
    w2 := stdrt.Waker.New()
    w2.Wake()
    dl2 := now(hooks.ctx) +% 5_000_000_000
    r2 := park(hooks.ctx, &w2, some(dl2))
    Assert(r2 == ParkResult.Woken)

    // 3. Cancelled when enclosing scope is cancelled.
    w3 := stdrt.Waker.New()
    var r3 := ParkResult.Woken
    scope sc := sys.io.Scope() {
        sc.Cancel()
        r3 = park(hooks.ctx, &w3, none)
    }
    Assert(r3 == ParkResult.Cancelled)
    Assert(!hooks.run_blocking_fn(hooks.ctx, 0))
}

struct A25LoopState {
    claim_held: atomic.Atomic[u32]
    left_idle_while_claimed: atomic.Atomic[u32]
}

A25GuardedJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    if loop.slot.IsClaimed() || loop.slot.ReadState() != AgentState.Running {
        loop.rec.exit_reason = ExitReason.Host
        return JobStatus.Term
    }
    loop.rec.user_data += 1
    loop.rec.SetKeepAlive(false)
    return JobStatus.Continue
}

A25HelperClaimTask(io: Io, slot: &AgentSlot, sender: InboxSender, st: &A25LoopState) {
    // Wait until the agent loop enters Idle, then claim it as a collector helper would.
    for slot.ReadState() != AgentState.Idle {
        _ = io.Yield() else { return }
    }
    if !slot.TryClaim() {
        return
    }
    // release; pairs with acquire load checked by test after Run() finishes
    st.claim_held.Store(1, atomic.Release)
    // Wake the agent via an inbox push while the helper still holds the claim!
    // INVARIANT TEST-A25-PUSH: inbox has capacity and slot outlives helper task.
    Assert(sender.Push(InboxMessage(run: A25GuardedJob, arg: 0, bytes: 0)) == InboxPushStatus.Ok)
    _ = io.Sleep(time.Millis(10)) else {}
    if slot.ReadState() != AgentState.Idle {
        // release; pairs with acquire load checked by test after Run() finishes
        st.left_idle_while_claimed.Store(1, atomic.Release)
    }
    // release; pairs with TransitionToRunning before A25GuardedJob can execute
    st.claim_held.Store(0, atomic.Release)
    slot.ReleaseClaim()
}

test "agents A25 event loop waits for helper claim to clear before running woken job" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)

    st := A25LoopState(
        claim_held: atomic.Atomic[u32].New(0),
        left_idle_while_claimed: atomic.Atomic[u32].New(0),
    )
    sender := inbox.Sender(id, &slot)

    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go A25HelperClaimTask(sys.io, &slot, sender, &st)
        exit = loop.Run()
    }
    Assert(exit.reason == ExitReason.Returned)
    Assert(exit.tasks_run == 1)
    Assert(loop.rec.user_data == 1)
    // acquire; pairs with release stores in A25HelperClaimTask
    Assert(st.claim_held.Load(atomic.Acquire) == 0)
    Assert(st.left_idle_while_claimed.Load(atomic.Acquire) == 0)
    Assert(!slot.IsClaimed())
}

A25ZeroSleepClaimTask(io: Io, slot: &AgentSlot, sender: InboxSender) {
    for slot.ReadState() != AgentState.Idle {
        _ = io.Yield() else { return }
    }
    if !slot.TryClaim() {
        return
    }
    // INVARIANT TEST-A25-RAPID: inbox has capacity and slot outlives helper task.
    Assert(sender.Push(InboxMessage(run: A25GuardedJob, arg: 0, bytes: 0)) == InboxPushStatus.Ok)
    slot.ReleaseClaim()
}

test "agents A25 rapid claim-release race never drops TransitionToRunning" (sys: &System) {
    for iter in 0..32 {
        _ = iter
        var a := try Arena.New(sys.heap)
        defer a.Free()

        var slot := AgentSlot.New()
        id := NewAgentId(1, 0, MakeSignifier(1, 0))
        var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
        defer {
            _ = blk.Free()
        }

        var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
        defer inbox.Close()

        rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
        var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
        sender := inbox.Sender(id, &slot)

        var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
        scope sc := sys.io.Scope() {
            sc.go A25ZeroSleepClaimTask(sys.io, &slot, sender)
            exit = loop.Run()
        }
        Assert(exit.reason == ExitReason.Returned)
        Assert(exit.tasks_run == 1)
        Assert(loop.rec.user_data == 1)
        Assert(!slot.IsClaimed())
    }
}

test "agents teardown drains unmoved inbox messages and zero queue_limit enforces WouldBlock" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }

    // Verify queue_limit == 0 blocks non-zero-byte pushes while permitting 0-byte control messages.
    var zero_inbox := try AgentInbox.New(sys.heap, 0)
    defer zero_inbox.Close()
    zsender := zero_inbox.Sender(id, &slot)
    Assert(zsender.Push(InboxMessage(run: NoOpJob, arg: 0, bytes: 1)) == InboxPushStatus.WouldBlock)
    Assert(zsender.Push(InboxMessage(run: NoOpJob, arg: 0, bytes: 0)) == InboxPushStatus.Ok)
    Assert(zero_inbox.QueuedBytes() == 0)

    var inbox := try AgentInbox.New(sys.heap, 1024)
    defer inbox.Close()
    sender := inbox.Sender(id, &slot)
    Assert(sender.Push(InboxMessage(run: NoOpJob, arg: 5, bytes: 128)) == InboxPushStatus.Ok)
    Assert(inbox.QueuedBytes() == 128)

    rec := NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default())
    // TERM pending before the loop starts: the first poll takes it before MoveInbox.
    var s := sync.EngineSync.New()
    Assert(slot.Gate().Poke(mut s, id.signifier, InterruptTermBit))
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    Assert(!loop.ShouldExit())
    exit := loop.Run()
    Assert(exit.reason == ExitReason.Terminated)
    Assert(exit.tasks_run == 0)
    Assert(inbox.QueuedBytes() == 0)
}

TestBlockingAddWork(args: BlockingCallArgs): BlockingCallResult {
    var off := 0
    a := UnpackU32(args.payload.Items(), mut off) else {
        h := args.heap
        args.Free()
        return BlockingCallResult.Fail(h, BlockingStatusError, HeapList[u8].New(h.Alloc()))
    }
    b := UnpackU32(args.payload.Items(), mut off) else {
        h := args.heap
        args.Free()
        return BlockingCallResult.Fail(h, BlockingStatusError, HeapList[u8].New(h.Alloc()))
    }
    h := args.heap
    args.Free()
    var out := HeapList[u8].New(h.Alloc())
    _ = PackU32(mut out, h.Alloc(), a +% b)
    return BlockingCallResult.Ok(h, out)
}

// A parked agent can still have a queued request. Signal from the blocking thread
// itself so TERM exercises an in-flight call, even on a busy single carrier.
linear view struct TestPoolWork {
    pipe: &BlockingPipe
    hold: bool
    item: BlockingWorkItem
}

TestPoolRun(work: TestPoolWork): TestPoolWork from work {
    TestPoolWork(pipe, hold, item) := work
    // acq_rel; releases the start to PokeTermAfterStartTask.
    _ = pipe.started_count.FetchAdd(1, atomic.AcqRel)
    if hold {
        // The caller closes the pipe only after observing TERM and cancelling its scope.
        // A broken interrupt must fail the test instead of parking a pool thread forever.
        deadline := native.MonotonicNowNs() +% 10_000_000_000
        for pipe.closed.Load(atomic.Acquire) == 0 {
            // INVARIANT TEST-TERM: the loop must observe termination and release its in-flight call.
            Assert(native.MonotonicNowNs() < deadline)
            atomic.Pause()
        }
    }
    return TestPoolWork(pipe: pipe, hold: hold, item: RunBlockingWorkItem(item))
}

TestBlockingDispatcherTask(io: Io, slot: &AgentSlot, pipe: &BlockingPipe, hold: bool) {
    for {
        // acquire; pairs with AcqRel FetchAdd in BlockingPipe.PushReq and RequestClose
        seq := pipe.req_seq.Load(atomic.Acquire)
        match pipe.req_q.Pop() {
            .Item(val: req) {
                work := TestPoolWork(pipe: pipe, hold: hold, item: BlockingWorkItem.FromRequest(req))
                done := stdrt.Blocking(io, work, TestPoolRun) else {
                    TestPoolWork(pipe: _, hold: _, item: unused) := work
                    unused.Free()
                    break
                }
                TestPoolWork(pipe: _, hold: _, item) := done
                // acq_rel; counts completed blocking requests
                _ = pipe.completed_count.FetchAdd(1, atomic.AcqRel)
                BlockingWorkItem(req: leftover_req, out: maybe_out) := item
                if lr := leftover_req {
                    lr.Free()
                }
                if res := maybe_out {
                    ticket := res.ticket
                    _ = slot.CompleteWait(ticket, WaitStatus.Ok)
                    _ = pipe.PushRep(res)
                    slot.WakePark()
                }
                continue
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in BlockingPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            break
        }
        pipe.req_seq.Wait(io, seq) else {
            break
        }
    }
}

BlockingTestGcHook(ctx: uint): bool {
    _ = ctx
    return true
}

test "agents AgentLoop.RunBlockingCall parks in Blocked, runs runtime.Blocking off-carrier, handles GC, and respects can_block=false" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // 1. Successful blocking call through BlockingPipe + runtime.Blocking + Blocked state + A22 spurious wake.
    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := trusted.AgentBlock.New(slot.AcquireForSpawn(0, 1, true, false).Must())
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, 1024)
    defer inbox.Close()
    var pipe := try BlockingPipe.New(sys.heap)
    defer pipe.Close()

    var rec := NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), &slot, &inbox)
    Assert(slot.SetStartingToIdle())
    Assert(slot.SetRunning(100))

    scope sc := sys.io.Scope() {
        sc.go TestBlockingDispatcherTask(sys.io, &slot, &pipe, false)
        var args_buf := HeapList[u8].New(sys.heap.Alloc())
        Assert(PackU32(mut args_buf, sys.heap.Alloc(), 19))
        Assert(PackU32(mut args_buf, sys.heap.Alloc(), 23))
        (status: rstatus, outcome: routcome) := loop.RunBlockingCall(&pipe, TestBlockingAddWork, BlockingCallArgs.FromList(sys.heap, args_buf), some(BlockingTestGcHook), 0)
        Assert(rstatus == BlockingCallStatus.Ok)
        Assert(slot.ReadState() == AgentState.Running)
        if out := routcome {
            var roff := 0
            sum := UnpackU32(out.res.payload.Items(), mut roff)
            Assert(sum.IsSome() && sum.Must() == 42)
            out.Free()
        } else {
            Assert(false)
        }
        pipe.RequestClose()
    }
    Assert(pipe.started_count.Load(atomic.Acquire) == 1)
    Assert(pipe.completed_count.Load(atomic.Acquire) == 1)

    // 2. can_block=false refuses RunBlockingCall with BlockingCallStatus.RefusedCanBlock without launching child work.
    var slot2 := AgentSlot.New()
    id2 := NewAgentId(1, 1, MakeSignifier(1, 1))
    var blk2 := trusted.AgentBlock.New(slot2.AcquireForSpawn(0, 2, false, false).Must())
    defer {
        _ = blk2.Free()
    }
    var inbox2 := try AgentInbox.New(sys.heap, 1024)
    defer inbox2.Close()
    var pipe2 := try BlockingPipe.New(sys.heap)
    defer pipe2.Close()
    var loop2 := AgentLoop.New(&a, NewAgentRecordWithOptions(id2, false, false, SchedulerHooks.Default()), blk2.Split(), &slot2, &inbox2)
    (status: rstatus2, outcome: routcome2) := loop2.RunBlockingCall(&pipe2, TestBlockingAddWork, BlockingCallArgs.New(sys.heap), none, 0)
    Assert(rstatus2 == BlockingCallStatus.RefusedCanBlock)
    Assert(routcome2.IsNone())
    if o2 := routcome2 {
        o2.Free()
    }
    Assert(pipe2.started_count.Load(atomic.Acquire) == 0)
}

TestBlockingFinishWork(args: BlockingCallArgs): BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingCallResult.OkEmpty(h)
}

PokeTermAfterStartTask(io: Io, slot: &AgentSlot, id: AgentId, pipe: &BlockingPipe) {
    for pipe.started_count.Load(atomic.Acquire) == 0 {
        io.Yield() else { return }
    }
    var s := sync.EngineSync.New()
    _ = slot.Gate().Poke(mut s, id.signifier, InterruptTermBit)
    slot.WakePark()
}

test "agents AgentLoop.RunBlockingCall unwinds on TERM while runtime.Blocking child runs to completion in step 12" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var slot := AgentSlot.New()
    claim := slot.AcquireForSpawn(0, 3, true, false).Must()
    id := NewAgentId(1, 0, slot.Gate().Signifier())
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, 1024)
    defer inbox.Close()
    var pipe := try BlockingPipe.New(sys.heap)
    defer pipe.Close()

    var loop := AgentLoop.New(&a, NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default()), blk.Split(), &slot, &inbox)
    Assert(slot.SetStartingToIdle())
    Assert(slot.SetRunning(100))

    var res_status := BlockingCallStatus.Ok
    scope agent_scope := sys.io.Scope() {
        agent_scope.go TestBlockingDispatcherTask(sys.io, &slot, &pipe, true)
        agent_scope.go PokeTermAfterStartTask(sys.io, &slot, id, &pipe)
        (status: rstatus, outcome: routcome) := loop.RunBlockingCall(&pipe, TestBlockingFinishWork, BlockingCallArgs.New(sys.heap), none, 0)
        res_status = rstatus
        if out := routcome {
            out.Free()
        }
        Assert(pipe.completed_count.Load(atomic.Acquire) == 0)
        agent_scope.Cancel()
        pipe.RequestClose()
    }
    Assert(res_status == BlockingCallStatus.Terminated)
    Assert(pipe.started_count.Load(atomic.Acquire) == 1)
    Assert(pipe.completed_count.Load(atomic.Acquire) == 1)
}
