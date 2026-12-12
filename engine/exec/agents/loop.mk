// Why: each agent needs an Io-free event loop owning its MPSC inbox, task/microtask queues, timer min-heap, and interrupt dispatch.
// What: InboxPushStatus, AgentJob, MicrotaskJob, InboxMessage, TimerEntry, AgentInbox, InboxSender, and AgentLoop.
// How: moves incoming records from a lock-free MPSC queue under cross-thread users guards, drains one task -> microtasks -> due timers per turn, and polls/defers interrupts via SchedulerHooks.

import exec_rt = runtime
import oct_base.sync
import oct_heap.cage
import oct_heap.cx
import oct_heap.roots
import oct_heap.trusted
import oct_platform.mpsc
import std.atomic
import std.coll

/// Result of pushing a message into an agent's inbox via `InboxSender.Push`.
export enum InboxPushStatus {
    /// Enqueued and target park Waker woken.
    Ok
    /// Target agent has closed its inbox or its signifier no longer matches.
    Closed
    /// Target agent's `queueLimit` would be exceeded (`RangeError` / `OCT_WOULD_BLOCK`).
    WouldBlock
    /// Process heap allocation failed.
    OutOfMemory
}

/// Host or engine callback executed as one task on an agent's event loop.
export struct AgentJob {
    /// Callback function executed with mutable access to the agent loop and its opaque `arg`.
    export run: fn(mut AgentLoop, u64): JobStatus
    /// Opaque argument forwarded to `run`.
    export arg: u64
}

/// Promise or microtask callback drained to empty at each microtask checkpoint.
export struct MicrotaskJob {
    /// Callback function executed during MicrotaskCheckpoint.
    export run: fn(mut AgentLoop, u64): JobStatus
    /// Opaque argument forwarded to `run`.
    export arg: u64
}

/// Cross-thread inbox message sent through `oct_platform.mpsc.Queue`.
export struct InboxMessage {
    /// Callback executed once the consumer moves this message to its task queue.
    export run: fn(mut AgentLoop, u64): JobStatus
    /// Opaque argument forwarded to `run`.
    export arg: u64
    /// Accounted message byte size for `queueLimit` back-pressure.
    export bytes: u64
}

/// Pending timer entry stored in the agent's min-heap ordered by `(fire_at_ns, seq)`.
export struct TimerEntry {
    /// Monotonic nanosecond deadline at which this timer becomes due.
    export fire_at_ns: u64
    /// Tie-breaking insertion sequence preserving FIFO order among equal deadlines.
    export seq: u64
    /// Job enqueued onto the task queue when `now_ns >= fire_at_ns`.
    export job: AgentJob
}

impl Ord for TimerEntry {
    Less(&self, other: &TimerEntry): bool {
        if self.fire_at_ns != other.fire_at_ns {
            return self.fire_at_ns < other.fire_at_ns
        }
        return self.seq < other.seq
    }
}

/// Linear owner of an agent's lock-free MPSC inbox and its queued-byte accounting.
/// Held by the scope spawning the agent (or the cluster `AgentInboxBank`) so concurrent producers can hold
/// `InboxSender` borrows while `AgentLoop.Run` drives the event loop.
export linear mut view struct AgentInbox {
    heap: &Heap
    queue: mpsc.Queue[InboxEnvelope]
    in_queued_bytes: atomic.Atomic[u64]
    queue_limit: atomic.Atomic[u64]
    pending_count: atomic.Atomic[u64]
    // lock AgentInbox room-waiter lock
    room_waiters: atomic.Spin[RoomWaiterBuf]
    // Published signifier once `AgentInboxBank.PrepareOccupant` finishes resetting poison/account/limits (`A24`).
    // Standalone `AgentInbox.Sender` paths ignore this; `AgentInboxBank.PushRecord` requires `ready_sig == target.signifier`.
    ready_sig: atomic.Atomic[u64]
    a24_stress: atomic.Atomic[u32]
    delay_seed: atomic.Atomic[u64]
    // Set (to 1, never cleared) by the watchdog before its TERM poke for a passed hard deadline, so the TERM that ends
    // the agent records exit reason `Deadline`, not `Terminated` (16.3; MarkTerminated).
    hard_deadline_fired: atomic.Atomic[u32]
}

/// Allocates an empty `AgentInbox` backed by process heap `h` with back-pressure limit `queue_limit`.
export AgentInbox.New(h: &Heap, queue_limit: u64): OutOfMemory!AgentInbox {
    q := try mpsc.Queue[InboxEnvelope].New(h)
    return AgentInbox(
        heap: h,
        queue: q,
        in_queued_bytes: atomic.Atomic[u64].New(0),
        queue_limit: atomic.Atomic[u64].New(queue_limit),
        pending_count: atomic.Atomic[u64].New(0),
        room_waiters: NewEmptyRoomWaiters(h.Alloc()),
        ready_sig: atomic.Atomic[u64].New(0),
        a24_stress: atomic.Atomic[u32].New(0),
        delay_seed: atomic.Atomic[u64].New(0xA24_1AB0_0000_0001),
        hard_deadline_fired: atomic.Atomic[u32].New(0),
    )
}

/// Returns the current accounted bytes queued in this inbox.
export AgentInbox.QueuedBytes(&self): u64 {
    // acquire; pairs with Push/MoveInbox AcqRel in_queued_bytes updates
    return self.in_queued_bytes.Load(atomic.Acquire)
}

/// Returns the current per-agent `queueLimit` in bytes.
export AgentInbox.QueueLimit(&self): u64 {
    // acquire; pairs with SetQueueLimit/PrepareForOccupant Release stores
    return self.queue_limit.Load(atomic.Acquire)
}

/// Updates the per-agent `queueLimit` in bytes.
export AgentInbox.SetQueueLimit(&self, limit: u64) {
    // release; pairs with QueueLimit Acquire loads
    self.queue_limit.Store(limit, atomic.Release)
}

/// Returns the number of queued messages currently pending in this inbox (including 0-byte records).
export AgentInbox.PendingCount(&self): u64 {
    // acquire; pairs with Push/Pop AcqRel FetchAdd/FetchSub on pending_count
    return self.pending_count.Load(atomic.Acquire)
}

/// Enables or disables `agents-a24` stress delays on `InboxSender` pushes to this inbox.
export AgentInbox.SetA24Stress(&self, enabled: bool) {
    v: u32 = if enabled { StressAgentsA24 } else { 0 }
    // release; pairs with Acquire loads in InboxSender.PushWithRoom
    self.a24_stress.Store(v, atomic.Release)
}

/// Marks this inbox prepared for occupant `sig` after `AgentInboxBank.PrepareOccupant` finishes resetting slot state.
export AgentInbox.SetReadySig(&self, sig: u64) {
    // release; pairs with IsReadyFor Acquire load in AgentInboxBank.PushRecord
    self.ready_sig.Store(sig, atomic.Release)
}

/// Clears the prepared occupant signifier at teardown so un-prepared slots reject pushes (`A24`).
export AgentInbox.ClearReadySig(&self) {
    // release; pairs with IsReadyFor Acquire load in AgentInboxBank.PushRecord
    self.ready_sig.Store(0, atomic.Release)
}

/// True when `PrepareOccupant` has completed for `expected_sig` (`expected_sig != 0`).
export AgentInbox.IsReadyFor(&self, expected_sig: u64): bool {
    if expected_sig == 0 {
        return false
    }
    // acquire; pairs with SetReadySig / ClearReadySig Release stores
    return self.ready_sig.Load(atomic.Acquire) == expected_sig
}

/// Prepares this reusable slot inbox for a new occupant with `queue_limit` before `sig` is published.
export AgentInbox.PrepareForOccupant(&self, queue_limit: u64) {
    // release; pairs with IsReadyFor Acquire load
    self.ready_sig.Store(0, atomic.Release)
    // release; pairs with EndOnTerm Acquire load
    self.hard_deadline_fired.Store(0, atomic.Release)
    // release; pairs with QueuedBytes Acquire load
    self.in_queued_bytes.Store(0, atomic.Release)
    // release; pairs with PendingCount Acquire load
    self.pending_count.Store(0, atomic.Release)
    // release; pairs with QueueLimit Acquire load
    self.queue_limit.Store(queue_limit, atomic.Release)
    var g := self.room_waiters.Lock()
    g.Mut().waiters.Clear()
    g.Unlock()
}

/// Resets slot inbox fields after teardown drained all unmoved records.
export AgentInbox.ResetAfterDrain(&self) {
    self.PrepareForOccupant(DefaultQueueLimit)
}

/// Atomically re-checks whether `msg_bytes` still exceeds `queue_limit` under the leaf `room_waiters` lock;
/// if full, records `sender_id` in the dynamic `HeapList` and returns `false` (do not retry); if room opened
/// below `queue_limit`, returns `true` (retry).
export AgentInbox.TryRegisterRoomWaiterOrShouldRetry(&self, sender_id: AgentId, msg_bytes: u64, lim: u64): bool {
    _ = lim
    var g := self.room_waiters.Lock()
    // acquire; pairs with PrepareForOccupant / SetQueueLimit Release stores
    cur_lim := self.queue_limit.Load(atomic.Acquire)
    // acquire; pairs with MoveInbox / PopToReceiver SatSubU64 before DrainRoomWaiters lock
    cur := self.in_queued_bytes.Load(atomic.Acquire)
    if cur_lim > 0 && cur <= cur_lim && msg_bytes <= (cur_lim -% cur) {
        g.Unlock()
        return true
    }
    items := g.Ref().waiters.Items()
    var already := false
    for i in 0..items.Len() {
        if items[i].signifier == sender_id.signifier {
            already = true
            break
        }
    }
    if !already {
        _ = g.Mut().waiters.Push(self.heap.Alloc(), sender_id) else {}
    }
    g.Unlock()
    return false
}

/// Copies and clears all registered room waiters into an owned `HeapList` under the leaf
/// `room_waiters` lock so `"room"` signals can be pushed AFTER unlocking.
AgentInbox.DrainRoomWaiters(&self): HeapList[AgentId] {
    alloc := self.heap.Alloc()
    var out := HeapList[AgentId].New(alloc)
    {
        var g := self.room_waiters.Lock()
        defer g.Unlock()
        _ = out.Extend(alloc, g.Ref().waiters.Items()) else {}
        g.Mut().waiters.Clear()
    }
    return out
}

/// Returns a `Send + Share` handle allowing another task or foreign OS thread to push messages or interrupts.
export AgentInbox.Sender(&self, id: AgentId, slot: &AgentSlot): InboxSender from self, slot {
    return InboxSender(
        id: id,
        slot: slot,
        inbox: self,
    )
}

/// Releases the underlying MPSC queue and drains any remaining unconsumed messages.
/// Precondition: `slot.CloseUsers()` has completed and no concurrent producer or consumer accesses the inbox.
export AgentInbox.Close(self) {
    AgentInbox(
        heap,
        queue,
        in_queued_bytes,
        queue_limit,
        pending_count,
        room_waiters,
        ready_sig,
        a24_stress,
        delay_seed,
        hard_deadline_fired,
    ) := self
    _ = in_queued_bytes
    _ = queue_limit
    _ = pending_count
    _ = ready_sig
    _ = a24_stress
    _ = delay_seed
    _ = hard_deadline_fired
    alloc := heap.Alloc()
    RoomWaiterBuf(waiters) := room_waiters.Into()
    waiters.Free(alloc)
    queue.CloseEach(fn(env: InboxEnvelope) {
        env.Free(alloc)
    })
}

/// Shareable handle for pushing messages and interrupt pokes into an agent's inbox through `users` refcounting.
export view struct InboxSender {
    id: AgentId
    slot: &AgentSlot
    inbox: &AgentInbox
}

/// Pushes `msg` into the target agent's inbox under the `users` guard, enforcing `queue_limit`,
/// and calls `Waker.Wake` on the target slot before releasing `users`.
export InboxSender.Push(&self, msg: InboxMessage): InboxPushStatus {
    rec := InboxRecord.Empty(self.inbox.heap, InboxRecordKind.LoopJob, NewAgentId(0, 0, 0), msg.bytes)
    return self.PushEnvelope(InboxEnvelope(rec: rec, loop_fn: some(msg.run), loop_arg: msg.arg), false)
}

/// Pushes an `InboxRecord` into the target agent's inbox under the `users` guard.
/// Consumes `rec` (releasing it cleanly if rejected or on OOM).
export InboxSender.PushRecord(&self, rec: InboxRecord): InboxPushStatus {
    return self.PushEnvelope(InboxEnvelope(rec: rec, loop_fn: none, loop_arg: 0), false)
}

/// Pushes an `InboxRecord` with optional `"room"` waiter registration on `WouldBlock`.
export InboxSender.PushRecordWithRoom(&self, rec: InboxRecord, notify_room: bool): InboxPushStatus {
    return self.PushEnvelope(InboxEnvelope(rec: rec, loop_fn: none, loop_arg: 0), notify_room)
}

InboxSender.PushEnvelope(&self, env: InboxEnvelope, notify_room: bool): InboxPushStatus {
    alloc := self.inbox.heap.Alloc()
    // acquire; pairs with SetA24Stress release store
    stress := self.inbox.a24_stress.Load(atomic.Acquire)
    if (stress & StressAgentsA24) != 0 {
        // relaxed; PRNG seed diversity for stress delay injection
        s := self.inbox.delay_seed.FetchAdd(0x9E37_79B9_7F4A_7C15, atomic.Relaxed)
        _ = A24DelayStep(stress, s)
    }
    count := self.slot.TryAcquireUser(self.id.signifier) else {
        InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
        rec.Free(alloc)
        return InboxPushStatus.Closed
    }
    defer count.Release()

    if (stress & StressAgentsA24) != 0 {
        // relaxed; PRNG seed diversity for stress delay injection
        s2 := self.inbox.delay_seed.FetchAdd(0x9E37_79B9_7F4A_7C15, atomic.Relaxed)
        _ = A24DelayStep(stress, s2)
    }

    msg_bytes := env.rec.accounted_bytes
    sender_id := env.rec.sender
    if msg_bytes == 0 && env.rec.kind == InboxRecordKind.HostPost {
        lim := self.inbox.QueueLimit()
        // acquire; pairs with AcqRel CAS/SatSubU64 on in_queued_bytes
        cur := self.inbox.in_queued_bytes.Load(atomic.Acquire)
        if lim == 0 || cur >= lim {
            InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
            rec.Free(alloc)
            return InboxPushStatus.WouldBlock
        }
    } else if msg_bytes > 0 {
        // Reserve in_queued_bytes before pushing so concurrent senders never exceed queue_limit.
        var reserved := false
        for {
            lim := self.inbox.QueueLimit()
            // acquire; pairs with AcqRel CAS/SatSubU64 on in_queued_bytes
            cur := self.inbox.in_queued_bytes.Load(atomic.Acquire)
            if cur > lim || msg_bytes > (lim -% cur) {
                if notify_room && sender_id.signifier != 0 {
                    if self.inbox.TryRegisterRoomWaiterOrShouldRetry(sender_id, msg_bytes, lim) {
                        continue
                    }
                }
                InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
                rec.Free(alloc)
                return InboxPushStatus.WouldBlock
            }
            next := cur +% msg_bytes
            // acq_rel; pairs with MoveInbox SatSubU64 and concurrent Push CAS
            cas := self.inbox.in_queued_bytes.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
            if cas.ok {
                reserved = true
                break
            }
        }
        _ = reserved
    }

    // acq_rel; pairs with MoveInbox/Teardown SatSubU64 and PendingCount Acquire loads
    _ = self.inbox.pending_count.FetchAdd(1, atomic.AcqRel)
    self.inbox.queue.Push(env) else {
        _ = SatSubU64(&self.inbox.pending_count, 1)
        if msg_bytes > 0 {
            _ = SatSubU64(&self.inbox.in_queued_bytes, msg_bytes)
        }
        env.Free(alloc)
        return InboxPushStatus.OutOfMemory
    }
    self.slot.WakePark()
    return InboxPushStatus.Ok
}

/// Raises interrupt `bits` on the target agent's poke record, counted by `poke-count`, then wakes its park `Waker`,
/// all under one `users` count (`trusted.AgentGate.Poke`). False when
/// the slot is closed or reused. Never `Defer`'s route: it is the setters' (the watchdog's, `terminate`'s, the host's).
export InboxSender.PokeInterrupt(&self, bits: u32): bool {
    var s := sync.EngineSync.New()
    return self.slot.Gate().Poke(mut s, self.id.signifier, bits & InterruptAllBits)
}

/// Records that the agent's hard deadline passed: the watchdog calls it before its `TERM` poke
/// (`FireDeadlines`), so the agent ends with exit reason `Deadline`. Safe from any task.
export InboxSender.NoteHardDeadline(&self) {
    // release; pairs with EndOnTerm's acquire load, which follows the take of the TERM poked after this
    self.inbox.hard_deadline_fired.Store(1, atomic.Release)
}

/// Per-agent event loop owning the agent record, task queue, microtask queue, and timer min-heap
/// over the agent's views of its block.
export view struct AgentLoop {
    /// Mutable agent record (lifecycle state, flags, hooks, and counters).
    export rec: AgentRecord
    // The agent's views of its block: its Cx, poke record, tail and poke counts.
    ag: trusted.Agent
    slot: &AgentSlot
    inbox: &AgentInbox
    tasks: coll.Deque[AgentJob]
    on_record_fn: ?fn(mut AgentLoop, InboxRecord): JobStatus
    microtasks: coll.Deque[MicrotaskJob]
    timers: coll.PriorityQueue[TimerEntry]
    next_timer_seq: u64
    tasks_run: u64
    microtasks_run: u64
    timers_fired: u64
    after_task_fn: ?fn(mut AgentLoop)
    // Per-agent tracked WaiterTable bucket list for teardown unlinking.
    bucket_list: AgentBucketList
    // Per-agent held Atomics.Mutex cage indexes + teardown context.
    held_mutexes: HeldMutexList
    parking_table: ?&WaiterTable
    mutex_cage: ?&cage.Cage
    mutex_reg: ?&AgentRegistry
    mutex_policy: MutexPolicy
    // Optional teardown hooks (leave epoch/collector, release private heap / verification check).
    leave_epoch_fn: ?fn(u64): void
    leave_epoch_ctx: u64
    release_heap_fn: ?fn(u64): void
    release_heap_ctx: u64
    // The soft deadline's RangeError was thrown once per agent; a later SOFT is answered and dropped.
    soft_thrown: bool
    // In-job guard flag: true while a job or a microtask checkpoint is running (`RunJob`, `MicrotaskCheckpoint`).
    // Kept on AgentLoop rather than Cx because only this loop reads it, while `cx.entry_top` tracks activation entries.
    in_job: bool
    // Optional deterministic replay hook table.
    replay_hooks: ?exec_rt.ClusterReplayHooks
    replay_seq: u64
}

/// Creates a new AgentLoop ready to run on the agent's task, over the views of the agent's block (`AgentBlock.Split`):
/// records the agent's slot index in its Cx, installs the record's `yield` hook in the tail so Ray's polls yield
/// through it, and turns `poke-count` on when the Cx's stress bits ask for it.
export AgentLoop.New(
    a: &Arena,
    rec: AgentRecord,
    ag: trusted.Agent,
    slot: &AgentSlot,
    inbox: &AgentInbox,
): AgentLoop from a, rec, ag, slot, inbox {
    var views := ag
    views.CxMut().agent_id = rec.id.slot
    views.TailMut().SetYieldHook(rec.hooks.ctx, rec.hooks.yield_fn)
    if (views.Cx().stress & StressPokeCount) != 0 {
        views.CountPokes()
    }
    return AgentLoop(
        rec: rec,
        ag: views,
        slot: slot,
        inbox: inbox,
        tasks: coll.Deque[AgentJob].New(a),
        on_record_fn: none,
        microtasks: coll.Deque[MicrotaskJob].New(a),
        timers: coll.PriorityQueue[TimerEntry].New(a),
        next_timer_seq: 1,
        tasks_run: 0,
        microtasks_run: 0,
        timers_fired: 0,
        after_task_fn: none,
        bucket_list: AgentBucketList.New(a),
        held_mutexes: HeldMutexList.New(a),
        parking_table: none,
        mutex_cage: none,
        mutex_reg: none,
        mutex_policy: MutexPolicy.Barging,
        leave_epoch_fn: none,
        leave_epoch_ctx: 0,
        release_heap_fn: none,
        release_heap_ctx: 0,
        soft_thrown: false,
        in_job: false,
        replay_hooks: none,
        replay_seq: 0,
    )
}

/// Returns a mutable reference to this agent's tracked waiter-table bucket list (`04 11.3`, `17 step 4`).
export AgentLoop.BucketListMut(mut self): mut AgentBucketList from self {
    return mut self.bucket_list
}

/// Returns a mutable reference to this agent's held-mutex list.
export AgentLoop.HeldMutexesMut(mut self): mut HeldMutexList from self {
    return mut self.held_mutexes
}

/// Attaches cluster parking table for teardown cleanup.
export AgentLoop.SetMutexParkingTable(mut self, parking: ?&WaiterTable into self) {
    self.parking_table = parking
}

/// Attaches cluster cage for teardown mutex release.
export AgentLoop.SetMutexCage(mut self, c: ?&cage.Cage into self) {
    self.mutex_cage = c
}

/// Attaches cluster registry and mutex policy for teardown mutex release.
export AgentLoop.SetMutexRegistry(mut self, reg: ?&AgentRegistry into self, policy: MutexPolicy) {
    self.mutex_reg = reg
    self.mutex_policy = policy
}

/// Attaches optional step-1b (leave epoch/collector) and step-9 (release private heap / `A46`) teardown hooks.
export AgentLoop.SetTeardownHooks(
    mut self,
    leave_fn: ?fn(u64): void,
    leave_ctx: u64,
    heap_fn: ?fn(u64): void,
    heap_ctx: u64,
) {
    self.leave_epoch_fn = leave_fn
    self.leave_epoch_ctx = leave_ctx
    self.release_heap_fn = heap_fn
    self.release_heap_ctx = heap_ctx
}

/// Installs an optional callback run at the end of every task turn (`ClearKeptObjects`).
export AgentLoop.SetAfterTaskHook(mut self, hook: ?fn(mut AgentLoop)) {
    self.after_task_fn = hook
}

/// Installs an optional handler invoked for each non-job `InboxRecord` moved from the inbox.
export AgentLoop.SetOnRecordHook(mut self, hook: ?fn(mut AgentLoop, InboxRecord): JobStatus) {
    self.on_record_fn = hook
}

/// Installs or clears optional deterministic replay hooks on this `AgentLoop`.
export AgentLoop.SetReplayHooks(mut self, hooks: ?exec_rt.ClusterReplayHooks) {
    self.replay_hooks = hooks
}

/// Appends a job to the agent's FIFO task queue.
export AgentLoop.EnqueueTask(mut self, run: fn(mut AgentLoop, u64): JobStatus, arg: u64): OutOfMemory!void {
    try self.tasks.Push(AgentJob(run: run, arg: arg))
}

/// Appends a microtask to the agent's FIFO microtask queue.
export AgentLoop.EnqueueMicrotask(mut self, run: fn(mut AgentLoop, u64): JobStatus, arg: u64): OutOfMemory!void {
    try self.microtasks.Push(MicrotaskJob(run: run, arg: arg))
}

/// Schedules a timer callback to fire at monotonic timestamp `fire_at_ns`.
export AgentLoop.ScheduleTimer(
    mut self,
    fire_at_ns: u64,
    run: fn(mut AgentLoop, u64): JobStatus,
    arg: u64,
): OutOfMemory!void {
    seq := self.next_timer_seq
    self.next_timer_seq +%= 1
    try self.timers.Push(TimerEntry(
        fire_at_ns: fire_at_ns,
        seq: seq,
        job: AgentJob(run: run, arg: arg),
    ))
}

/// Returns the earliest pending timer deadline in nanoseconds, or `none` if no timer is pending.
export AgentLoop.EarliestTimerNs(&self): ?u64 {
    if top := self.timers.Peek() {
        return some(top.fire_at_ns)
    }
    return none
}

/// Invokes the scheduler `now` hook (monotonic nanoseconds without Io).
export AgentLoop.Now(&self): u64 {
    f := self.rec.hooks.now_fn
    return f(self.rec.hooks.ctx)
}

/// The agent's Cx.
export AgentLoop.Cx(&self): &cx.Cx from self {
    return self.ag.Cx()
}

/// The agent's Cx, exclusive.
export AgentLoop.CxMut(mut self): mut cx.Cx from self {
    return self.ag.CxMut()
}

/// The agent's views of its block, re-lent from one `mut self` borrow: passed by value to interrupt hooks
/// and Ray entries.
export AgentLoop.Views(mut self): trusted.Agent from self {
    return self.ag.Lend()
}

/// The block's `poke-count` counts; they move only while the counting hook is on.
export AgentLoop.PokeCounts(&self): &trusted.PokeCounts from self {
    return self.ag.Counts()
}

/// True once the agent has taken `TERM`, on any route (the sticky terminate bit).
export AgentLoop.Terminated(&self): bool {
    return self.ag.Tail().Terminated()
}

/// The number of yields made through the agent's `yield` hook, the event loop's and Ray's alike.
export AgentLoop.YieldCount(&self): u64 {
    return self.ag.Tail().YieldCount()
}

/// Yields the carrier for one turn through the scheduler `yield` hook, counted in the agent tail;
/// not ECMA-262's Yield.
export AgentLoop.YieldTurn(mut self) {
    _ = self.ag.TailMut().Yield()
}

/// Parks the agent on its slot's `runtime.Waker` with optional `deadline_ns`.
/// Under `StressAgentsA22`, stores a spurious `Wake` permit before
/// parking so wait loops must re-check their real condition.
export AgentLoop.Park(mut self, deadline_ns: ?u64): ParkResult {
    self.rec.park_count += 1
    a22 := (self.ag.Cx().stress & StressAgentsA22) != 0
    if a22 {
        self.rec.spurious_wake_count += 1
        self.slot.WakePark()
    }
    f := self.rec.hooks.park_fn
    res := f(self.rec.hooks.ctx, self.slot.ParkWaker(), deadline_ns)
    if a22 && res == ParkResult.Woken {
        // Avoid starving sibling tasks on single-carrier schedules (MK_CARRIERS=1) when the spurious
        // wake permit skips OS suspension in Waker.Wait.
        self.YieldTurn()
    }
    return res
}

/// Handles pending interrupts on the event loop's turn and after every `park`, executing
/// `yield` on every poll when `StressAgentsA21` is enabled.
export AgentLoop.HandleInterrupts(mut self): JobStatus {
    self.rec.poll_count += 1
    if (self.ag.Cx().stress & StressAgentsA21) != 0 {
        self.YieldTurn()
    }
    // A hook dropped a poll's `Term`, or Ray's poll took `TERM` (`HandleAtPoll`): once the sticky bit is set no turn
    // runs.
    if self.Terminated() {
        self.MarkTerminated()
        return JobStatus.Term
    }
    // Tests `AnyPending` first (as a job's poll does) so the take's three seq_cst accesses
    // (a store and two exchanges) run only when a bit is pending, and an all-ones `native_limit` with nothing pending
    // still exercises the spurious slow path. After a park a zero here is never stale for the wake that ended it: a
    // setter's `or` precedes its `Wake`, whose seq_cst store publishes it to the `Wait` it ends;
    // a setter whose `or` lands after this test leaves its wake pending, so the next park returns at once.
    if !self.AnyPending() {
        return JobStatus.Continue
    }
    return self.HandleTaken(PollSite.Idle)
}

/// A job's interrupt poll, as Ray's and the builtins' polls run it: the fast path is a
/// relaxed load of the poke record's `interrupt` and a predictable branch; the handling is out of line.
export AgentLoop.Poll(mut self): JobStatus {
    if !self.AnyPending() {
        return JobStatus.Continue
    }
    return self.PollSlow()
}

// The polls' pending test: one relaxed load of the poke record's `interrupt`.
AgentLoop.AnyPending(&self): bool {
    return self.ag.Pending()
}

// The poll's slow path, kept out of `Poll` so the fast path stays a load and a branch.
AgentLoop.PollSlow(mut self): JobStatus {
    self.rec.poll_count += 1
    return self.HandleTaken(PollSite.Job)
}

// Takes every pending bit and handles them in priority order at `site`: TERM first and alone, then
// the rest; the bits the site cannot act on go back through `Defer`. Called after the pending test, and only the
// agent takes, so the take is nonzero. Once the sticky bit is set every take answers `Term` and acts on nothing it got.
AgentLoop.HandleTaken(mut self, site: PollSite): JobStatus {
    var s := sync.EngineSync.New()
    d := Dispose(self.ag.Take(mut s), site, self.rec.c_frame_depth > 0)
    if d.term || self.Terminated() {
        // Teardown begins at this poll: the caller breaks out to `Teardown`.
        self.MarkTerminated()
        return JobStatus.Term
    }
    if (d.act & InterruptYieldBit) != 0 {
        self.YieldTurn()
    }
    // SOFT acts only at a job's poll (`Dispose` defers it at Idle): the first one throws a catchable RangeError
    // into the job.
    exc := (d.act & InterruptSoftBit) != 0 && !self.soft_thrown
    if exc {
        self.soft_thrown = true
        var h := roots.Heap.Of(mut self.ag)
        _ = exec_rt.ThrowRangeError(mut h, "soft deadline passed")
    }
    // Any remaining handled bits (`GC`, `MEMORY`, `HOST`, `DEBUG`, `SAMPLE`, `STEP`) are answered by the take.
    if d.deferred != 0 {
        _ = self.ag.Defer(mut s, d.deferred)
    }
    return if exc { JobStatus.Exc } else { JobStatus.Continue }
}

// The agent ends on `TERM`: sets the sticky terminate bit and, unless an earlier step recorded a reason, the exit
// reason, `Deadline` when the watchdog fired the hard deadline. Every route that ends the agent on `TERM` (a
// take, a job's returned `Term`, Ray's poll through `HandleAtPoll`) comes through here.
AgentLoop.MarkTerminated(mut self) {
    self.ag.TailMut().MarkTerminated()
    if self.rec.exit_reason == ExitReason.Returned {
        // acquire; pairs with NoteHardDeadline's release store
        deadline := self.inbox.hard_deadline_fired.Load(atomic.Acquire) != 0
        self.rec.exit_reason = if deadline { ExitReason.Deadline } else { ExitReason.Terminated }
    }
}

/// Drains all available messages from the MPSC inbox into the agent's FIFO task queue.
export AgentLoop.MoveInbox(mut self): bool {
    var in_prog_spins := 0
    alloc := self.inbox.heap.Alloc()
    for {
        match self.inbox.queue.Pop() {
            .Item(val: env) {
                in_prog_spins = 0
                _ = SatSubU64(&self.inbox.pending_count, 1)
                InboxEnvelope(rec, loop_fn, loop_arg) := env
                b := rec.accounted_bytes
                if b > 0 {
                    _ = SatSubU64(&self.inbox.in_queued_bytes, b)
                }
                if lf := loop_fn {
                    rec.Free(alloc)
                    self.tasks.Push(AgentJob(run: lf, arg: loop_arg)) else {
                        return false
                    }
                } else if hook := self.on_record_fn {
                    st := hook(self, rec)
                    if st == JobStatus.Term {
                        self.MarkTerminated()
                        return true
                    }
                } else {
                    hf := rec.host_fn
                    hc := rec.host_ctx
                    rec.Free(alloc)
                    if f := hf {
                        f(hc)
                    }
                }
            }
            .InProgress {
                in_prog_spins += 1
                if in_prog_spins < 64 {
                    atomic.Pause()
                } else {
                    in_prog_spins = 0
                    self.YieldTurn()
                }
            }
            .Empty {
                return true
            }
        }
    }
}

/// Moves all timers whose deadline `<= now_ns` from the timer min-heap into the FIFO task queue (04-agents.md 12.3).
/// When `replay_hooks` is installed, gates each firing via `before_deliver` and logs via `on_event`.
export AgentLoop.FireTimers(mut self, now_ns: u64): bool {
    for {
        top := self.timers.Peek() else {
            return true
        }
        if top.fire_at_ns > now_ns {
            return true
        }
        if rh := self.replay_hooks {
            var ev := exec_rt.ReplayEvent(
                seq: 0,
                agent_id: self.rec.id.slot +% 1,
                kind: exec_rt.ReplayEventKind.TimerFire,
                logical_id: top.seq,
                payload_hash: exec_rt.HashReplayU64(top.fire_at_ns, top.job.arg),
            )
            dec := rh.BeforeDeliver(ev)
            if dec == exec_rt.ReplayDecision.Defer {
                return true
            }
            popped := self.timers.Pop() else {
                return true
            }
            if dec == exec_rt.ReplayDecision.Abort {
                continue
            }
            self.timers_fired += 1
            self.tasks.Push(popped.job) else {
                return false
            }
            self.replay_seq = self.replay_seq +% 1
            ev.seq = self.replay_seq
            rh.OnEvent(ev)
            continue
        }
        popped := self.timers.Pop() else {
            return true
        }
        self.timers_fired += 1
        self.tasks.Push(popped.job) else {
            return false
        }
    }
}

// Re-entrancy check: a job or a checkpoint starts only with no job running and no activation live, so it is
// never re-entered from inside one. Reads both words: the loop's in-job flag and `cx.entry_top`. Only Run's
// turn calls `RunJob` and `MicrotaskCheckpoint`, each after the last one returned, and no Mk activation outlives the job
// that entered it, so both are clear here.
AgentLoop.EnterJob(mut self) {
    // INVARIANT JOB: Run's turn enters one job at a time, and an activation's entry record is popped before it returns.
    Assert(!self.in_job && self.ag.Cx().entry_top == 0)
    self.in_job = true
}

/// True while a job or a microtask checkpoint runs.
export AgentLoop.InsideJob(&self): bool {
    return self.in_job
}

/// Executes a single task job to completion, enforcing non-reentrancy. A returned `Term` sets the
/// agent's sticky terminate bit.
export AgentLoop.RunJob(mut self, job: AgentJob): JobStatus {
    self.EnterJob()
    defer {
        self.in_job = false
    }
    f := job.run
    self.tasks_run += 1
    st := f(self, job.arg)
    return self.JobEnded(st)
}

// What a job or microtask returned. A returned `Term`, or a `TERM` Ray's poll took (HandleAtPoll sets the sticky bit
// through the views) that the job then dropped, ends the agent here.
AgentLoop.JobEnded(mut self, st: JobStatus): JobStatus {
    if st == JobStatus.Term || self.Terminated() {
        self.MarkTerminated()
        return JobStatus.Term
    }
    return st
}

/// Drains the agent's microtask queue to empty in FIFO order, enforcing non-reentrancy. A returned `Term`
/// sets the agent's sticky terminate bit, and once it is set the checkpoint answers `Term` and runs nothing more.
export AgentLoop.MicrotaskCheckpoint(mut self): JobStatus {
    self.EnterJob()
    defer {
        self.in_job = false
    }
    for {
        // No microtask runs once the sticky bit is set, whether the job before the checkpoint or a microtask dropped
        // a poll's `Term`.
        if self.Terminated() {
            self.MarkTerminated()
            return JobStatus.Term
        }
        mt := self.microtasks.PopFront() else {
            return JobStatus.Continue
        }
        f := mt.run
        self.microtasks_run += 1
        st := f(self, mt.arg)
        if self.JobEnded(st) == JobStatus.Term {
            return JobStatus.Term
        }
    }
}

/// Runs end-of-turn cleanup after each task and its microtask checkpoint.
export AgentLoop.AfterTask(mut self) {
    if hook := self.after_task_fn {
        hook(self)
    }
}

/// Returns true iff the agent has `keepAlive == false`, no `onmessage` handler, no queued/pending work,
/// and no unsettled `waitAsync` or outbound `agent.call` replies.
export AgentLoop.ShouldExit(&self): bool {
    if self.rec.keep_alive || self.rec.has_onmessage {
        return false
    }
    if self.tasks.Len() > 0 || self.microtasks.Len() > 0 || self.timers.Len() > 0 || self.inbox.QueuedBytes() > 0 || self.inbox.PendingCount() > 0 {
        return false
    }
    if self.rec.pending_wait_async > 0 || self.rec.pending_calls > 0 {
        return false
    }
    return true
}

/// Moves the agent from a parked/starting state to Running, waiting for any active collector helper
/// claim (`SlotClaimedBit`) to clear before executing script.
export AgentLoop.TransitionToRunning(mut self): bool {
    var spins := 0
    for {
        if self.slot.SetRunning(self.Now()) {
            self.rec.state = AgentState.Running
            return true
        }
        st := self.slot.ReadState()
        if st != AgentState.Starting && st != AgentState.Idle && st != AgentState.Blocked && st != AgentState.Running {
            return false
        }
        spins += 1
        if spins < 64 {
            atomic.Pause()
        } else {
            spins = 0
            self.YieldTurn()
        }
    }
}

/// Terminates immediately while `Starting` before reaching the event loop.
export AgentLoop.FinishOnTermDuringStartWith(mut self, wt: ?&WaiterTable, sink: ?&AgentTraceSink): ExitRecord {
    EmitAgentTraceEvent(sink, self.rec.id, AgentTraceSpawn, self.rec.id.cluster)
    _ = self.HandleInterrupts()
    self.MarkTerminated()
    return self.TeardownWith(wt, sink)
}

/// Terminates immediately while `Starting` without attached WaiterTable/TraceSink.
export AgentLoop.FinishOnTermDuringStart(mut self): ExitRecord {
    return self.FinishOnTermDuringStartWith(none, none)
}

/// Runs the agent's event loop with attached cluster `WaiterTable` and `AgentTraceSink`.
export AgentLoop.RunWith(mut self, wt: ?&WaiterTable, sink: ?&AgentTraceSink): ExitRecord {
    EmitAgentTraceEvent(sink, self.rec.id, AgentTraceSpawn, self.rec.id.cluster)
    if self.AnyPending() || self.Terminated() {
        if self.HandleInterrupts() == JobStatus.Term {
            return self.TeardownWith(wt, sink)
        }
    }
    _ = self.slot.SetStartingToIdle()
    self.rec.state = AgentState.Idle
    for {
        if self.HandleInterrupts() == JobStatus.Term {
            break
        }
        if !self.MoveInbox() {
            self.rec.exit_reason = ExitReason.Memory
            break
        }
        if self.Terminated() {
            break
        }
        if !self.FireTimers(self.Now()) {
            self.rec.exit_reason = ExitReason.Memory
            break
        }
        if job := self.tasks.PopFront() {
            if !self.TransitionToRunning() {
                break
            }
            // Either ends on `Term` with the sticky bit set; a job that dropped a poll's `Term` ends at the checkpoint,
            // which runs nothing once the bit is set.
            if self.RunJob(job) == JobStatus.Term || self.MicrotaskCheckpoint() == JobStatus.Term {
                break
            }
            self.AfterTask()
            continue
        }
        if self.ShouldExit() {
            self.rec.exit_reason = ExitReason.Returned
            break
        }
        _ = self.slot.SetIdle()
        self.rec.state = AgentState.Idle
        _ = self.Park(self.EarliestTimerNs())
        if self.HandleInterrupts() == JobStatus.Term {
            break
        }
    }
    return self.TeardownWith(wt, sink)
}

/// Runs the agent's event loop in turn order until exit or TERM.
export AgentLoop.Run(mut self): ExitRecord {
    return self.RunWith(none, none)
}
