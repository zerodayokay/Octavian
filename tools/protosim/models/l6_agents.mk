// Why: Simulates agent concurrency protocols (`A14/A14b`, `A24`, `A25`, `A39`, and `CT11.7` interrupt/limit Dekker) over `oct_base.sync`.
// What: `A14MutexRace`, `NewA14MutexRace`, `A24UsersRace`, `NewA24UsersRace`, `A25ClaimsRace`, `NewA25ClaimsRace`, `A39WaiterRace`, `NewA39WaiterRace`, `Ct117PokeRace`, and `NewCt117PokeRace`.
// How: Each `Step` issues at most one shared-memory `oct_base.sync` operation so `verify.Explore` and `verify.Sweep` can observe every interleaving and catch planted ordering bugs.

import oct_base.sync
import oct_exec.agents
import oct_heap.trusted
import oct_heap.verify
import std.atomic

// ---------------------------------------------------------------------------
// 1. A14 / A14b: Atomics.Mutex lock word + parking-bit handoff (`"A14 A14b mutex"`)
// ---------------------------------------------------------------------------

/// Scheduler-driven A14/A14b `Atomics.Mutex` lock-word and parked-bit handoff simulation.
/// Drives `oct_exec.agents.SimLoadLockWord`, `SimCasLockWord`, and `SimStoreLockWord` across 2 contending lockers.
export view struct A14MutexRace {
    lock_word: [1]atomic.Atomic[u64]
    pc: [2]u8
    observed: [2]u64
    parked: [2]bool
    in_cs: u32
    max_in_cs: u32
    acquires: u32
    wakes_missed: u32
    broken: bool
}

/// Constructs a fresh A14/A14b mutex protocol simulation (`broken` plants a plain `Store(0)` unlock losing a parked waiter).
export NewA14MutexRace(broken: bool): A14MutexRace {
    return A14MutexRace(
        lock_word: [atomic.Atomic[u64].New(0)],
        pc: [0; 2],
        observed: [0; 2],
        parked: [false; 2],
        in_cs: 0,
        max_in_cs: 0,
        acquires: 0,
        wakes_missed: 0,
        broken: broken,
    )
}

impl verify.Protocol for A14MutexRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed; scheduler runs Reset alone before any task step
        self.lock_word[0].Store(0, atomic.Relaxed)
        self.pc = [0; 2]
        self.observed = [0; 2]
        self.parked = [false; 2]
        self.in_cs = 0
        self.max_in_cs = 0
        self.acquires = 0
        self.wakes_missed = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        t := Cast[int](task)
        other := 1 - t
        st := self.pc[t]
        if st == 0 {
            // Fast-path acquire: CAS 0 -> LockBitLocked.
            cas := agents.SimCasLockWord(mut *s, self.lock_word[..], 0, 0, agents.LockBitLocked)
            if cas.ok {
                self.in_cs = self.in_cs +% 1
                if self.in_cs > self.max_in_cs {
                    self.max_in_cs = self.in_cs
                }
                self.acquires = self.acquires +% 1
                self.pc[t] = 3
            } else {
                self.observed[t] = cas.prev
                self.pc[t] = 1
            }
            return false
        }
        if st == 1 {
            // Contended slow path: publish LockBitParked if still locked, or retry fast acquire if unlocked.
            cur := self.observed[t]
            if (cur & agents.LockBitLocked) == 0 {
                self.pc[t] = 0
                return false
            }
            want := cur | agents.LockBitParked
            cas := agents.SimCasLockWord(mut *s, self.lock_word[..], 0, cur, want)
            if cas.ok {
                self.parked[t] = true
                self.pc[t] = 2
            } else {
                self.observed[t] = cas.prev
            }
            return false
        }
        if st == 2 {
            // Parked waiting for unlocker wake (re-checks lock word only once unparked).
            if self.parked[t] {
                _ = agents.SimLoadLockWord(mut *s, self.lock_word[..], 0)
                if self.pc[other] == 5 {
                    // Other task already exited without waking this parked waiter: lost wake!
                    self.wakes_missed = self.wakes_missed +% 1
                    self.pc[t] = 5
                    return true
                }
                return false
            }
            self.pc[t] = 0
            return false
        }
        if st == 3 {
            // Leave critical section and read lock word before unlocking.
            self.in_cs = self.in_cs -% 1
            if self.broken {
                // Planted fault: unconditional Store(0) drops LockBitParked without waking the parked waiter.
                agents.SimStoreLockWord(mut *s, self.lock_word[..], 0, 0)
                self.pc[t] = 5
                return true
            }
            self.observed[t] = agents.SimLoadLockWord(mut *s, self.lock_word[..], 0)
            self.pc[t] = 4
            return false
        }
        if st == 4 {
            // Unlock CAS: clear LockBit (and ParkedBit if waking the parked peer).
            cur := self.observed[t]
            cas := agents.SimCasLockWord(mut *s, self.lock_word[..], 0, cur, 0)
            if !cas.ok {
                self.observed[t] = cas.prev
                return false
            }
            if (cur & agents.LockBitParked) != 0 {
                self.parked[other] = false
            }
            self.pc[t] = 5
            return true
        }
        return true
    }

    Check(&self): u32 {
        if self.max_in_cs > 1 {
            return 1
        }
        if self.wakes_missed > 0 || self.acquires != 2 {
            return 2
        }
        // relaxed; scheduler runs Check alone after all tasks finished
        if self.lock_word[0].Load(atomic.Relaxed) != 0 {
            return 3
        }
        return 0
    }
}

// ---------------------------------------------------------------------------
// 2. A24: Cross-thread `users` count close + drain vs concurrent access (`"A24 users"`)
// ---------------------------------------------------------------------------

const A24OccupantSig: u64 = 0x0001_0000_0000_0007

/// Scheduler-driven A24 `users` refcount and teardown drain simulation.
/// Drives `oct_exec.agents.UsersWord` across 2 concurrent cross-thread readers and 1 teardown/reclaim task.
export view struct A24UsersRace {
    word: agents.UsersWord
    poisoned: atomic.Atomic[u32]
    pc: [3]u8
    loaded_users: [2]u64
    poison_reads: u32
    broken: bool
}

/// Constructs a fresh A24 `users` simulation (`broken` poisons the occupant before `IsDrainedWith` sees count == 0).
export NewA24UsersRace(broken: bool): A24UsersRace {
    var w := agents.UsersWord.New()
    var es := sync.EngineSync.New()
    w.PublishSignifierWith(mut es, A24OccupantSig)
    return A24UsersRace(
        word: w,
        poisoned: atomic.Atomic[u32].New(0),
        pc: [0; 3],
        loaded_users: [0; 2],
        poison_reads: 0,
        broken: broken,
    )
}

A24UsersRace.ReaderStep(mut self, s: mut verify.SimSync, r: int): bool {
    st := self.pc[r]
    if st == 0 {
        // Step 1: Acquire-load users word.
        u := self.word.StepLoadUsers(mut *s)
        if (u & agents.Users64ClosedBit) != 0 {
            self.pc[r] = 5
            return true
        }
        self.loaded_users[r] = u
        self.pc[r] = 1
        return false
    }
    if st == 1 {
        // Step 2: Check signifier before CAS.
        if self.word.StepLoadSignifier(mut *s) != A24OccupantSig {
            self.pc[r] = 5
            return true
        }
        self.pc[r] = 2
        return false
    }
    if st == 2 {
        // Step 3: CAS users -> users + 1.
        cas := self.word.StepTryInc(mut *s, self.loaded_users[r])
        if !cas.ok {
            self.pc[r] = 0
            return false
        }
        self.pc[r] = 3
        return false
    }
    if st == 3 {
        // Step 4: Read occupant memory under held `users` count; must never observe poisoned/freed memory.
        // acquire; pairs with teardown poison store
        if sync.Load32(mut *s, &self.poisoned, atomic.Acquire) != 0 {
            self.poison_reads = self.poison_reads +% 1
        }
        self.pc[r] = 4
        return false
    }
    if st == 4 {
        // Step 5: Release `users` count.
        _ = self.word.ReleaseWith(mut *s)
        self.pc[r] = 5
        return true
    }
    return true
}

A24UsersRace.TeardownStep(mut self, s: mut verify.SimSync): bool {
    st := self.pc[2]
    if st == 0 {
        // Teardown step 3a: set Users64ClosedBit.
        _ = self.word.CloseWith(mut *s)
        self.pc[2] = if self.broken { 2 } else { 1 }
        return false
    }
    if st == 1 {
        // Teardown step 3b: wait for users count to reach 0.
        if !self.word.IsDrainedWith(mut *s) {
            return false
        }
        self.pc[2] = 2
        return false
    }
    if st == 2 {
        // Teardown step 3c: free/poison occupant record.
        // release; pairs with reader acquire check on poisoned
        sync.Store32(mut *s, &self.poisoned, 1, atomic.Release)
        self.pc[2] = 3
        return false
    }
    if st == 3 {
        // Reclaim: clear signifier once drained.
        _ = self.word.ClearSignifierWith(mut *s, A24OccupantSig)
        self.pc[2] = 4
        return true
    }
    return true
}

impl verify.Protocol for A24UsersRace {
    Tasks(&self): u32 {
        return 3
    }

    Reset(mut self) {
        var es := sync.EngineSync.New()
        self.word = agents.UsersWord.New()
        self.word.PublishSignifierWith(mut es, A24OccupantSig)
        // relaxed; scheduler runs Reset alone before any task step
        self.poisoned.Store(0, atomic.Relaxed)
        self.pc = [0; 3]
        self.loaded_users = [0; 2]
        self.poison_reads = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task < 2 {
            return self.ReaderStep(mut *s, Cast[int](task))
        }
        return self.TeardownStep(mut *s)
    }

    Check(&self): u32 {
        if self.poison_reads > 0 {
            return 1
        }
        var es := sync.EngineSync.New()
        if !self.word.IsClosedWith(mut es) || !self.word.IsDrainedWith(mut es) {
            return 2
        }
        return 0
    }
}

// ---------------------------------------------------------------------------
// 3. A25: Collector helper `SlotClaimedBit` vs agent `Running`/`Terminating` (`"A25 claims"`)
// ---------------------------------------------------------------------------

const StateIdleCode: u32 = 2
const StateRunningCode: u32 = 3
const StateTermCode: u32 = 5

/// Scheduler-driven A25 slot-claim mutual-exclusion simulation.
/// Models `AgentSlot.TryClaim`/`ReleaseClaim` racing `SetRunning` and `TransitionToTerminating`.
export view struct A25ClaimsRace {
    state: atomic.Atomic[u32]
    helper_pc: u8
    agent_pc: u8
    helper_obs: u32
    agent_obs: u32
    helper_scanning: bool
    agent_running: bool
    overlap_violations: u32
    broken: bool
}

/// Constructs a fresh A25 claims simulation (`broken` lets agent enter `Running` while `SlotClaimedBit` is set).
export NewA25ClaimsRace(broken: bool): A25ClaimsRace {
    return A25ClaimsRace(
        state: atomic.Atomic[u32].New(StateIdleCode),
        helper_pc: 0,
        agent_pc: 0,
        helper_obs: 0,
        agent_obs: 0,
        helper_scanning: false,
        agent_running: false,
        overlap_violations: 0,
        broken: broken,
    )
}

A25ClaimsRace.HelperStep(mut self, s: mut verify.SimSync): bool {
    st := self.helper_pc
    if st == 0 {
        // acquire; pairs with agent state transitions
        cur := sync.Load32(mut *s, &self.state, atomic.Acquire)
        code := cur & agents.SlotStateMask
        if code != StateIdleCode || (cur & agents.SlotClaimedBit) != 0 {
            self.helper_pc = 3
            return true
        }
        self.helper_obs = cur
        self.helper_pc = 1
        return false
    }
    if st == 1 {
        // TryClaim CAS: set SlotClaimedBit while still Idle.
        cur := self.helper_obs
        // acq_rel/acquire; pairs with ReleaseClaim and agent transitions
        cas := sync.CompareExchange32(mut *s, &self.state, cur, cur | agents.SlotClaimedBit, atomic.AcqRel, atomic.Acquire)
        if !cas.ok {
            self.helper_pc = 0
            return false
        }
        self.helper_scanning = true
        if self.agent_running {
            self.overlap_violations = self.overlap_violations +% 1
        }
        self.helper_pc = 2
        return false
    }
    if st == 2 {
        // Finish parked scan and ReleaseClaim.
        if self.agent_running {
            self.overlap_violations = self.overlap_violations +% 1
        }
        self.helper_scanning = false
        // acq_rel; pairs with agent state Acquire loads
        _ = sync.FetchAnd32(mut *s, &self.state, ~agents.SlotClaimedBit, atomic.AcqRel)
        self.helper_pc = 3
        return true
    }
    return true
}

A25ClaimsRace.AgentStep(mut self, s: mut verify.SimSync): bool {
    st := self.agent_pc
    if st == 0 {
        // Load state before Idle -> Running.
        // acquire; pairs with TryClaim/ReleaseClaim
        cur := sync.Load32(mut *s, &self.state, atomic.Acquire)
        if !self.broken && (cur & agents.SlotClaimedBit) != 0 {
            return false
        }
        self.agent_obs = cur
        self.agent_pc = 1
        return false
    }
    if st == 1 {
        // CAS Idle -> Running (preserving non-state bits; must not run while helper holds claim).
        cur := self.agent_obs
        desired := (cur & ~agents.SlotStateMask) | StateRunningCode
        // acq_rel/acquire; pairs with helper TryClaim
        cas := sync.CompareExchange32(mut *s, &self.state, cur, desired, atomic.AcqRel, atomic.Acquire)
        if !cas.ok {
            self.agent_pc = 0
            return false
        }
        self.agent_running = true
        if self.helper_scanning {
            self.overlap_violations = self.overlap_violations +% 1
        }
        self.agent_pc = 2
        return false
    }
    if st == 2 {
        // Load state before Running -> Terminating.
        if self.helper_scanning {
            self.overlap_violations = self.overlap_violations +% 1
        }
        self.agent_running = false
        // acquire; pairs with ReleaseClaim
        cur := sync.Load32(mut *s, &self.state, atomic.Acquire)
        if (cur & agents.SlotClaimedBit) != 0 {
            return false
        }
        self.agent_obs = cur
        self.agent_pc = 3
        return false
    }
    if st == 3 {
        cur := self.agent_obs
        desired := (cur & ~agents.SlotStateMask) | StateTermCode
        // acq_rel/acquire; pairs with helper TryClaim
        cas := sync.CompareExchange32(mut *s, &self.state, cur, desired, atomic.AcqRel, atomic.Acquire)
        if !cas.ok {
            self.agent_pc = 2
            return false
        }
        self.agent_pc = 4
        return true
    }
    return true
}

impl verify.Protocol for A25ClaimsRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed; scheduler runs Reset alone before any task step
        self.state.Store(StateIdleCode, atomic.Relaxed)
        self.helper_pc = 0
        self.agent_pc = 0
        self.helper_obs = 0
        self.agent_obs = 0
        self.helper_scanning = false
        self.agent_running = false
        self.overlap_violations = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            return self.HelperStep(mut *s)
        }
        return self.AgentStep(mut *s)
    }

    Check(&self): u32 {
        if self.overlap_violations > 0 {
            return 1
        }
        // relaxed; scheduler runs Check alone after all tasks finished
        final_w := self.state.Load(atomic.Relaxed)
        if (final_w & agents.SlotStateMask) != StateTermCode || (final_w & agents.SlotClaimedBit) != 0 {
            return 2
        }
        return 0
    }
}

// ---------------------------------------------------------------------------
// 4. A39: `Atomics.wait` / `Atomics.notify` lost-wake Dekker protocol (`"A39 waiter"`)
// ---------------------------------------------------------------------------

/// Scheduler-driven A39 `Atomics.wait` vs `Atomics.notify` protocol simulation.
/// Drives `oct_exec.agents.AgentSlot.{OpenWaitWith, CompleteWaitWith, ReadWaitWith}` and bucket-locked wait/notify.
export view struct A39WaiterRace {
    mem: atomic.Atomic[u32]
    bucket_lock: atomic.Atomic[u32]
    slot: agents.AgentSlot
    queued: bool
    waiter_pc: u8
    notifier_pc: u8
    waiter_not_equal: bool
    waiter_saw_notified: bool
    notifier_popped: bool
    broken: bool
}

/// Constructs a fresh A39 waiter simulation (`broken` skips re-checking `mem` under bucket lock -> lost wake).
export NewA39WaiterRace(broken: bool): A39WaiterRace {
    return A39WaiterRace(
        mem: atomic.Atomic[u32].New(0),
        bucket_lock: atomic.Atomic[u32].New(0),
        slot: agents.AgentSlot.New(),
        queued: false,
        waiter_pc: 0,
        notifier_pc: 0,
        waiter_not_equal: false,
        waiter_saw_notified: false,
        notifier_popped: false,
        broken: broken,
    )
}

A39WaiterRace.WaiterStep(mut self, s: mut verify.SimSync): bool {
    st := self.waiter_pc
    if st == 0 {
        // 15.3 step 1: publish wait word `(seq=1, Waiting)`.
        self.slot.OpenWaitWith(mut *s, 1)
        self.waiter_pc = if self.broken { 10 } else { 1 }
        return false
    }
    if st == 10 {
        // Planted bug path: read `mem == 0` BEFORE locking bucket, then enqueue without re-checking under lock.
        // seq_cst; pairs with notifier store
        if sync.Load32(mut *s, &self.mem, atomic.SeqCst) != 0 {
            self.waiter_not_equal = true
            self.waiter_pc = 4
            return true
        }
        self.waiter_pc = 11
        return false
    }
    if st == 11 {
        // Acquire bucket lock and enqueue blindly (broken!).
        // acq_rel/acquire; pairs with bucket unlock
        if !sync.CompareExchange32(mut *s, &self.bucket_lock, 0, 1, atomic.AcqRel, atomic.Acquire).ok {
            return false
        }
        self.queued = true
        self.waiter_pc = 3
        return false
    }
    if st == 1 {
        // 15.3 step 2: acquire bucket lock.
        // acq_rel/acquire; pairs with bucket unlock
        if !sync.CompareExchange32(mut *s, &self.bucket_lock, 0, 1, atomic.AcqRel, atomic.Acquire).ok {
            return false
        }
        self.waiter_pc = 2
        return false
    }
    if st == 2 {
        // 15.3 step 3: SeqCst re-check `mem == expected (0)` WHILE holding bucket lock.
        // seq_cst; pairs with notifier store before bucket lock
        v := sync.Load32(mut *s, &self.mem, atomic.SeqCst)
        if v != 0 {
            self.waiter_not_equal = true
        } else {
            self.queued = true
        }
        self.waiter_pc = 3
        return false
    }
    if st == 3 {
        // 15.3 step 4: release bucket lock.
        // release; pairs with bucket lock CAS
        sync.Store32(mut *s, &self.bucket_lock, 0, atomic.Release)
        self.waiter_pc = 4
        return true
    }
    return true
}

A39WaiterRace.NotifierStep(mut self, s: mut verify.SimSync): bool {
    st := self.notifier_pc
    if st == 0 {
        // 15.5 prerequisite: update shared memory word `mem = 1` before notify.
        // seq_cst; pairs with waiter SeqCst re-check under bucket lock
        sync.Store32(mut *s, &self.mem, 1, atomic.SeqCst)
        self.notifier_pc = 1
        return false
    }
    if st == 1 {
        // 15.5 step 1: acquire bucket lock and unlink waiter if present.
        // acq_rel/acquire; pairs with bucket unlock
        if !sync.CompareExchange32(mut *s, &self.bucket_lock, 0, 1, atomic.AcqRel, atomic.Acquire).ok {
            return false
        }
        if self.queued {
            self.queued = false
            self.notifier_popped = true
        }
        self.notifier_pc = 2
        return false
    }
    if st == 2 {
        // 15.5 step 2: release bucket lock before completing wait word.
        // release; pairs with bucket lock CAS
        sync.Store32(mut *s, &self.bucket_lock, 0, atomic.Release)
        self.notifier_pc = if self.notifier_popped { 3 } else { 4 }
        return !self.notifier_popped
    }
    if st == 3 {
        // 15.5 step 3: complete waiter slot from Waiting -> Ok (notified).
        if self.slot.CompleteWaitWith(mut *s, 1, agents.WaitStatus.Ok) {
            self.waiter_saw_notified = true
        }
        self.notifier_pc = 4
        return true
    }
    return true
}

impl verify.Protocol for A39WaiterRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed; scheduler runs Reset alone before any task step
        self.mem.Store(0, atomic.Relaxed)
        // relaxed; scheduler runs Reset alone before any task step
        self.bucket_lock.Store(0, atomic.Relaxed)
        self.slot = agents.AgentSlot.New()
        self.queued = false
        self.waiter_pc = 0
        self.notifier_pc = 0
        self.waiter_not_equal = false
        self.waiter_saw_notified = false
        self.notifier_popped = false
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            return self.WaiterStep(mut *s)
        }
        return self.NotifierStep(mut *s)
    }

    Check(&self): u32 {
        // No lost wake: once notifier wrote `mem = 1` and ran notify, waiter MUST either have observed
        // `NotEqual` OR been completed to `Notified`! Never left stuck `Waiting` with `queued == true`.
        if self.waiter_not_equal {
            return 0
        }
        w := self.slot.ReadWait()
        if w.status == agents.WaitStatus.Ok && self.waiter_saw_notified && !self.queued {
            return 0
        }
        return 1
    }
}

// ---------------------------------------------------------------------------
// 5. CT11.7: Interrupt `Poke` (`interrupt |= bits; native_limit = ~0`) vs `Take` (`"CT11.7 poke"`)
// ---------------------------------------------------------------------------

const Ct117NormalLimit: u64 = 0x0000_7000_0000_1000

/// Scheduler-driven interrupt `Poke` / `Take` Dekker simulation.
/// Models `PokeWords` (`FetchOr32(interrupt, SeqCst)` then `Store(native_limit, PokedNativeLimit, SeqCst)`)
/// racing `TakeWords` (`Store(native_limit, stack_limit, SeqCst)` then `Swap32(interrupt, 0, SeqCst)`).
export view struct Ct117PokeRace {
    interrupt: atomic.Atomic[u32]
    native_limit: atomic.Atomic[u64]
    poker_pc: u8
    agent_pc: u8
    taken_bits: u32
    broken: bool
}

/// Constructs a fresh CT11.7 poke simulation (`broken` reverses Take's Store/Swap order -> lost poke sentinel).
export NewCt117PokeRace(broken: bool): Ct117PokeRace {
    return Ct117PokeRace(
        interrupt: atomic.Atomic[u32].New(0),
        native_limit: atomic.Atomic[u64].New(Ct117NormalLimit),
        poker_pc: 0,
        agent_pc: 0,
        taken_bits: 0,
        broken: broken,
    )
}

impl verify.Protocol for Ct117PokeRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed; scheduler runs Reset alone before any task step
        self.interrupt.Store(0, atomic.Relaxed)
        // relaxed; scheduler runs Reset alone before any task step
        self.native_limit.Store(Ct117NormalLimit, atomic.Relaxed)
        self.poker_pc = 0
        self.agent_pc = 0
        self.taken_bits = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            if self.poker_pc == 0 {
                // Poke step 1: SeqCst FetchOr interrupt |= InterruptTermBit.
                // seq_cst; pairs with Take's Swap32
                _ = sync.FetchOr32(mut *s, &self.interrupt, agents.InterruptTermBit, atomic.SeqCst)
                self.poker_pc = 1
                return false
            }
            // Poke step 2: SeqCst Store native_limit = PokedNativeLimit (~0).
            // seq_cst; pairs with Take's restore of stack_limit
            sync.Store(mut *s, &self.native_limit, trusted.PokedNativeLimit, atomic.SeqCst)
            self.poker_pc = 2
            return true
        }
        // Task 1: Agent executing Take (CT11.7).
        if self.broken {
            // Planted fault: Swap32 BEFORE restoring native_limit lets a concurrent Poke land between them
            // and have its PokedNativeLimit overwritten by Ct117NormalLimit!
            if self.agent_pc == 0 {
                // seq_cst; pairs with Poke step 1 (planted wrong order before restore)
                self.taken_bits |= sync.Swap32(mut *s, &self.interrupt, 0, atomic.SeqCst)
                self.agent_pc = 1
                return false
            }
            // seq_cst; pairs with Poke step 2 (planted wrong order overwriting PokedNativeLimit)
            sync.Store(mut *s, &self.native_limit, Ct117NormalLimit, atomic.SeqCst)
            self.agent_pc = 2
            return true
        }
        if self.agent_pc == 0 {
            // Take step 1: SeqCst restore native_limit = stack_limit BEFORE Swap32(interrupt, 0).
            // seq_cst; pairs with Poke step 2
            sync.Store(mut *s, &self.native_limit, Ct117NormalLimit, atomic.SeqCst)
            self.agent_pc = 1
            return false
        }
        // Take step 2: SeqCst Swap32(interrupt, 0).
        // seq_cst; pairs with Poke step 1
        self.taken_bits |= sync.Swap32(mut *s, &self.interrupt, 0, atomic.SeqCst)
        self.agent_pc = 2
        return true
    }

    Check(&self): u32 {
        // relaxed; scheduler runs Check alone after all tasks finished
        rem := self.interrupt.Load(atomic.Relaxed)
        // relaxed; scheduler runs Check alone after all tasks finished
        lim := self.native_limit.Load(atomic.Relaxed)
        // CT11.7 Dekker invariant: a pending bit in `interrupt` MUST NEVER be hidden behind a restored `native_limit`.
        if rem != 0 && lim != trusted.PokedNativeLimit {
            return 1
        }
        // Every raised bit was either already taken by the agent OR remains pending with sentinel armed.
        if ((self.taken_bits | rem) & agents.InterruptTermBit) == 0 {
            return 2
        }
        return 0
    }
}
