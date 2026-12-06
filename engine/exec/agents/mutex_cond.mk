// Why: Atomics.Mutex and Atomics.Condition require an Io-free, deadlock-safe park/wake state machine shared between production and protocol simulators.
// What: MutexPolicy, lock-word bit constants, MutexCellAccess, MutexWaiterTarget, CageMutexAccess, Sim* word helpers, MutexTryFastAcquire/SpinAcquire/ParkPrepareWith/UnlockWith, CondWaitPrepareWith/RemoveWith/NotifyWith, HeldMutexList, and ReleaseHeldMutexesOnTeardown.
// How: parameterizes cage/slot operations over oct_base.sync.Sync and uses WaiterTable buckets with bounded spinning, 1 ms Barging fairness handoff, and single-bucket locking so Condition.wait never holds two bucket locks at once.

import oct_base.sync
import oct_heap.cage
import oct_object.exotic
import std.atomic

/// Scheduling policy for `Atomics.Mutex`.
export enum MutexPolicy {
    /// Barging with eventual 1 ms fairness handoff (`WTF::Lock` style; default).
    Barging
    /// Strict FIFO handoff directly to the oldest queued waiter.
    Fifo
}

/// Bit 0 of the 64-bit Mutex lock word: mutex is currently held.
export const LockBitLocked: u64 = 1 << 0

/// Bit 1 of the 64-bit Mutex lock word: at least one waiter is parked in the parking table.
export const LockBitParked: u64 = 1 << 1

/// Bit 2 of the 64-bit Mutex lock word: lock was handed off directly to a waking waiter.
export const LockBitHandoff: u64 = 1 << 2

/// Bit shift of the 16-bit owner agent slot index in bits 32..47 of the lock word.
export const LockOwnerShift: u64 = 32

/// Mask for the 16-bit owner agent slot field in bits 32..47 of the lock word.
export const LockOwnerMask: u64 = 0xFFFF << 32

/// Target spin count before parking on a contended `Atomics.Mutex`.
export const MutexSpinRounds: int = 64

/// Fairness age bound in nanoseconds under `Barging` before an unlock hands off directly (1 ms).
export const MutexFairnessBoundNs: u64 = 1_000_000

/// Encodes `slot` into bits 32..47 of the lock word.
export MakeOwnerBits(slot: u32): u64 {
    return u64(slot & 0xFFFF) << LockOwnerShift
}

/// Extracts the 16-bit owner slot index from `lock_word`.
export LockWordOwner(lock_word: u64): u32 {
    return Trunc[u32]((lock_word >> LockOwnerShift) & 0xFFFF)
}

/// Disposition returned by `MutexParkPrepareWith`.
export enum MutexParkPrepKind {
    /// Waiter entry was linked into the parking table; caller must park on `wait` sequence `ticket`.
    Parked
    /// Lock became free (`LockBitLocked == 0`) while taking the bucket; retry fast path keeping `enqueued_at`.
    RetryFast
    /// Parking bucket hit capacity limit (`OutOfMemory`).
    Full
}

/// Result of `MutexParkPrepareWith`.
export struct MutexParkPrepResult {
    export kind: MutexParkPrepKind
    export wref: AgentWaiterRef
    export ticket: u32
}

/// Disposition returned by `MutexParkTimeoutWith` (`A14b`).
export enum MutexTimeoutKind {
    /// Entry was still in the bucket and removed by us (`parked` cleared if last waiter); caller failed to acquire.
    TimedOut
    /// Entry was already removed by an unlocker; caller must wait for `wait` to leave `Waiting` and check `Ok` vs `Retry`.
    RemovedByUnlocker
}

/// Disposition returned by `CondWaitPrepareWith`.
export struct CondParkPrepResult {
    export ok: bool
    export wref: AgentWaiterRef
    export ticket: u32
    export seq_word: u64
}

/// Cell-word access abstraction for `Atomics.Mutex` lock words and `Atomics.Condition` sequence words.
/// Shipping engine implements this over `cage.Cage`; simulations implement it over `[]atomic.Atomic[u64]`.
export interface MutexCellAccess[S: sync.Sync] {
    /// Seq-cst loads the 64-bit lock word of `mutex_idx`.
    LoadLockWord(mut self, s: mut S, mutex_idx: u32): u64
    /// Seq-cst compare-and-swaps the 64-bit lock word of `mutex_idx`.
    CasLockWord(mut self, s: mut S, mutex_idx: u32, expected: u64, desired: u64): (ok: bool, prev: u64)
    /// Seq-cst stores `val` into the 64-bit lock word of `mutex_idx`.
    StoreLockWord(mut self, s: mut S, mutex_idx: u32, val: u64)
    /// Loads the 64-bit sequence word of `cond_idx` (acquire/seq-cst).
    LoadCondSeq(mut self, s: mut S, cond_idx: u32): u64
    /// Stores `seq` into the 64-bit sequence word of `cond_idx` (release/seq-cst).
    StoreCondSeq(mut self, s: mut S, cond_idx: u32, seq: u64)
}

/// Waiter-target abstraction for `Mutex` and `Condition` park/wake protocols.
export interface MutexWaiterTarget[S: sync.Sync] {
    /// Checks under bucket lock whether `target_sig` is still live (`TryAcquireUser` succeeds and releases immediately).
    IsWaiterLive(mut self, s: mut S, target_sig: u64): bool
    /// Completes `target_sig`'s wait `(ticket, Waiting) -> (ticket, status)` under the bucket lock.
    CompleteWaiter(mut self, s: mut S, target_sig: u64, ticket: u32, status: WaitStatus): bool
    /// Wakes `target_sig`'s park AFTER releasing the bucket lock.
    WakeWaiter(mut self, target_sig: u64)
}

/// Shipping `MutexCellAccess` backed by the cluster `cage.Cage`.
export view struct CageMutexAccess {
    c: &cage.Cage
}

/// Constructs a `CageMutexAccess` over `c`.
export CageMutexAccess.New(c: &cage.Cage): CageMutexAccess from c {
    return CageMutexAccess(c: c)
}

impl MutexCellAccess[sync.EngineSync] for CageMutexAccess {
    LoadLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32): u64 {
        _ = s
        r := self.c.LoadAlignedWordSeqCst(mutex_idx, exotic.MutexCellSize, exotic.OffSharedLockWord)
        return if r.ok { r.val } else { 0 }
    }

    CasLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32, expected: u64, desired: u64): (ok: bool, prev: u64) {
        _ = s
        r := self.c.CompareExchangeAlignedWordSeqCst(mutex_idx, exotic.MutexCellSize, exotic.OffSharedLockWord, expected, desired)
        return (ok: r.swapped, prev: r.prev)
    }

    StoreLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32, val: u64) {
        _ = s
        _ = self.c.StoreAlignedWordSeqCst(mutex_idx, exotic.MutexCellSize, exotic.OffSharedLockWord, val)
    }

    LoadCondSeq(mut self, s: mut sync.EngineSync, cond_idx: u32): u64 {
        _ = s
        r := self.c.LoadAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq)
        return if r.ok { r.val } else { 0 }
    }

    StoreCondSeq(mut self, s: mut sync.EngineSync, cond_idx: u32, seq: u64) {
        _ = s
        _ = self.c.StoreAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq, seq)
    }
}

/// Generic simulated lock/condition word operations over `[]atomic.Atomic[u64]` for simulator and unit tests.
export SimLoadLockWord[S: sync.Sync](s: mut S, words: []atomic.Atomic[u64], mutex_idx: u32): u64 {
    i := Cast[int](mutex_idx)
    if i < 0 || i >= words.Len() {
        return 0
    }
    // seq_cst; pairs with seq_cst lock word writes in SimMutexAccess
    return sync.Load(s, &words[i], atomic.SeqCst)
}

/// Generic seq_cst compare-exchange of a simulated mutex lock word.
export SimCasLockWord[S: sync.Sync](s: mut S, words: []atomic.Atomic[u64], mutex_idx: u32, expected: u64, desired: u64): (ok: bool, prev: u64) {
    i := Cast[int](mutex_idx)
    if i < 0 || i >= words.Len() {
        return (ok: false, prev: 0)
    }
    // seq_cst; pairs with seq_cst lock word reads/writes in SimMutexAccess
    res := sync.CompareExchange(s, &words[i], expected, desired, atomic.SeqCst, atomic.SeqCst)
    return (ok: res.ok, prev: res.value)
}

/// Generic seq_cst store of a simulated mutex lock word.
export SimStoreLockWord[S: sync.Sync](s: mut S, words: []atomic.Atomic[u64], mutex_idx: u32, val: u64) {
    i := Cast[int](mutex_idx)
    if i < 0 || i >= words.Len() {
        return
    }
    // seq_cst; pairs with seq_cst lock word reads in SimMutexAccess
    sync.Store(s, &words[i], val, atomic.SeqCst)
}

/// Generic seq_cst load of a simulated condition sequence word.
export SimLoadCondSeq[S: sync.Sync](s: mut S, words: []atomic.Atomic[u64], cond_idx: u32): u64 {
    i := Cast[int](cond_idx)
    if i < 0 || i >= words.Len() {
        return 0
    }
    // seq_cst; pairs with seq_cst sequence updates in SimMutexAccess
    return sync.Load(s, &words[i], atomic.SeqCst)
}

/// Generic seq_cst store of a simulated condition sequence word.
export SimStoreCondSeq[S: sync.Sync](s: mut S, words: []atomic.Atomic[u64], cond_idx: u32, seq: u64) {
    i := Cast[int](cond_idx)
    if i < 0 || i >= words.Len() {
        return
    }
    // seq_cst; pairs with seq_cst sequence loads in SimMutexAccess
    sync.Store(s, &words[i], seq, atomic.SeqCst)
}

/// Simulated `MutexCellAccess[sync.EngineSync]` backed by `[]atomic.Atomic[u64]`.
export view struct SimMutexAccess {
    words: []atomic.Atomic[u64]
}

/// Constructs a `SimMutexAccess` over `words` (each entry represents one mutex lock word or condition seq word).
export SimMutexAccess.New(words: []atomic.Atomic[u64]): SimMutexAccess from words {
    return SimMutexAccess(words: words)
}

impl MutexCellAccess[sync.EngineSync] for SimMutexAccess {
    LoadLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32): u64 {
        return SimLoadLockWord[sync.EngineSync](s, self.words, mutex_idx)
    }

    CasLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32, expected: u64, desired: u64): (ok: bool, prev: u64) {
        return SimCasLockWord[sync.EngineSync](s, self.words, mutex_idx, expected, desired)
    }

    StoreLockWord(mut self, s: mut sync.EngineSync, mutex_idx: u32, val: u64) {
        SimStoreLockWord[sync.EngineSync](s, self.words, mutex_idx, val)
    }

    LoadCondSeq(mut self, s: mut sync.EngineSync, cond_idx: u32): u64 {
        return SimLoadCondSeq[sync.EngineSync](s, self.words, cond_idx)
    }

    StoreCondSeq(mut self, s: mut sync.EngineSync, cond_idx: u32, seq: u64) {
        SimStoreCondSeq[sync.EngineSync](s, self.words, cond_idx, seq)
    }
}

/// Shipping `MutexWaiterTarget` backed by `AgentRegistry` with `A24` `users` guards (`04 11.1`, `15.5`).
export view struct RegistryWaiterTarget {
    reg: &AgentRegistry
}

/// Constructs a `RegistryWaiterTarget` over `reg`.
export RegistryWaiterTarget.New(reg: &AgentRegistry): RegistryWaiterTarget from reg {
    return RegistryWaiterTarget(reg: reg)
}

impl MutexWaiterTarget[sync.EngineSync] for RegistryWaiterTarget {
    IsWaiterLive(mut self, s: mut sync.EngineSync, target_sig: u64): bool {
        _ = s
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return false }
        uc := sl.TryAcquireUser(target_sig) else { return false }
        uc.Release()
        return true
    }

    CompleteWaiter(mut self, s: mut sync.EngineSync, target_sig: u64, ticket: u32, status: WaitStatus): bool {
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return false }
        if sl.ReadSignifier() != target_sig {
            return false
        }
        return sl.CompleteWaitWith(s, ticket, status)
    }

    WakeWaiter(mut self, target_sig: u64) {
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return }
        uc := sl.TryAcquireUser(target_sig) else { return }
        sl.WakePark()
        uc.Release()
    }
}

/// Attempts one seq-cst fast-path acquisition of `mutex_idx` for `slot_idx`.
/// Succeeds whenever `LockBitLocked` is clear, preserving `LockBitParked`.
export MutexTryFastAcquire[S: sync.Sync, C: MutexCellAccess[S]](
    s: mut S,
    cell: mut C,
    mutex_idx: u32,
    slot_idx: u32,
): bool {
    var w := cell.LoadLockWord(s, mutex_idx)
    for (w & LockBitLocked) == 0 {
        desired := (w & LockBitParked) | LockBitLocked | MakeOwnerBits(slot_idx)
        cas := cell.CasLockWord(s, mutex_idx, w, desired)
        if cas.ok {
            return true
        }
        w = cas.prev
    }
    return false
}

/// Spins up to `rounds` iterations with `atomic.Pause()` trying to acquire `mutex_idx`.
export MutexSpinAcquire[S: sync.Sync, C: MutexCellAccess[S]](
    s: mut S,
    cell: mut C,
    mutex_idx: u32,
    slot_idx: u32,
    rounds: int,
): bool {
    if MutexTryFastAcquire(s, cell, mutex_idx, slot_idx) {
        return true
    }
    for _ in 0..rounds {
        atomic.Pause()
        if MutexTryFastAcquire(s, cell, mutex_idx, slot_idx) {
            return true
        }
    }
    return false
}

/// Clears `LockBitHandoff` after a waiter wakes with `(ticket, Ok)`.
export MutexClearHandoff[S: sync.Sync, C: MutexCellAccess[S]](
    s: mut S,
    cell: mut C,
    mutex_idx: u32,
) {
    var w := cell.LoadLockWord(s, mutex_idx)
    for (w & LockBitHandoff) != 0 {
        cas := cell.CasLockWord(s, mutex_idx, w, w & ~LockBitHandoff)
        if cas.ok {
            return
        }
        w = cas.prev
    }
}

// Helper: checks whether `bucket` contains any entry matching `(key, ZeroBlockRef, kind)`.
BucketHasKind(g: &atomic.SpinGuard[WaiterBucket], key: u64, kind: WaiterKind): bool {
    n := g.Ref().len
    for i in 0..n {
        e := BucketGet(g.Ref(), i)
        if e.key == key && e.block.Eq(ZeroBlockRef) && e.kind == kind {
            return true
        }
    }
    return false
}

// Helper: clears `LockBitParked` by CAS under the bucket lock when no Mutex waiters remain for `key`.
ClearParkedBitIfNoWaiters[S: sync.Sync, C: MutexCellAccess[S]](
    s_cell: mut S,
    cell: mut C,
    g: &atomic.SpinGuard[WaiterBucket],
    mutex_idx: u32,
    key: u64,
) {
    if !BucketHasKind(g, key, WaiterKind.Mutex) {
        var w := cell.LoadLockWord(s_cell, mutex_idx)
        for (w & LockBitParked) != 0 {
            cas := cell.CasLockWord(s_cell, mutex_idx, w, w & ~LockBitParked)
            if cas.ok {
                break
            }
            w = cas.prev
        }
    }
}

/// Prepares parking on `mutex_idx` under its parking bucket lock:
/// 1. Pre-reserves `agent_list` slot before acquiring the bucket lock.
/// 2. Checks bucket capacity (`BucketCap`) before setting `LockBitParked` or opening a wait.
/// 3. Sets `LockBitParked` by CAS while `LockBitLocked` is set.
/// 4. If `LockBitLocked` cleared meanwhile, clears stale `LockBitParked` if empty, unlocks and returns `RetryFast`.
/// 5. Otherwise opens `target_slot.OpenWaitWith(s, ticket)` and links `WaiterEntry(Mutex)` ordered by `enqueued_at`.
export MutexParkPrepareWith[S: sync.Sync, C: MutexCellAccess[S]](
    s_park: mut S,
    s_cell: mut S,
    parking: &WaiterTable,
    cell: mut C,
    mutex_idx: u32,
    agent_sig: u64,
    target_slot: &AgentSlot,
    next_ticket: u32,
    enqueued_at: u64,
    agent_list: mut AgentBucketList,
): MutexParkPrepResult {
    key := u64(mutex_idx)
    b := WaiterBucketHash(key, ZeroBlockRef)
    entry_id := parking.NextEntryIdWith(s_park)
    agent_list.Record(b, entry_id) else {
        return MutexParkPrepResult(kind: MutexParkPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
    }

    for {
        var g := parking.LockBucketWith(s_park, key, ZeroBlockRef)
        if g.Ref().len >= BucketCapOf(g.Ref()) {
            cur_spill := g.Ref().spill.Len()
            g.Unlock()
            next_spill := if cur_spill == 0 { 64 } else { cur_spill * 2 }
            parking.GrowBucketSpill(Cast[int](b), next_spill) else {
                agent_list.PopLast()
                return MutexParkPrepResult(kind: MutexParkPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
            }
            continue
        }
        var w := cell.LoadLockWord(s_cell, mutex_idx)
        for {
            if (w & LockBitLocked) == 0 {
                ClearParkedBitIfNoWaiters(s_cell, cell, &g, mutex_idx, key)
                g.Unlock()
                agent_list.PopLast()
                return MutexParkPrepResult(kind: MutexParkPrepKind.RetryFast, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
            }
            if (w & LockBitParked) != 0 {
                break
            }
            cas := cell.CasLockWord(s_cell, mutex_idx, w, w | LockBitParked)
            if cas.ok {
                break
            }
            w = cas.prev
        }
        // Re-test locked after setting parked.
        if (cell.LoadLockWord(s_cell, mutex_idx) & LockBitLocked) == 0 {
            ClearParkedBitIfNoWaiters(s_cell, cell, &g, mutex_idx, key)
            g.Unlock()
            agent_list.PopLast()
            return MutexParkPrepResult(kind: MutexParkPrepKind.RetryFast, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
        }
        entry := WaiterEntry(
            key: key,
            block: ZeroBlockRef,
            agent: agent_sig,
            kind: WaiterKind.Mutex,
            ticket: next_ticket,
            entry_id: entry_id,
            enqueued_at: enqueued_at,
        )
        if !WaiterBucketInsertOrdered(mut g, entry) {
            g.Unlock()
            continue
        }
        target_slot.OpenWaitWith(s_cell, next_ticket)
        g.Unlock()
        return MutexParkPrepResult(
            kind: MutexParkPrepKind.Parked,
            wref: AgentWaiterRef(bucket: b, entry_id: entry_id),
            ticket: next_ticket,
        )
    }
}

/// Handles timeout or cancellation of a parked mutex waiter under the bucket lock:
/// - If our entry is still present in the bucket, removes it, clears `LockBitParked` if no other waiters remain for
///   `mutex_idx`, unlocks the bucket, and returns `TimedOut`.
/// - If our entry was already removed by an unlocker, unlocks the bucket and returns `RemovedByUnlocker`.
export MutexParkRemoveOrCheckWith[S: sync.Sync, C: MutexCellAccess[S]](
    s_park: mut S,
    s_cell: mut S,
    parking: &WaiterTable,
    cell: mut C,
    mutex_idx: u32,
    wref: AgentWaiterRef,
    agent_sig: u64,
): MutexTimeoutKind {
    key := u64(mutex_idx)
    var g := parking.LockBucketWith(s_park, key, ZeroBlockRef)
    var found := false
    n := g.Ref().len
    for i in 0..n {
        e := BucketGet(g.Ref(), i)
        if e.entry_id == wref.entry_id && e.agent == agent_sig {
            WaiterBucketRemoveAt(mut g, i)
            found = true
            break
        }
    }
    if found {
        ClearParkedBitIfNoWaiters(s_cell, cell, &g, mutex_idx, key)
        g.Unlock()
        return MutexTimeoutKind.TimedOut
    }
    g.Unlock()
    return MutexTimeoutKind.RemovedByUnlocker
}

/// Unlocks `mutex_idx` owned by `owner_slot` under `policy`.
/// Returns `true` if `owner_slot` actually held the lock, `false` if not locked or held by another slot.
export MutexUnlockWith[S: sync.Sync, C: MutexCellAccess[S], T: MutexWaiterTarget[S]](
    s_park: mut S,
    s_cell: mut S,
    parking: &WaiterTable,
    cell: mut C,
    target: mut T,
    mutex_idx: u32,
    owner_slot: u32,
    policy: MutexPolicy,
    now_ns: u64,
): bool {
    expected := LockBitLocked | MakeOwnerBits(owner_slot)
    cas := cell.CasLockWord(s_cell, mutex_idx, expected, 0)
    if cas.ok {
        return true
    }
    if (cas.prev & LockBitLocked) == 0 || LockWordOwner(cas.prev) != owner_slot {
        return false
    }

    key := u64(mutex_idx)
    var woken_entry := EmptyWaiterEntry
    var best_idx: int = -1
    var wake_status := WaitStatus.Retry

    var g := parking.LockBucketWith(s_park, key, ZeroBlockRef)
    for i in 0..g.Ref().len {
        e := BucketGet(g.Ref(), i)
        if e.key == key && e.block.Eq(ZeroBlockRef) && e.kind == WaiterKind.Mutex {
            if !target.IsWaiterLive(s_cell, e.agent) {
                // Closed/terminating waiter: leave in bucket for its step 4 teardown (04 15.5 step 2).
                continue
            }
            if best_idx < 0 || e.enqueued_at < woken_entry.enqueued_at {
                best_idx = i
                woken_entry = e
            }
        }
    }
    if best_idx < 0 {
        // Stale parked bit (or only dead waiters left): clear lock word cleanly.
        cell.StoreLockWord(s_cell, mutex_idx, 0)
        g.Unlock()
        return true
    }
    WaiterBucketRemoveAt(mut g, best_idx)

    // Check if any more live waiters remain for `mutex_idx`.
    var more_waiters := false
    for k in 0..g.Ref().len {
        rem := BucketGet(g.Ref(), k)
        if rem.key == key && rem.block.Eq(ZeroBlockRef) && rem.kind == WaiterKind.Mutex {
            if target.IsWaiterLive(s_cell, rem.agent) {
                more_waiters = true
                break
            }
        }
    }
    parked_bit: u64 = if more_waiters { LockBitParked } else { 0 }
    aged := now_ns >= woken_entry.enqueued_at && (now_ns -% woken_entry.enqueued_at) >= MutexFairnessBoundNs
    do_handoff := policy == MutexPolicy.Fifo || aged
    if do_handoff {
        next_slot := SignifierSlot(woken_entry.agent)
        new_word := LockBitLocked | LockBitHandoff | parked_bit | MakeOwnerBits(next_slot)
        cell.StoreLockWord(s_cell, mutex_idx, new_word)
        wake_status = WaitStatus.Ok
    } else {
        cell.StoreLockWord(s_cell, mutex_idx, parked_bit)
        wake_status = WaitStatus.Retry
    }
    _ = target.CompleteWaiter(s_cell, woken_entry.agent, woken_entry.ticket, wake_status)
    g.Unlock()

    target.WakeWaiter(woken_entry.agent)
    return true
}

/// Prepares `Condition.wait` under `cond_idx`'s bucket lock:
/// 1. Pre-reserves `agent_list` before locking.
/// 2. Locks `cond_idx`'s bucket, checks capacity, reads `OffConditionSeq`, links `Condition` entry, opens wait on `target_slot`, unlocks bucket.
/// Note: Caller unlocks the mutex AFTER this returns, so two bucket locks are NEVER held simultaneously.
export CondWaitPrepareWith[S: sync.Sync, C: MutexCellAccess[S]](
    s_park: mut S,
    s_cell: mut S,
    parking: &WaiterTable,
    cell: mut C,
    cond_idx: u32,
    agent_sig: u64,
    target_slot: &AgentSlot,
    next_ticket: u32,
    enqueued_at: u64,
    agent_list: mut AgentBucketList,
): CondParkPrepResult {
    key := u64(cond_idx)
    b := WaiterBucketHash(key, ZeroBlockRef)
    entry_id := parking.NextEntryIdWith(s_park)
    agent_list.Record(b, entry_id) else {
        return CondParkPrepResult(ok: false, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0, seq_word: 0)
    }
    for {
        var g := parking.LockBucketWith(s_park, key, ZeroBlockRef)
        if g.Ref().len >= BucketCapOf(g.Ref()) {
            cur_spill := g.Ref().spill.Len()
            g.Unlock()
            next_spill := if cur_spill == 0 { 64 } else { cur_spill * 2 }
            parking.GrowBucketSpill(Cast[int](b), next_spill) else {
                agent_list.PopLast()
                return CondParkPrepResult(ok: false, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0, seq_word: 0)
            }
            continue
        }
        seq_word := cell.LoadCondSeq(s_cell, cond_idx)
        entry := WaiterEntry(
            key: key,
            block: ZeroBlockRef,
            agent: agent_sig,
            kind: WaiterKind.Condition,
            ticket: next_ticket,
            entry_id: entry_id,
            enqueued_at: enqueued_at,
        )
        if !WaiterBucketInsertOrdered(mut g, entry) {
            g.Unlock()
            continue
        }
        target_slot.OpenWaitWith(s_cell, next_ticket)
        g.Unlock()
        return CondParkPrepResult(
            ok: true,
            wref: AgentWaiterRef(bucket: b, entry_id: entry_id),
            ticket: next_ticket,
            seq_word: seq_word,
        )
    }
}

/// Removes a `Condition` waiter entry on timeout or cancellation.
/// Returns `true` if removed by us (timed out / cancelled), `false` if already removed by `Condition.notify`.
export CondWaitRemoveWith[S: sync.Sync](
    s: mut S,
    parking: &WaiterTable,
    wref: AgentWaiterRef,
    agent_sig: u64,
): bool {
    return parking.RemoveOneWith(s, wref, agent_sig)
}

/// Bumps `cond_idx`'s sequence word and wakes up to `count` FIFO `Condition` waiters.
/// Returns the number of waiters removed and woken.
export CondNotifyWith[S: sync.Sync, C: MutexCellAccess[S], T: MutexWaiterTarget[S]](
    s_park: mut S,
    s_cell: mut S,
    parking: &WaiterTable,
    cell: mut C,
    target: mut T,
    cond_idx: u32,
    count: u64,
): u64 {
    key := u64(cond_idx)
    var local_removed: [64]WaiterEntry = [EmptyWaiterEntry; 64]
    var total_woken: u64 = 0
    var bumped := false

    for {
        var g := parking.LockBucketWith(s_park, key, ZeroBlockRef)
        if !bumped {
            seq := cell.LoadCondSeq(s_cell, cond_idx)
            cell.StoreCondSeq(s_cell, cond_idx, seq +% 1)
            bumped = true
            if count == 0 {
                g.Unlock()
                return 0
            }
        }
        rem_want := count -% total_woken
        max_take := if rem_want > Cast[u64](BucketCap) { BucketCap } else { Cast[int](rem_want) }
        var removed: int = 0
        var i: int = 0
        for i < g.Ref().len && removed < max_take {
            e := BucketGet(g.Ref(), i)
            if e.key == key && e.block.Eq(ZeroBlockRef) && e.kind == WaiterKind.Condition {
                if !target.IsWaiterLive(s_cell, e.agent) {
                    i += 1
                    continue
                }
                WaiterBucketRemoveAt(mut g, i)
                if target.CompleteWaiter(s_cell, e.agent, e.ticket, WaitStatus.Ok) {
                    local_removed[removed] = e
                    removed += 1
                }
            } else {
                i += 1
            }
        }
        g.Unlock()

        for j in 0..removed {
            e := local_removed[j]
            target.WakeWaiter(e.agent)
            total_woken = total_woken +% 1
        }
        if removed < max_take || total_woken >= count {
            break
        }
    }
    return total_woken
}

/// Per-agent list of currently held `Atomics.Mutex` cage indexes and token sequence IDs for teardown release.
export view struct HeldMutexList {
    items: List[u32]
    seqs: List[u32]
}

/// Constructs an empty `HeldMutexList` in `a`.
export HeldMutexList.New(a: &Arena): HeldMutexList from a {
    return HeldMutexList(items: List[u32].New(a), seqs: List[u32].New(a))
}

/// Number of currently held mutexes recorded in `self`.
export HeldMutexList.Len(&self): int {
    return self.items.Len()
}

/// Records `(mutex_idx, token_seq)` as held by this agent.
export HeldMutexList.AddWithSeq(mut self, mutex_idx: u32, token_seq: u32): OutOfMemory!void {
    try self.items.Push(mutex_idx)
    self.seqs.Push(token_seq) else {
        _ = self.items.Pop()
        fail OutOfMemory
    }
}

/// Records `mutex_idx` as held by this agent (`token_seq = 0`).
export HeldMutexList.Add(mut self, mutex_idx: u32): OutOfMemory!void {
    try self.AddWithSeq(mutex_idx, 0)
}

/// Removes one occurrence of `(mutex_idx, token_seq)` (or any seq when `token_seq == 0`) from `self`.
export HeldMutexList.RemoveWithSeq(mut self, mutex_idx: u32, token_seq: u32): bool {
    n := self.items.Len()
    var i := n - 1
    for i >= 0 {
        if self.items.Items()[i] == mutex_idx && (token_seq == 0 || (i < self.seqs.Len() && self.seqs.Items()[i] == token_seq)) {
            last := n - 1
            if i != last {
                self.items.ItemsMut()[i] = self.items.Items()[last]
                if i < self.seqs.Len() && last < self.seqs.Len() {
                    self.seqs.ItemsMut()[i] = self.seqs.Items()[last]
                }
            }
            _ = self.items.Pop()
            if self.seqs.Len() > 0 {
                _ = self.seqs.Pop()
            }
            return true
        }
        i -= 1
    }
    return false
}

/// Removes one occurrence of `mutex_idx` from `self`.
export HeldMutexList.Remove(mut self, mutex_idx: u32): bool {
    return self.RemoveWithSeq(mutex_idx, 0)
}

/// Returns `true` if `(mutex_idx, token_seq)` is currently held in `self`.
export HeldMutexList.HasSeq(&self, mutex_idx: u32, token_seq: u32): bool {
    n := self.items.Len()
    sn := self.seqs.Len()
    var i := 0
    for i < n && i < sn {
        if self.items.Items()[i] == mutex_idx && self.seqs.Items()[i] == token_seq {
            return true
        }
        i += 1
    }
    return false
}

/// Borrows the held mutex indexes slice.
export HeldMutexList.Items(&self): []u32 from self {
    return self.items.Items()
}

/// Clears all entries after teardown step 5.
export HeldMutexList.Clear(mut self) {
    self.items.Clear()
    self.seqs.Clear()
}

/// Teardown mutex release: releases every held `Atomics.Mutex` in
/// `held_list` to the next waiter under `policy`, returning `true` if at least one mutex was held and released.
export ReleaseHeldMutexesOnTeardown(
    parking: &WaiterTable,
    c: &cage.Cage,
    reg: &AgentRegistry,
    owner_slot: u32,
    policy: MutexPolicy,
    now_ns: u64,
    held_list: []u32,
): bool {
    var sp := sync.EngineSync.New()
    var sc := sync.EngineSync.New()
    var cell := CageMutexAccess.New(c)
    var target := RegistryWaiterTarget.New(reg)
    var released_any := false
    for mutex_idx in held_list {
        if mutex_idx != 0 && MutexUnlockWith(mut sp, mut sc, parking, mut cell, mut target, mutex_idx, owner_slot, policy, now_ns) {
            released_any = true
        }
    }
    return released_any
}
