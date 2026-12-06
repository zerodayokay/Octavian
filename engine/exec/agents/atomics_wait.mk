// Why: ECMAScript Atomics.wait, Atomics.notify, Atomics.waitAsync, and Atomics.pause require an Io-free waiter protocol synchronized with shared-memory loads.
// What: SvcPipe opcodes (SvcOpAtomicsWaitPrepare..SvcOpAtomicsPauseHint), WaitAsyncCallMarker, WaitAsyncResultOk/TimedOut, AtomicsWaitPrepKind, AtomicsWaitPrepResult, AtomicsMemAccess, CageAtomicsAccess, AtomicsNotifyTarget, AtomicsWaitPrepareWith, AtomicsWaitRemoveOrCheckWith, AtomicsWaitAsyncPrepareWith, and AtomicsNotifyWith.
// How: parameterizes memory access and target wakeup over oct_base.sync.Sync so production and protocol simulation run the same bucket-locked arrival-ordered waiter protocol.

import oct_base.bits
import oct_base.sync
import oct_heap.cage
import oct_heap.shared_mem

// `Atomics.wait`, `Atomics.notify`, `Atomics.waitAsync`, and `Atomics.pause` protocol.
// Written Io-free and generic over `S: sync.Sync` so both the shipping cluster runtime
// and the deterministic protocol simulator exercise the exact same code.

/// `SvcPipe` opcode: prepare a synchronous `Atomics.wait` entry.
export const SvcOpAtomicsWaitPrepare: u32 = 35
/// `SvcPipe` opcode: cancel a timed-out synchronous `Atomics.wait` entry.
export const SvcOpAtomicsWaitTimeout: u32 = 36
/// `SvcPipe` opcode: cancel an interrupted synchronous `Atomics.wait` entry.
export const SvcOpAtomicsWaitCancel: u32 = 37
/// `SvcPipe` opcode: query the status of a synchronous `Atomics.wait` entry.
export const SvcOpAtomicsWaitCheck: u32 = 38
/// `SvcPipe` opcode: wake waiters in `Atomics.notify`.
export const SvcOpAtomicsNotify: u32 = 39
/// `SvcPipe` opcode: prepare an asynchronous `Atomics.waitAsync` entry.
export const SvcOpAtomicsWaitAsyncPrepare: u32 = 40
/// `SvcPipe` opcode: settle a timed-out `Atomics.waitAsync` entry.
export const SvcOpAtomicsWaitAsyncTimeout: u32 = 41
/// `SvcPipe` opcode: relay an `Atomics.pause` hint.
export const SvcOpAtomicsPauseHint: u32 = 42

/// Sentinel `PendingCallMeta.target_cluster` marking a pending `Atomics.waitAsync` promise.
export const WaitAsyncCallMarker: u32 = 0xA700_0001

/// Payload byte in `InboxRecordKind.WaitAsyncResolve`: notified (`"ok"`).
export const WaitAsyncResultOk: u8 = 0
/// Payload byte in `InboxRecordKind.WaitAsyncResolve`: timed out (`"timed-out"`).
export const WaitAsyncResultTimedOut: u8 = 1

/// Outcome of `AtomicsWaitPrepareWith` / `AtomicsWaitAsyncPrepareWith`.
export enum AtomicsWaitPrepKind {
    Parked
    NotEqual
    Full
}

/// Result returned by `AtomicsWaitPrepareWith` / `AtomicsWaitAsyncPrepareWith`.
export struct AtomicsWaitPrepResult {
    export kind: AtomicsWaitPrepKind
    export wref: AgentWaiterRef
    export ticket: u32
}

/// Abstract memory access for `Atomics.wait` / `waitAsync` value check.
/// Generic over `S: sync.Sync` so production uses `shared_mem` and simulators use simulated atomics.
export interface AtomicsMemAccess[S: sync.Sync] {
    LoadI32(mut self, s: mut S, abs_off: u64): i32
    LoadI64(mut self, s: mut S, abs_off: u64): i64
}

/// Production `AtomicsMemAccess` over a cluster `cage.Cage` via `shared_mem` SeqCst loads.
export view struct CageAtomicsAccess {
    c: &cage.Cage
}

/// Constructs a `CageAtomicsAccess` bound to cluster data cage `c`.
export CageAtomicsAccess.New(c: &cage.Cage): CageAtomicsAccess from c {
    return CageAtomicsAccess(c: c)
}

impl AtomicsMemAccess[sync.EngineSync] for CageAtomicsAccess {
    LoadI32(mut self, s: mut sync.EngineSync, abs_off: u64): i32 {
        _ = s
        return bits.U32AsI32(shared_mem.LoadSeqCst32(self.c, abs_off))
    }

    LoadI64(mut self, s: mut sync.EngineSync, abs_off: u64): i64 {
        _ = s
        return Trunc[i64](shared_mem.LoadSeqCst64(self.c, abs_off))
    }
}

/// Target delivery interface for `AtomicsNotifyWith`.
/// Implements `NotifyAgentGuard` (`TryAcquireAgent` / `ReleaseAgent`) so cross-agent `users` counts
/// are acquired inside the bucket lock and released outside after completion/delivery.
export interface AtomicsNotifyTarget[S: sync.Sync] {
    CompleteAndWakeSync(mut self, s: mut S, agent_sig: u64, ticket: u32, status: WaitStatus)
    DeliverAsyncResolve(mut self, s: mut S, caller_sig: u64, entry: WaiterEntry)
}

/// Prepares a synchronous `Atomics.wait` under the bucket spin lock:
/// 1. Acquires bucket spin lock (growing spill outside the lock if full).
/// 2. Reads current element via SeqCst load; if `actual != expected`, unlocks and returns `NotEqual`.
/// 3. Links a `WaiterKind.Sync` entry in arrival order and calls `target_slot.OpenWaitWith(s_mem, next_ticket)`.
/// 4. Unlocks bucket and returns `Parked`.
export AtomicsWaitPrepareWith[S: sync.Sync, M: AtomicsMemAccess[S]](
    s_wt: mut S,
    s_mem: mut S,
    waiters: &WaiterTable,
    mem: mut M,
    key: u64,
    block: BlockRef,
    abs_off: u64,
    is_i64: bool,
    expected: i64,
    agent_sig: u64,
    target_slot: &AgentSlot,
    next_ticket: u32,
    enqueued_at: u64,
    agent_list: mut AgentBucketList,
): AtomicsWaitPrepResult {
    b := WaiterBucketHash(key, block)
    entry_id := waiters.NextEntryIdWith(s_wt)
    agent_list.Record(b, entry_id) else {
        return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
    }
    for {
        var g := waiters.LockBucketWith(s_wt, key, block)
        if g.Ref().len >= BucketCapOf(g.Ref()) {
            cur_spill := g.Ref().spill.Len()
            g.Unlock()
            next_spill := if cur_spill == 0 { 64 } else { cur_spill * 2 }
            waiters.GrowBucketSpill(Cast[int](b), next_spill) else {
                agent_list.PopLast()
                return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
            }
            continue
        }
        actual := if is_i64 { mem.LoadI64(s_mem, abs_off) } else { i64(mem.LoadI32(s_mem, abs_off)) }
        if actual != expected {
            g.Unlock()
            agent_list.PopLast()
            return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.NotEqual, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
        }
        entry := WaiterEntry(
            key: key,
            block: block,
            agent: agent_sig,
            kind: WaiterKind.Sync,
            ticket: next_ticket,
            entry_id: entry_id,
            enqueued_at: enqueued_at,
        )
        if !WaiterBucketInsertOrdered(mut g, entry) {
            g.Unlock()
            continue
        }
        new_len := g.Ref().len
        target_slot.OpenWaitWith(s_mem, next_ticket)
        g.Unlock()
        waiters.RecordChainLen(new_len)
        return AtomicsWaitPrepResult(
            kind: AtomicsWaitPrepKind.Parked,
            wref: AgentWaiterRef(bucket: b, entry_id: entry_id),
            ticket: next_ticket,
        )
    }
}

/// Removes a synchronous or asynchronous waiter entry on timeout or cancellation.
/// Returns `true` if removed by the waiter (timed out / cancelled), `false` if already removed by `Atomics.notify`.
export AtomicsWaitRemoveOrCheckWith[S: sync.Sync](
    s: mut S,
    waiters: &WaiterTable,
    wref: AgentWaiterRef,
    agent_sig: u64,
): bool {
    return waiters.RemoveOneWith[S](s, wref, agent_sig)
}

/// Prepares an asynchronous `Atomics.waitAsync` entry under the bucket spin lock:
/// 1. Acquires bucket spin lock (growing spill outside the lock if full).
/// 2. Reads current element via SeqCst load; if `actual != expected`, unlocks and returns `NotEqual`.
/// 3. Links a `WaiterKind.Async` entry carrying `promise_ticket` in arrival order.
/// 4. Unlocks bucket and returns `Parked`.
export AtomicsWaitAsyncPrepareWith[S: sync.Sync, M: AtomicsMemAccess[S]](
    s_wt: mut S,
    s_mem: mut S,
    waiters: &WaiterTable,
    mem: mut M,
    key: u64,
    block: BlockRef,
    abs_off: u64,
    is_i64: bool,
    expected: i64,
    agent_sig: u64,
    promise_ticket: u32,
    enqueued_at: u64,
    agent_list: mut AgentBucketList,
): AtomicsWaitPrepResult {
    b := WaiterBucketHash(key, block)
    entry_id := waiters.NextEntryIdWith(s_wt)
    agent_list.Record(b, entry_id) else {
        return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
    }
    for {
        var g := waiters.LockBucketWith(s_wt, key, block)
        if g.Ref().len >= BucketCapOf(g.Ref()) {
            cur_spill := g.Ref().spill.Len()
            g.Unlock()
            next_spill := if cur_spill == 0 { 64 } else { cur_spill * 2 }
            waiters.GrowBucketSpill(Cast[int](b), next_spill) else {
                agent_list.PopLast()
                return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.Full, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
            }
            continue
        }
        actual := if is_i64 { mem.LoadI64(s_mem, abs_off) } else { i64(mem.LoadI32(s_mem, abs_off)) }
        if actual != expected {
            g.Unlock()
            agent_list.PopLast()
            return AtomicsWaitPrepResult(kind: AtomicsWaitPrepKind.NotEqual, wref: AgentWaiterRef(bucket: b, entry_id: 0), ticket: 0)
        }
        entry := WaiterEntry(
            key: key,
            block: block,
            agent: agent_sig,
            kind: WaiterKind.Async,
            ticket: promise_ticket,
            entry_id: entry_id,
            enqueued_at: enqueued_at,
        )
        if !WaiterBucketInsertOrdered(mut g, entry) {
            g.Unlock()
            continue
        }
        new_len := g.Ref().len
        g.Unlock()
        waiters.RecordChainLen(new_len)
        return AtomicsWaitPrepResult(
            kind: AtomicsWaitPrepKind.Parked,
            wref: AgentWaiterRef(bucket: b, entry_id: entry_id),
            ticket: promise_ticket,
        )
    }
}

/// Wakes up to `count` arrival-ordered `Sync` and `Async` waiters on `(key, block)`.
/// Cross-agent `users` counts are acquired inside the bucket lock by `NotifyCheckedWith` and released outside
/// after each waiter's `CompleteAndWakeSync` or `DeliverAsyncResolve` finishes.
export AtomicsNotifyWith[S: sync.Sync, T: AtomicsNotifyTarget[S] + NotifyAgentGuard](
    s_wt: mut S,
    s_tgt: mut S,
    waiters: &WaiterTable,
    target: mut T,
    caller_sig: u64,
    key: u64,
    block: BlockRef,
    count: u32,
    woken_buf: mut List[WaiterEntry],
): OutOfMemory!u32 {
    if count == 0 {
        return 0
    }
    start_len := woken_buf.Len()
    n := try waiters.NotifyCheckedWith[S, T](s_wt, &*target, caller_sig, key, block, count, woken_buf)
    end_len := woken_buf.Len()
    for i in start_len..end_len {
        e := woken_buf.Items()[i]
        if e.kind == WaiterKind.Sync {
            target.CompleteAndWakeSync(s_tgt, e.agent, e.ticket, WaitStatus.Ok)
        } else if e.kind == WaiterKind.Async {
            target.DeliverAsyncResolve(s_tgt, caller_sig, e)
        }
        if caller_sig != 0 && e.agent != caller_sig {
            target.ReleaseAgent(e.agent)
        }
    }
    woken_buf.Truncate(start_len)
    return n
}
