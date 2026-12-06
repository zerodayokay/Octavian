// Why: worker and agent services exchange requests, async scope/call metadata, and slack
// site records through lock-free structures shared with JobQueue.
// What: ImportCellSlot, BuildOctAgentsModuleFn, HostLoadImportedModuleFn, SvcOp*,
// SvcStatus*, SvcPacket, SvcPipe, ScopeEntry, SlackAllocSite, and dynamic native slots.
// How: pairs linear MPSC SvcPacket queues with optional wakers and generation-safe
// metadata records kept out of core JobQueue.

import oct_heap.word
import oct_object.shape
import oct_platform.mpsc
import std.atomic
import stdrt = std.runtime

/// One slot in an agent's private import-cell table.
export struct ImportCellSlot {
    export module_id: u32
    export export_index: u32
    export name_atom: u32
    export value: word.Value
    export initialized: bool
}

/// Hook called by `runtime` to build the synthetic `"octavian:agents"` module namespace.
export type BuildOctAgentsModuleFn = fn(mut Env): word.Value

/// Host hook implementing `HostLoadImportedModule` (`ECMA-262 16.2.1.8`).
/// Returns `some(namespace_or_sentinel)` if handled (or `word.Exc`/`word.Term` on throw), or `none` if unresolved.
export type HostLoadImportedModuleFn = fn(mut Env, u64, str): ?word.Value

/// Service opcode: spawn a child agent.
export const SvcOpSpawn: u32 = 1
/// Service opcode: post a serialized message to a child agent.
export const SvcOpPost: u32 = 2
/// Service opcode: enqueue a cross-agent `call` request.
export const SvcOpCall: u32 = 3
/// Service opcode: terminate a target agent and await exit.
export const SvcOpTerminate: u32 = 4
/// Service opcode: query `closed` exit state of a target agent.
export const SvcOpIsClosed: u32 = 5
/// Service opcode: synchronize a public heap value across agents.
export const SvcOpSyncPublic: u32 = 6
/// Service opcode: record a published public heap ref.
export const SvcOpRecordPublic: u32 = 7
/// Service opcode: query cluster `hardwareConcurrency`.
export const SvcOpHardwareConcurrency: u32 = 8
/// Service opcode: notify supervisor of `self.onmessage` attachment.
export const SvcOpSetOnmessage: u32 = 9
/// Service opcode: mark current agent closed via `self.close()`.
export const SvcOpSelfClose: u32 = 10
/// Service opcode: forward a call reply record.
export const SvcOpCallReply: u32 = 11
/// Service opcode: await exit record for a target agent.
export const SvcOpAwaitExit: u32 = 12
/// Service opcode: notify parent of child spawn completion.
export const SvcOpSpawnReplyReady: u32 = 13
/// Service opcode: dispatch a `scope.run` task to a worker pool.
export const SvcOpScopeRun: u32 = 14
/// Service opcode: notify pool of a completed `scope.run` task.
export const SvcOpScopeWorkerDone: u32 = 15
/// Service opcode: abort a `scope` and drain/terminate its pool workers.
export const SvcOpScopeAbort: u32 = 16
/// Service opcode: wait for inbox room availability.
export const SvcOpRoomAvailable: u32 = 17
/// Service opcode: preflight `post` target closed / `queueLimit` check before detaching transfers.
export const SvcOpPostPreflight: u32 = 18
/// Service opcode: force-terminate still-busy pool workers after a scope grace period expires.
export const SvcOpScopeAbortForce: u32 = 19
/// Service opcode: `$262.agent.start(src)` (range 60..66 disjoint from blocking 20..21, mutex/cond 22..34, atomics 35..42).
export const SvcOpTest262Start: u32 = 60
/// Service opcode: `$262.agent.broadcast(sab, val)`.
export const SvcOpTest262Broadcast: u32 = 61
/// Service opcode: `$262.agent.receiveBroadcast(cb)`.
export const SvcOpTest262RecvBroadcast: u32 = 62
/// Service opcode: `$262.agent.report(msg)`.
export const SvcOpTest262Report: u32 = 63
/// Service opcode: `$262.agent.getReport()`.
export const SvcOpTest262GetReport: u32 = 64
/// Service opcode: `$262.agent.leaving()`.
export const SvcOpTest262Leaving: u32 = 65
/// Service opcode: `$262.agent.sleep(ms)`.
export const SvcOpTest262Sleep: u32 = 66

/// Service status: request succeeded.
export const SvcStatusOk: u32 = 0
/// Service status: inbox full (`queueLimit`) and non-blocking operation would block.
export const SvcStatusWouldBlock: u32 = 1
/// Service status: target agent or service pipe is closed.
export const SvcStatusClosed: u32 = 2
/// Service status: allocation failed during service request.
export const SvcStatusOutOfMemory: u32 = 3
/// Service status: argument out of valid range.
export const SvcStatusRangeError: u32 = 4
/// Service status: unsupported service operation.
export const SvcStatusUnsupported: u32 = 5

/// Linear packet exchanged over `SvcPipe` between an agent's `octavian:agents` JS natives and its API service task.
export linear view struct SvcPacket {
    export heap: &Heap
    export op: u32
    export target_cluster: u32
    export target_slot: u32
    export target_sig: u64
    export u0: u64
    export u1: u64
    export u2: u64
    export flag: bool
    export status: u32
    export bytes: HeapList[u8]
    export extra: HeapList[u8]
    export refs: HeapList[u64]
    export blocks: HeapList[u64]
}

/// Allocates an empty `SvcPacket` backed by `h` for opcode `op`.
export SvcPacket.Empty(h: &Heap, op: u32): SvcPacket {
    alloc := h.Alloc()
    return SvcPacket(
        heap: h,
        op: op,
        target_cluster: 0,
        target_slot: 0,
        target_sig: 0,
        u0: 0,
        u1: 0,
        u2: 0,
        flag: false,
        status: SvcStatusOk,
        bytes: HeapList[u8].New(alloc),
        extra: HeapList[u8].New(alloc),
        refs: HeapList[u64].New(alloc),
        blocks: HeapList[u64].New(alloc),
    )
}

/// Releases all owned `HeapList` buffers in `self`.
export SvcPacket.Free(self) {
    SvcPacket(heap, op: _, target_cluster: _, target_slot: _, target_sig: _, u0: _, u1: _, u2: _, flag: _, status: _, bytes, extra, refs, blocks) := self
    alloc := heap.Alloc()
    bytes.Free(alloc)
    extra.Free(alloc)
    refs.Free(alloc)
    blocks.Free(alloc)
}

DropSvcPacket(p: SvcPacket) {
    p.Free()
}

/// Lock-free Io-free request/reply channel pair connecting `Env` natives to the agent's API host task.
export linear view struct SvcPipe {
    heap: &Heap
    park_waker: ?&stdrt.Waker
    export req_q: mpsc.Queue[SvcPacket]
    export rep_q: mpsc.Queue[SvcPacket]
    export req_seq: atomic.Atomic[u32]
    export rep_seq: atomic.Atomic[u32]
    export closed: atomic.Atomic[u32]
}

/// Creates a new `SvcPipe` allocating its internal MPSC queues from `h`.
export SvcPipe.New(h: &Heap): OutOfMemory!SvcPipe from h {
    var rq := try mpsc.Queue[SvcPacket].New(h)
    onerr rq.CloseEach(DropSvcPacket)
    var pq := try mpsc.Queue[SvcPacket].New(h)
    return SvcPipe(
        heap: h,
        park_waker: none,
        req_q: rq,
        rep_q: pq,
        req_seq: atomic.Atomic[u32].New(0),
        rep_seq: atomic.Atomic[u32].New(0),
        closed: atomic.Atomic[u32].New(0),
    )
}

/// Creates a new `SvcPipe` attached to the agent's park `Waker` so blocking calls wake directly without bridge tasks.
export SvcPipe.NewWithWaker(h: &Heap, w: &stdrt.Waker): OutOfMemory!SvcPipe from h, w {
    var rq := try mpsc.Queue[SvcPacket].New(h)
    onerr rq.CloseEach(DropSvcPacket)
    var pq := try mpsc.Queue[SvcPacket].New(h)
    return SvcPipe(
        heap: h,
        park_waker: some(w),
        req_q: rq,
        rep_q: pq,
        req_seq: atomic.Atomic[u32].New(0),
        rep_seq: atomic.Atomic[u32].New(0),
        closed: atomic.Atomic[u32].New(0),
    )
}

/// Borrows the attached agent park `Waker`, if configured.
export SvcPipe.ParkWaker(&self): ?&stdrt.Waker from self {
    return self.park_waker
}

SvcPipe.WakeParkWaker(&self) {
    if w := self.park_waker {
        w.Wake()
    }
}

/// Enqueues a request packet onto `req_q` and wakes the supervisor service loop.
export SvcPipe.PushReq(&self, pkt: SvcPacket): bool {
    self.req_q.Push(pkt) else {
        pkt.Free()
        return false
    }
    // acq_rel; pairs with Acquire load in supervisor SvcPipe request loop
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    return true
}

/// Borrows the backing process `Heap` pointer used for `SvcPacket` allocations.
export SvcPipe.HeapPtr(&self): &Heap from self {
    return self.heap
}

/// Enqueues a reply packet onto `rep_q` and wakes any waiter in `SvcTransactRaw`.
export SvcPipe.PushRep(&self, pkt: SvcPacket): bool {
    self.rep_q.Push(pkt) else {
        pkt.Free()
        return false
    }
    // acq_rel; pairs with Acquire load in SvcTransactRaw reply loop
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
    self.WakeParkWaker()
    return true
}

/// Marks the pipe closed and wakes both request and reply waiters.
export SvcPipe.RequestClose(&self) {
    // release; pairs with Acquire loads on closed across SvcPipe readers
    self.closed.Store(1, atomic.Release)
    // acq_rel; pairs with Acquire load in supervisor SvcPipe request loop
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    // acq_rel; pairs with Acquire load in SvcTransactRaw reply loop
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
    self.WakeParkWaker()
}

/// Closes the pipe and frees all unconsumed request and reply packets.
export SvcPipe.Close(self) {
    SvcPipe(heap: _, park_waker: _, req_q, rep_q, req_seq: _, rep_seq: _, closed: _) := self
    req_q.CloseEach(DropSvcPacket)
    rep_q.CloseEach(DropSvcPacket)
}

/// Source-text slice span recorded for a compiled script unit so `isolated(f)` can recompile.
export struct ScriptSpan {
    export start: int
    export len: int
}

/// Function-index to `(script_span_idx, body_id)` mapping.
export struct FnBodyEntry {
    export span_idx: int
    export body_id: u32
}

/// Pending outgoing `agent.call(...)` record, whose Promise words live in `pinned_roots`.
export struct PendingCallMeta {
    export call_id: u64
    export target_cluster: u32
    export target_slot: u32
    export target_sig: u64
    export promise_pin: u32
    export resolve_pin: u32
    export reject_pin: u32
    export scope_id: u64
    export active: bool
}

/// Active `scope(fn, options?)` state on `JobQueue`.
export struct ScopeEntry {
    export scope_id: u64
    export outer_promise_pin: u32
    export outer_resolve_pin: u32
    export outer_reject_pin: u32
    export signal_obj_pin: u32
    export callback_val_pin: u32
    export has_callback_val: bool
    export callback_done: bool
    export callback_ok: bool
    export aborted: bool
    export reject_reason_pin: u32
    export has_reject_reason: bool
    export concurrency: u32
    export total_tasks: u32
    export settled_tasks: u32
    export active: bool
}

/// Pending `Agent.spawn(...)` Promise record, whose objects live in `pinned_roots`.
export struct PendingSpawnMeta {
    export spawn_id: u64
    export child_cluster: u32
    export child_slot: u32
    export child_sig: u64
    export agent_obj_pin: u32
    export promise_pin: u32
    export resolve_pin: u32
    export reject_pin: u32
    export active: bool
}

/// Active incoming `agent.call(...)` awaiting async Promise settlement on this callee.
export struct IncomingCallMeta {
    export call_id: u64
    export caller_cluster: u32
    export caller_slot: u32
    export caller_sig: u64
    export active: bool
}

/// Per-allocation-site `shape.SlackTracker` entry stored in `JobQueue`.
export struct SlackAllocSite {
    export valid: bool
    export fn_index: u32
    export pc: u32
    export realm_id: u32
    export pending_max: u16
    export tracker: shape.SlackTracker
}

/// Direct-mapped per-agent `SlackTracker` site table capacity (power of two).
export const SlackSitesCap: int = 256
/// Bitmask for indexing `SlackSitesCap`.
export const SlackSitesMask: u32 = 255

/// Dynamic native function slot stored in `JobQueue`.
export struct DynNativeSlot {
    export f: fn(mut Env, u64): word.Value
}

/// Registers a dynamic native function in this agent's `JobQueue` for post-entry host bindings and native classes.
export JobQueue.RegisterDynamicNative(mut self, f: fn(mut Env, u64): word.Value): OutOfMemory!u32 {
    id := Trunc[u32](self.dyn_natives.Len())
    try self.dyn_natives.Push(DynNativeSlot(f: f))
    return id
}

/// Looks up a dynamically registered native function by `id`, or `none` if out of bounds.
export JobQueue.DynamicNative(&self, id: u32): ?fn(mut Env, u64): word.Value {
    idx := Cast[int](id)
    if idx < 0 || idx >= self.dyn_natives.Len() {
        return none
    }
    return some(self.dyn_natives.Items()[idx].f)
}

/// Associates AsyncContext snapshot token `tok` with the most recently pushed job in the queue.
export JobQueue.SetLastJobAsyncContext(mut self, tok: u64) {
    n := self.job_async_ctxs.Len()
    if n > 0 {
        self.job_async_ctxs.ItemsMut()[n - 1] = tok
    }
}

/// Returns the number of pending microtasks remaining in the queue.
export JobQueue.PendingJobCount(&self): u64 {
    n := self.jobs.Len() - self.head
    return if n > 0 { Cast[u64](n) } else { 0 }
}

/// Returns `true` when at least one microtask is queued.
export JobQueue.HasPendingJobs(&self): bool {
    return self.head < self.jobs.Len()
}
