// Why: cross-agent and host MPSC delivery needs linear, heap-safe message records plus atomic sender/receiver/cluster memory accounting.
// What: TransferredBlock, InboxRecordKind, InboxRecord, InboxEnvelope, PopRecordResult, CallReply* constants, AgentMemoryAccount, ClusterInboxAccounting, and A24DelayStep.
// How: InboxRecord carries only process-heap byte lists, PublicRef handles, and TransferredBlock metadata; AgentMemoryAccount protects outbound/inbound byte budgets with an atomic closed+refcount guard.

import oct_heap.trusted
import std.atomic

/// Whole data-cage block carried across an inbox boundary.
/// Holds only the block's cluster backing-store identity and dimensions — never a raw pointer or private cell ref.
export struct TransferredBlock {
    /// Backing-store table index in the cluster.
    export store: trusted.StoreIndex
    /// 32-bit generation counter preventing stale-index aliasing.
    export generation: u32
    /// Data-cage byte offset of the store's first byte.
    export offset: u64
    /// Current byte length at the time of packaging.
    export byte_len: u64
    /// Maximum byte length (equal to `byte_len` for fixed-length buffers).
    export max_byte_len: u64
    /// True for a `SharedArrayBuffer` block (retains a reference until deserialized or freed).
    export is_shared: bool
    /// True if the buffer is resizable / growable.
    export resizable: bool
}

/// Builds a `TransferredBlock` snapshot from a cluster `BackingStore` entry.
export TransferredBlock.FromBackingStore(store: trusted.StoreIndex, bs: trusted.BackingStore): TransferredBlock {
    return TransferredBlock(
        store: store,
        generation: bs.generation,
        offset: bs.offset,
        byte_len: bs.byte_len,
        max_byte_len: bs.max_len,
        is_shared: (bs.flags & trusted.StoreFlagShared) != 0,
        resizable: (bs.flags & trusted.StoreFlagResizable) != 0,
    )
}

/// Classification of an `InboxRecord` delivered through an agent's MPSC inbox.
export enum InboxRecordKind: u8 {
    /// Structured payload bytes, `PublicRef`s, and/or transferred data-cage blocks (`post` / `postMessage`).
    Data
    /// Host outside callback queued via `AgentRef.Post` / `oct_agent_post`.
    HostPost
    /// Outbound `agent.call` request.
    Call
    /// Reply to a pending `agent.call`.
    Reply
    /// Target back-pressure room signal sent when queued bytes drop below half `queueLimit`.
    RoomAvailable
    /// Cross-agent `Atomics.waitAsync` promise resolution.
    WaitAsyncResolve
    /// Internal `AgentLoop` job wrapper (`InboxMessage`).
    LoopJob
}

/// Cross-thread MPSC inbox payload record.
/// By construction, carries ONLY raw bytes (`HeapList[u8]`), cluster-public `PublicRef`s
/// (constructible solely via `publish.mk`), and whole transferred data-cage blocks (`TransferredBlock`).
/// Non-public pointers and private cage references cannot be placed in an `InboxRecord`.
/// Linear: allocated against the static process `Heap` (`Alloc`) so senders may exit or free their arenas
/// before the receiver consumes or drops the record; released with `Free(a)`.
export linear view struct InboxRecord {
    /// Message classification.
    export kind: InboxRecordKind
    /// Sending agent identity (`cluster = 0, slot = 0, signifier = 0` for host/external threads).
    export sender: AgentId
    /// Accounted payload byte size charged against sender until moved, then receiver.
    export accounted_bytes: u64
    /// Raw serialized payload bytes (`HeapList[u8]` backed by static process `Heap`).
    export bytes: HeapList[u8]
    /// Published cluster-public references (`PublicRef` constructible only by `publish.mk`).
    export public_refs: HeapList[PublicRef]
    /// Whole transferred/shared data-cage blocks.
    export blocks: HeapList[TransferredBlock]
    /// Host callback run on the target agent's task for `InboxRecordKind.HostPost`.
    export host_fn: ?fn(u64): void
    /// Opaque context word passed to `host_fn`.
    export host_ctx: u64
    /// Call identifier for `Call` / `Reply` records.
    export call_id: u64
    /// Wait slot ticket for `WaitAsyncResolve`.
    export wait_ticket: u32
    /// Data-cage block identity for `WaitAsyncResolve`.
    export wait_block: BlockRef
    /// Target agent that emitted a `RoomAvailable` notification.
    export room_from: AgentId
}

impl Free for InboxRecord {
    Free(self, a: &Alloc) {
        InboxRecord(
            kind: _,
            sender: _,
            accounted_bytes: _,
            bytes,
            public_refs,
            blocks,
            host_fn: _,
            host_ctx: _,
            call_id: _,
            wait_ticket: _,
            wait_block: _,
            room_from: _,
        ) := self
        bytes.Free(a)
        public_refs.Free(a)
        blocks.Free(a)
    }
}

/// Constructs an empty `InboxRecord` backed by static process `Heap` `h` (0 heap allocations until items are pushed).
export InboxRecord.Empty(h: &Heap, kind: InboxRecordKind, sender: AgentId, accounted_bytes: u64): InboxRecord {
    alloc := h.Alloc()
    return InboxRecord(
        kind: kind,
        sender: sender,
        accounted_bytes: accounted_bytes,
        bytes: HeapList[u8].New(alloc),
        public_refs: HeapList[PublicRef].New(alloc),
        blocks: HeapList[TransferredBlock].New(alloc),
        host_fn: none,
        host_ctx: 0,
        call_id: 0,
        wait_ticket: 0,
        wait_block: ZeroBlockRef,
        room_from: NewAgentId(0, 0, 0),
    )
}

/// Constructs a host callback `InboxRecord` for `AgentRef.Post`.
export InboxRecord.HostCallback(
    h: &Heap,
    sender: AgentId,
    cb: fn(u64): void,
    ctx: u64,
    accounted_bytes: u64,
): InboxRecord {
    alloc := h.Alloc()
    return InboxRecord(
        kind: InboxRecordKind.HostPost,
        sender: sender,
        accounted_bytes: accounted_bytes,
        bytes: HeapList[u8].New(alloc),
        public_refs: HeapList[PublicRef].New(alloc),
        blocks: HeapList[TransferredBlock].New(alloc),
        host_fn: some(cb),
        host_ctx: ctx,
        call_id: 0,
        wait_ticket: 0,
        wait_block: ZeroBlockRef,
        room_from: NewAgentId(0, 0, 0),
    )
}

/// Constructs an `InboxRecord` carrying raw payload bytes.
export InboxRecord.WithBytes(
    h: &Heap,
    kind: InboxRecordKind,
    sender: AgentId,
    payload: []u8,
    accounted_bytes: u64,
): OutOfMemory!InboxRecord from h {
    alloc := h.Alloc()
    var b := HeapList[u8].New(alloc)
    b.Extend(alloc, payload) else err {
        b.Free(alloc)
        fail err
    }
    return InboxRecord(
        kind: kind,
        sender: sender,
        accounted_bytes: accounted_bytes,
        bytes: b,
        public_refs: HeapList[PublicRef].New(alloc),
        blocks: HeapList[TransferredBlock].New(alloc),
        host_fn: none,
        host_ctx: 0,
        call_id: 0,
        wait_ticket: 0,
        wait_block: ZeroBlockRef,
        room_from: NewAgentId(0, 0, 0),
    )
}

/// Constructs an `InboxRecord` carrying raw bytes, `PublicRef`s (only from `publish.mk`), and whole data-cage blocks (`A27`).
export InboxRecord.WithParts(
    h: &Heap,
    kind: InboxRecordKind,
    sender: AgentId,
    payload: []u8,
    refs: []PublicRef,
    blocks_in: []TransferredBlock,
    accounted_bytes: u64,
): OutOfMemory!InboxRecord from h {
    alloc := h.Alloc()
    var b := HeapList[u8].New(alloc)
    b.Extend(alloc, payload) else err {
        b.Free(alloc)
        fail err
    }
    var pr := HeapList[PublicRef].New(alloc)
    pr.Extend(alloc, refs) else err {
        pr.Free(alloc)
        b.Free(alloc)
        fail err
    }
    var bl := HeapList[TransferredBlock].New(alloc)
    bl.Extend(alloc, blocks_in) else err {
        bl.Free(alloc)
        pr.Free(alloc)
        b.Free(alloc)
        fail err
    }
    return InboxRecord(
        kind: kind,
        sender: sender,
        accounted_bytes: accounted_bytes,
        bytes: b,
        public_refs: pr,
        blocks: bl,
        host_fn: none,
        host_ctx: 0,
        call_id: 0,
        wait_ticket: 0,
        wait_block: ZeroBlockRef,
        room_from: NewAgentId(0, 0, 0),
    )
}

/// Constructs a `WaitAsyncResolve` inbox record carrying `(ticket, block, status_byte)`.
export InboxRecord.NewWaitAsyncResolve(
    h: &Heap,
    sender: AgentId,
    ticket: u32,
    block: BlockRef,
    timed_out: bool,
): OutOfMemory!InboxRecord from h {
    alloc := h.Alloc()
    var b := HeapList[u8].New(alloc)
    st_byte: u8 = if timed_out { WaitAsyncResultTimedOut } else { WaitAsyncResultOk }
    b.Push(alloc, st_byte) else err {
        b.Free(alloc)
        fail err
    }
    return InboxRecord(
        kind: InboxRecordKind.WaitAsyncResolve,
        sender: sender,
        accounted_bytes: 0,
        bytes: b,
        public_refs: HeapList[PublicRef].New(alloc),
        blocks: HeapList[TransferredBlock].New(alloc),
        host_fn: none,
        host_ctx: 0,
        call_id: u64(ticket),
        wait_ticket: ticket,
        wait_block: block,
        room_from: NewAgentId(0, 0, 0),
    )
}

/// Call reply status byte: succeeded with serialized result.
export const CallReplyOk: u8 = 0
/// Call reply status byte: rejected with serialized error.
export const CallReplyErr: u8 = 1
/// Call reply status byte: target agent terminated before settling `call_id`.
export const CallReplyTerminated: u8 = 2

/// Constructs a 1-byte `Reply` record indicating the callee terminated before settling `call_id`.
export InboxRecord.CallTerminatedReply(h: &Heap, sender: AgentId, call_id: u64): OutOfMemory!InboxRecord from h {
    var rec := try InboxRecord.WithBytes(h, InboxRecordKind.Reply, sender, [CallReplyTerminated][..], 0)
    rec.call_id = call_id
    return rec
}

/// Constructs an `InboxRecord` with explicit `kind`, `sender`, `call_id`, `payload`, and `accounted_bytes`.
export InboxRecord.WithKindAndCallId(
    h: &Heap,
    kind: InboxRecordKind,
    sender: AgentId,
    call_id: u64,
    payload: []u8,
    accounted_bytes: u64,
): OutOfMemory!InboxRecord from h {
    var rec := try InboxRecord.WithBytes(h, kind, sender, payload, accounted_bytes)
    rec.call_id = call_id
    return rec
}

/// Constructs an `InboxRecord` carrying `payload`, `refs` (`PublicRef`s), `blocks_in`, and explicit `call_id` (`A27`, `A48`, `SZ8`).
export InboxRecord.WithKindCallIdAndParts(
    h: &Heap,
    kind: InboxRecordKind,
    sender: AgentId,
    call_id: u64,
    payload: []u8,
    refs: []PublicRef,
    blocks_in: []TransferredBlock,
    accounted_bytes: u64,
): OutOfMemory!InboxRecord from h {
    var rec := try InboxRecord.WithParts(h, kind, sender, payload, refs, blocks_in, accounted_bytes)
    rec.call_id = call_id
    return rec
}

/// Optional wrapper over `CallTerminatedReply` for best-effort teardown cleanup (`04 17 step 6`).
export InboxRecord.TryCallTerminatedReply(h: &Heap, sender: AgentId, call_id: u64): ?InboxRecord from h {
    var rec := InboxRecord.WithBytes(h, InboxRecordKind.Reply, sender, [CallReplyTerminated][..], 0) else { return none }
    rec.call_id = call_id
    return some(rec)
}

/// Constructs a 0-byte `RoomAvailable` notification record.
export InboxRecord.RoomSignal(h: &Heap, from_target: AgentId): InboxRecord {
    alloc := h.Alloc()
    return InboxRecord(
        kind: InboxRecordKind.RoomAvailable,
        sender: from_target,
        accounted_bytes: 0,
        bytes: HeapList[u8].New(alloc),
        public_refs: HeapList[PublicRef].New(alloc),
        blocks: HeapList[TransferredBlock].New(alloc),
        host_fn: none,
        host_ctx: 0,
        call_id: 0,
        wait_ticket: 0,
        wait_block: ZeroBlockRef,
        room_from: from_target,
    )
}

/// Releases all heap-backed buffers owned by `self` back to `h.Alloc()`.
export InboxRecord.Release(self, h: &Heap) {
    self.Free(h.Alloc())
}

/// Returns the raw payload bytes slice.
export InboxRecord.Bytes(&self): []u8 from self {
    return self.bytes.Items()
}

/// Returns the `PublicRef` slice carried by this record (`A27`).
export InboxRecord.PublicRefs(&self): []PublicRef from self {
    return self.public_refs.Items()
}

/// Returns the whole transferred data-cage blocks carried by this record (`A27`, `A48`).
export InboxRecord.Blocks(&self): []TransferredBlock from self {
    return self.blocks.Items()
}

/// Internal MPSC queue envelope unifying `AgentLoop` job messages (`InboxMessage`)
/// and A27 `InboxRecord`s in one FIFO-per-sender queue.
export linear view struct InboxEnvelope {
    export rec: InboxRecord
    export loop_fn: ?fn(mut AgentLoop, u64): JobStatus
    export loop_arg: u64
}

impl Free for InboxEnvelope {
    Free(self, a: &Alloc) {
        InboxEnvelope(rec, loop_fn: _, loop_arg: _) := self
        rec.Free(a)
    }
}

linear struct RoomWaiterBuf {
    waiters: HeapList[AgentId]
}

NewEmptyRoomWaiters(alloc: &Alloc): atomic.Spin[RoomWaiterBuf] {
    return atomic.Spin[RoomWaiterBuf].New(RoomWaiterBuf(
        waiters: HeapList[AgentId].New(alloc),
    ))
}

/// Result of popping one record from `AgentInbox` or `AgentInboxBank`.
export enum PopRecordResult {
    /// Queue is empty and no producer is mid-push.
    Empty
    /// A producer is mid-push; caller should pause/yield and retry.
    InProgress
    /// A record was popped in FIFO-per-producer order.
    Item(env: InboxEnvelope)
}

/// Atomically subtracts `delta` from `*a` saturating at `0`, returning the previous value (`CS20`).
SatSubU64(a: &atomic.Atomic[u64], delta: u64): u64 {
    if delta == 0 {
        // acquire; pairs with AcqRel additions/subtractions on the counter
        return a.Load(atomic.Acquire)
    }
    for {
        // acquire; pairs with AcqRel additions/subtractions on the counter
        cur := a.Load(atomic.Acquire)
        next := if cur > delta { cur -% delta } else { u64(0) }
        // acq_rel/acquire; pairs with concurrent AcqRel additions and subtractions
        cas := a.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return cur
        }
    }
}

/// Per-agent atomic memory account tracking bytes queued in outbound inboxes (`outbound_bytes`)
/// and bytes moved into the agent's own task queue (`inbound_bytes`) against `memory_limit`.
export view struct AgentMemoryAccount {
    signifier: atomic.Atomic[u64]
    // A24-style closed+refcount guard protecting outbound charge/release against concurrent teardown/reset ABA.
    ops: atomic.Atomic[u64]
    memory_limit: atomic.Atomic[u64]
    outbound_bytes: atomic.Atomic[u64]
    inbound_bytes: atomic.Atomic[u64]
}

/// Constructs an inactive zeroed `AgentMemoryAccount` (`memory_limit == 0` means unlimited).
export AgentMemoryAccount.New(): AgentMemoryAccount {
    return AgentMemoryAccount(
        signifier: atomic.Atomic[u64].New(0),
        ops: atomic.Atomic[u64].New(Users64ClosedBit),
        memory_limit: atomic.Atomic[u64].New(0),
        outbound_bytes: atomic.Atomic[u64].New(0),
        inbound_bytes: atomic.Atomic[u64].New(0),
    )
}

AgentMemoryAccount.TryAcquireOp(&self, expected_sig: u64): bool {
    if expected_sig == 0 {
        return false
    }
    for {
        // acquire; pairs with ClearOnTeardown FetchOr, ResetForOccupant FetchAnd, and ReleaseOp FetchSub
        cur := self.ops.Load(atomic.Acquire)
        if (cur & Users64ClosedBit) != 0 || (cur & Users64CountMask) == Users64CountMask {
            return false
        }
        // acquire; pairs with ResetForOccupant and ClearOnTeardown Release stores
        if self.signifier.Load(atomic.Acquire) != expected_sig {
            return false
        }
        // acq_rel/acquire; pairs with ClearOnTeardown FetchOr and ReleaseOp FetchSub
        cas := self.ops.CompareExchange(cur, cur +% 1, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            // Re-verify signifier under the held op count (`A24`) so concurrent teardown/rebind never leaks through.
            // acquire; pairs with ResetForOccupant and ClearOnTeardown Release stores
            if self.signifier.Load(atomic.Acquire) != expected_sig {
                self.ReleaseOp()
                return false
            }
            return true
        }
    }
}

AgentMemoryAccount.ReleaseOp(&self) {
    // acq_rel; pairs with ClearOnTeardown Acquire loads
    _ = self.ops.FetchSub(1, atomic.AcqRel)
}

/// Resets and binds `self` to a newly claimed slot occupant (`sig`, `limit` bytes; 0 = unlimited).
export AgentMemoryAccount.ResetForOccupant(&self, sig: u64, limit: u64) {
    self.ClearOnTeardown()
    // release; pairs with Acquire loads in TryChargeOutbound/MemoryLimit
    self.memory_limit.Store(limit, atomic.Release)
    // release; pairs with Acquire loads in OutboundBytes/TryChargeOutbound
    self.outbound_bytes.Store(0, atomic.Release)
    // release; pairs with Acquire loads in InboundBytes/TryChargeOutbound
    self.inbound_bytes.Store(0, atomic.Release)
    // release; pairs with Acquire loads in TryAcquireOp
    self.signifier.Store(sig, atomic.Release)
    if sig != 0 {
        // acq_rel; pairs with TryAcquireOp Acquire loads and ClearOnTeardown FetchOr
        _ = self.ops.FetchAnd(Users64CountMask, atomic.AcqRel)
    }
}

/// Closes this account against new cross-thread operations, drains active operations, and unbinds `signifier` (`A24`).
export AgentMemoryAccount.ClearOnTeardown(&self) {
    // acq_rel; pairs with TryAcquireOp Acquire loads/CAS and ResetForOccupant FetchAnd
    _ = self.ops.FetchOr(Users64ClosedBit, atomic.AcqRel)
    for {
        // acquire; pairs with ReleaseOp FetchSub
        cur := self.ops.Load(atomic.Acquire)
        if (cur & Users64CountMask) == 0 {
            break
        }
        atomic.Pause()
    }
    // release; pairs with Acquire loads in TryAcquireOp
    self.signifier.Store(0, atomic.Release)
}

/// Returns the current outbound bytes held by messages this agent pushed to other agents' inboxes.
export AgentMemoryAccount.OutboundBytes(&self): u64 {
    // acquire; pairs with ResetForOccupant, TryChargeOutbound, and ReleaseOutbound
    return self.outbound_bytes.Load(atomic.Acquire)
}

/// Returns the current inbound bytes held by moved messages in this agent's task queue.
export AgentMemoryAccount.InboundBytes(&self): u64 {
    // acquire; pairs with ResetForOccupant, AddInbound, and ReleaseInbound
    return self.inbound_bytes.Load(atomic.Acquire)
}

/// Returns total accounted bytes (`outbound + inbound`) charged to this agent.
export AgentMemoryAccount.TotalAccountedBytes(&self): u64 {
    return self.OutboundBytes() +% self.InboundBytes()
}

/// Returns this agent's configured memory limit (`0` = unlimited).
export AgentMemoryAccount.MemoryLimit(&self): u64 {
    // acquire; pairs with ResetForOccupant release store
    return self.memory_limit.Load(atomic.Acquire)
}

/// Atomically charges `bytes` against `expected_sig`'s `outbound_bytes` if `total + bytes <= memory_limit`.
/// Returns `false` if the occupant changed or `memory_limit` would be exceeded.
export AgentMemoryAccount.TryChargeOutbound(&self, expected_sig: u64, bytes: u64): bool {
    if expected_sig == 0 {
        return false
    }
    if bytes == 0 {
        // acquire; pairs with ResetForOccupant / ClearOnTeardown release stores
        return self.signifier.Load(atomic.Acquire) == expected_sig
    }
    if !self.TryAcquireOp(expected_sig) {
        return false
    }
    defer self.ReleaseOp()
    // acquire; pairs with ResetForOccupant release store
    limit := self.memory_limit.Load(atomic.Acquire)
    for {
        // acquire; pairs with AcqRel CAS and SatSubU64 in TryChargeOutbound/ReleaseOutbound
        cur_out := self.outbound_bytes.Load(atomic.Acquire)
        // acquire; pairs with AcqRel AddInbound/ReleaseInbound
        cur_in := self.inbound_bytes.Load(atomic.Acquire)
        if bytes > 0xFFFF_FFFF_FFFF_FFFF -% cur_out {
            return false
        }
        next_out := cur_out +% bytes
        if cur_in > 0xFFFF_FFFF_FFFF_FFFF -% next_out {
            return false
        }
        if limit > 0 {
            if cur_in > limit || next_out > limit -% cur_in {
                return false
            }
        }
        // acq_rel/acquire; pairs with ReleaseOutbound and OutboundBytes
        cas := self.outbound_bytes.CompareExchange(cur_out, next_out, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
    }
}

/// Releases `bytes` from `expected_sig`'s `outbound_bytes` when the receiver moves or drops the record.
export AgentMemoryAccount.ReleaseOutbound(&self, expected_sig: u64, bytes: u64) {
    if expected_sig == 0 || bytes == 0 {
        return
    }
    if !self.TryAcquireOp(expected_sig) {
        return
    }
    defer self.ReleaseOp()
    _ = SatSubU64(&self.outbound_bytes, bytes)
}

/// Adds `bytes` to this agent's `inbound_bytes` when moving a record from its inbox to its task queue.
export AgentMemoryAccount.AddInbound(&self, bytes: u64) {
    if bytes == 0 {
        return
    }
    // acq_rel; pairs with InboundBytes acquire load
    _ = self.inbound_bytes.FetchAdd(bytes, atomic.AcqRel)
}

/// Releases `bytes` from this agent's `inbound_bytes` when a moved task completes or is dropped at teardown.
export AgentMemoryAccount.ReleaseInbound(&self, bytes: u64) {
    if bytes == 0 {
        return
    }
    _ = SatSubU64(&self.inbound_bytes, bytes)
}

/// Cluster-wide inbox byte budget seeing both sender-held (`in_inbox_bytes`) and receiver-moved (`in_task_bytes`)
/// bytes.
export view struct ClusterInboxAccounting {
    in_inbox_bytes: atomic.Atomic[u64]
    in_task_bytes: atomic.Atomic[u64]
}

/// Constructs zeroed cluster inbox accounting.
export ClusterInboxAccounting.New(): ClusterInboxAccounting {
    return ClusterInboxAccounting(
        in_inbox_bytes: atomic.Atomic[u64].New(0),
        in_task_bytes: atomic.Atomic[u64].New(0),
    )
}

/// Records `bytes` pushed into an inbox.
export ClusterInboxAccounting.AddInbox(&self, bytes: u64) {
    if bytes > 0 {
        // acq_rel; pairs with InInboxBytes acquire load
        _ = self.in_inbox_bytes.FetchAdd(bytes, atomic.AcqRel)
    }
}

/// Moves `bytes` from `in_inbox_bytes` to `in_task_bytes` when receiver dequeues a record.
export ClusterInboxAccounting.MoveToTask(&self, bytes: u64) {
    if bytes > 0 {
        _ = SatSubU64(&self.in_inbox_bytes, bytes)
        // acq_rel; pairs with CompleteTask and InTaskBytes
        _ = self.in_task_bytes.FetchAdd(bytes, atomic.AcqRel)
    }
}

/// Releases `bytes` from `in_task_bytes` when a moved record finishes processing or is dropped.
export ClusterInboxAccounting.CompleteTask(&self, bytes: u64) {
    if bytes > 0 {
        _ = SatSubU64(&self.in_task_bytes, bytes)
    }
}

/// Drops `bytes` directly from `in_inbox_bytes` when teardown discards unmoved inbox records or push rolls back.
export ClusterInboxAccounting.DropInbox(&self, bytes: u64) {
    if bytes > 0 {
        _ = SatSubU64(&self.in_inbox_bytes, bytes)
    }
}

/// Bytes currently sitting unmoved in cluster agent inboxes.
export ClusterInboxAccounting.InInboxBytes(&self): u64 {
    // acquire; pairs with AddInbox/MoveToTask/DropInbox
    return self.in_inbox_bytes.Load(atomic.Acquire)
}

/// Bytes currently moved into cluster agent task queues awaiting completion.
export ClusterInboxAccounting.InTaskBytes(&self): u64 {
    // acquire; pairs with MoveToTask/CompleteTask
    return self.in_task_bytes.Load(atomic.Acquire)
}

/// Total cluster-budgeted inbox + moved-task bytes.
export ClusterInboxAccounting.TotalBytes(&self): u64 {
    return self.InInboxBytes() +% self.InTaskBytes()
}

/// Deterministic pseudo-random spin delay injected under `StressAgentsA24` between reading an agent handle,
