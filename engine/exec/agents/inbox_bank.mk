// Why: cluster-wide cross-agent messaging needs pre-allocated per-slot inboxes, memory budgets, in-flight PublicRef root pinning, and safe teardown draining.
// What: A24DelayStep, HostPostDefaultBytes, DefaultClusterInboxSlots, and AgentInboxBank (Empty, New, Close, PrepareOccupant, PinPublicCell, UnpinPublicCell, MarkInFlightPublic, PreflightPost, PushRecord, MoveInboxBatch, CompleteConsumed, DrainOnTeardownWithCalls, DrainOnTeardown).
// How: pre-allocates fixed slot arrays on the process heap, guards pushes under the slot's cross-thread users count, pins in-flight PublicRef indices in an open-addressed atomic ring for PublicGC, and drains/replies on teardown.

import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_platform.mpsc
import std.atomic

/// Deterministic pseudo-random pause delay injected under `StressAgentsA24` between reading an agent handle,
/// taking the slot's `users` count, and performing the queue tail exchange / poke / wait completion.
export A24DelayStep(stress: u32, seed: u64): u64 {
    if (stress & StressAgentsA24) == 0 {
        return seed
    }
    next := seed *% 6_364_136_223_846_793_005 +% 1_442_695_040_888_963_407
    spins := Cast[int]((next >> 58) & 0x3F)
    for _ in 0..spins {
        atomic.Pause()
    }
    return next
}

/// Default byte charge attributed to `AgentRef.Post` host callbacks so `queueLimit` throttles floods.
export const HostPostDefaultBytes: u64 = 64

/// Default per-cluster inbox bank capacity (2,048 active simultaneous slots; slots recycle after reap).
export const DefaultClusterInboxSlots: int = 2048

/// Capacity of the lock-free in-flight `PublicRef` root table tracked per cluster.
const InFlightPubCap: int = 16384

/// In-flight pin slots per inbox slot: the default bank's `InFlightPubCap` pins over its `DefaultClusterInboxSlots`.
const PubPinsPerInboxSlot: int = InFlightPubCap / DefaultClusterInboxSlots

/// Fewest pin slots a non-empty bank keeps: one whole probe window of `PinPublicCell`.
const MinPubPins: int = 16

/// The pin-table size of a bank of `capacity` inbox slots: proportional to the capacity, at most
/// `InFlightPubCap`, and a power of two, since `PinPublicCell` masks its probe position with it.
PubPinCapFor(capacity: int): int {
    want := capacity * PubPinsPerInboxSlot
    var n := MinPubPins
    for n < want && n < InFlightPubCap {
        n = n * 2
    }
    return n
}

/// Per-cluster lock-free inbox bank holding pre-allocated `AgentInbox`es, `AgentMemoryAccount`s,
/// `ClusterInboxAccounting`, `PublicRef` in-flight roots, and `agents-a24` poison/delay tracking.
export linear mut view struct AgentInboxBank {
    heap: &Heap
    cap: int
    inboxes: HeapList[AgentInbox]
    accounts: HeapList[AgentMemoryAccount]
    poison_magic: HeapList[atomic.Atomic[u64]]
    pub_pins: HeapList[atomic.Atomic[u64]]
    pub_overflow: atomic.Atomic[u32]
    accounting: ClusterInboxAccounting
    a24_stress: atomic.Atomic[u32]
    poison_reads: atomic.Atomic[u64]
    drained_count: atomic.Atomic[u64]
    delay_seed: atomic.Atomic[u64]
}

/// Constructs an empty zero-slot `AgentInboxBank` (0 allocations; used when `octavian.Run` has no process `Heap`).
export AgentInboxBank.Empty(h: &Heap): AgentInboxBank {
    alloc := h.Alloc()
    return AgentInboxBank(
        heap: h,
        cap: 0,
        inboxes: HeapList[AgentInbox].New(alloc),
        accounts: HeapList[AgentMemoryAccount].New(alloc),
        poison_magic: HeapList[atomic.Atomic[u64]].New(alloc),
        pub_pins: HeapList[atomic.Atomic[u64]].New(alloc),
        pub_overflow: atomic.Atomic[u32].New(0),
        accounting: ClusterInboxAccounting.New(),
        a24_stress: atomic.Atomic[u32].New(0),
        poison_reads: atomic.Atomic[u64].New(0),
        drained_count: atomic.Atomic[u64].New(0),
        delay_seed: atomic.Atomic[u64].New(0xA24_5EED_0000_0001),
    )
}

/// Constructs an `AgentInboxBank` with `capacity` pre-allocated slots backed by `h`.
export AgentInboxBank.New(h: &Heap, capacity: int): OutOfMemory!AgentInboxBank {
    alloc := h.Alloc()
    var inboxes := HeapList[AgentInbox].New(alloc)
    var accounts := HeapList[AgentMemoryAccount].New(alloc)
    var poisons := HeapList[atomic.Atomic[u64]].New(alloc)
    var pub_pins := HeapList[atomic.Atomic[u64]].New(alloc)
    for _ in 0..capacity {
        ib := AgentInbox.New(h, DefaultQueueLimit) else err {
            for item := inboxes.Pop() {
                item.Close()
            }
            inboxes.FreeEmpty(alloc)
            accounts.Free(alloc)
            poisons.Free(alloc)
            pub_pins.Free(alloc)
            fail err
        }
        inboxes.Push(alloc, ib) else err {
            ib.Close()
            for item := inboxes.Pop() {
                item.Close()
            }
            inboxes.FreeEmpty(alloc)
            accounts.Free(alloc)
            poisons.Free(alloc)
            pub_pins.Free(alloc)
            fail err
        }
        accounts.Push(alloc, AgentMemoryAccount.New()) else err {
            for item := inboxes.Pop() {
                item.Close()
            }
            inboxes.FreeEmpty(alloc)
            accounts.Free(alloc)
            poisons.Free(alloc)
            pub_pins.Free(alloc)
            fail err
        }
        poisons.Push(alloc, atomic.Atomic[u64].New(0)) else err {
            for item := inboxes.Pop() {
                item.Close()
            }
            inboxes.FreeEmpty(alloc)
            accounts.Free(alloc)
            poisons.Free(alloc)
            pub_pins.Free(alloc)
            fail err
        }
    }
    if capacity > 0 {
        for _ in 0..PubPinCapFor(capacity) {
            pub_pins.Push(alloc, atomic.Atomic[u64].New(0)) else err {
                for item := inboxes.Pop() {
                    item.Close()
                }
                inboxes.FreeEmpty(alloc)
                accounts.Free(alloc)
                poisons.Free(alloc)
                pub_pins.Free(alloc)
                fail err
            }
        }
    }
    return AgentInboxBank(
        heap: h,
        cap: capacity,
        inboxes: inboxes,
        accounts: accounts,
        poison_magic: poisons,
        pub_pins: pub_pins,
        pub_overflow: atomic.Atomic[u32].New(0),
        accounting: ClusterInboxAccounting.New(),
        a24_stress: atomic.Atomic[u32].New(0),
        poison_reads: atomic.Atomic[u64].New(0),
        drained_count: atomic.Atomic[u64].New(0),
        delay_seed: atomic.Atomic[u64].New(0xA24_5EED_0000_0001),
    )
}

/// Closes all slot inboxes and frees bank buffers.
export AgentInboxBank.Close(self) {
    AgentInboxBank(
        heap,
        cap: _,
        inboxes,
        accounts,
        poison_magic,
        pub_pins,
        pub_overflow: _,
        accounting: _,
        a24_stress: _,
        poison_reads: _,
        drained_count: _,
        delay_seed: _,
    ) := self
    alloc := heap.Alloc()
    var ibs := inboxes
    for item := ibs.Pop() {
        item.Close()
    }
    ibs.FreeEmpty(alloc)
    accounts.Free(alloc)
    poison_magic.Free(alloc)
    pub_pins.Free(alloc)
}

/// Returns the slot capacity of this bank.
export AgentInboxBank.Capacity(&self): int {
    return self.cap
}

/// Returns the cluster-wide inbox/task accounting tracker.
export AgentInboxBank.Accounting(&self): &ClusterInboxAccounting from self {
    return &self.accounting
}

/// Enables or disables `agents-a24` stress delays and record poisoning on this bank.
export AgentInboxBank.SetA24Stress(&self, enabled: bool) {
    v: u32 = if enabled { StressAgentsA24 } else { 0 }
    // release; pairs with Acquire loads in PushRecord/PrepareSlot/DrainOnTeardown
    self.a24_stress.Store(v, atomic.Release)
    for i in 0..self.cap {
        self.inboxes.Items()[i].SetA24Stress(enabled)
    }
}

/// Returns the total number of `AgentRecordPoisonMagic` reads observed under `users` guards (`0` invariant for A24).
export AgentInboxBank.PoisonReads(&self): u64 {
    // acquire; pairs with FetchAdd in PushRecord
    return self.poison_reads.Load(atomic.Acquire)
}

/// Returns total unmoved records drained on teardown across all slots of this bank.
export AgentInboxBank.DrainedCount(&self): u64 {
    // acquire; pairs with FetchAdd in DrainOnTeardown
    return self.drained_count.Load(atomic.Acquire)
}

/// Returns `&AgentInbox` for `slot_idx`, or `none` if out of bounds.
export AgentInboxBank.InboxAt(&self, slot_idx: u32): ?&AgentInbox from self {
    if Cast[int](slot_idx) >= self.cap {
        return none
    }
    return some(&self.inboxes.Items()[Cast[int](slot_idx)])
}

/// Returns `&AgentMemoryAccount` for `slot_idx`, or `none` if out of bounds.
export AgentInboxBank.AccountAt(&self, slot_idx: u32): ?&AgentMemoryAccount from self {
    if Cast[int](slot_idx) >= self.cap {
        return none
    }
    return some(&self.accounts.Items()[Cast[int](slot_idx)])
}

/// Marks slot `slot_idx` as poisoned after teardown drained `users` (`A24`).
export AgentInboxBank.PoisonSlot(&self, slot_idx: u32) {
    if Cast[int](slot_idx) < self.cap {
        // release; pairs with Acquire check in PushRecord under UserCount
        self.poison_magic.Items()[Cast[int](slot_idx)].Store(AgentRecordPoisonMagic, atomic.Release)
    }
}

/// Clears slot `slot_idx` poison and prepares its inbox & memory account for a newly spawned occupant (`sig`)
/// BEFORE `mb.AckSpawn` publishes the new `AgentId`.
export AgentInboxBank.PrepareOccupant(&self, slot_idx: u32, sig: u64, queue_limit: u64, memory_limit: u64) {
    if Cast[int](slot_idx) >= self.cap {
        return
    }
    i := Cast[int](slot_idx)
    // release; pairs with Acquire load in PushRecord
    self.poison_magic.Items()[i].Store(0, atomic.Release)
    self.inboxes.Items()[i].PrepareForOccupant(queue_limit)
    self.accounts.Items()[i].ResetForOccupant(sig, memory_limit)
    self.inboxes.Items()[i].SetReadySig(sig)
}

/// Atomically pins cluster-public cell index `idx` as an active in-flight root for `PublicGC` (`SZ8`, `A27`).
/// Fails closed: returns false, pinning nothing, when the pin table has no slot left for `idx`, so a
/// caller never queues a `PublicRef` that `MarkInFlightPublic` would not root. A null-region index needs no pin.
export AgentInboxBank.PinPublicCell(&self, idx: u32): bool {
    pins := self.pub_pins.Items()
    n := pins.Len()
    if idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return true
    }
    if n == 0 {
        // relaxed; a diagnostic count of refused pins, never read for rooting
        _ = self.pub_overflow.FetchAdd(1, atomic.Relaxed)
        return false
    }
    idx_u64 := u64(idx)
    start := Cast[int]((idx_u64 *% 2654435761) & Cast[u64](n - 1))
    // 1. Coalesce onto an existing slot for `idx` in a bounded probe window.
    probe := if n < 16 { n } else { 16 }
    for step in 0..probe {
        pos := (start + step) & (n - 1)
        for {
            // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
            v := pins[pos].Load(atomic.Acquire)
            if v == 0 || (v & 0xFFFF_FFFF) != idx_u64 {
                break
            }
            cnt := v >> 32
            if cnt >= 0xFFFF_FFFE {
                break
            }
            next := ((cnt +% 1) << 32) | idx_u64
            // acq_rel/acquire; pairs with MarkInFlightPublic and UnpinPublicCell
            cas := pins[pos].CompareExchange(v, next, atomic.AcqRel, atomic.Acquire)
            if cas.ok {
                return true
            }
        }
    }
    // 2. Claim an empty slot anywhere in the ring (or coalesce if encountered).
    for step in 0..n {
        pos := (start + step) & (n - 1)
        for {
            // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
            v := pins[pos].Load(atomic.Acquire)
            if v == 0 {
                // acq_rel/acquire; pairs with MarkInFlightPublic and UnpinPublicCell
                cas := pins[pos].CompareExchange(0, (u64(1) << 32) | idx_u64, atomic.AcqRel, atomic.Acquire)
                if cas.ok {
                    return true
                }
                continue
            }
            if (v & 0xFFFF_FFFF) == idx_u64 {
                cnt := v >> 32
                if cnt < 0xFFFF_FFFE {
                    next := ((cnt +% 1) << 32) | idx_u64
                    // acq_rel/acquire; pairs with MarkInFlightPublic and UnpinPublicCell
                    cas := pins[pos].CompareExchange(v, next, atomic.AcqRel, atomic.Acquire)
                    if cas.ok {
                        return true
                    }
                    continue
                }
            }
            break
        }
    }
    // relaxed; a diagnostic count of refused pins, never read for rooting
    _ = self.pub_overflow.FetchAdd(1, atomic.Relaxed)
    return false
}

/// Atomically decrements one in-flight `PublicGC` root pin for cluster-public cell index `idx` (`SZ8`, `A27`).
export AgentInboxBank.UnpinPublicCell(&self, idx: u32) {
    pins := self.pub_pins.Items()
    n := pins.Len()
    if n == 0 || idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return
    }
    idx_u64 := u64(idx)
    start := Cast[int]((idx_u64 *% 2654435761) & Cast[u64](n - 1))
    for step in 0..n {
        pos := (start + step) & (n - 1)
        for {
            // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
            v := pins[pos].Load(atomic.Acquire)
            if (v & 0xFFFF_FFFF) != idx_u64 {
                break
            }
            cnt := v >> 32
            if cnt == 0 {
                break
            }
            next := if cnt == 1 { u64(0) } else { ((cnt -% 1) << 32) | idx_u64 }
            // acq_rel/acquire; pairs with MarkInFlightPublic and PinPublicCell
            cas := pins[pos].CompareExchange(v, next, atomic.AcqRel, atomic.Acquire)
            if cas.ok {
                return
            }
        }
    }
}

/// Pins every `PublicRef` in `refs` as an active in-flight root for `PublicGC` (`SZ8`, `A27`), all or none
///: when the pin table refuses one, unpins exactly the pins this call took and returns false. Pins are
/// counted per cell, so the rollback leaves every other in-flight record's pins, shared cells included, as they were.
export AgentInboxBank.PinPublicRefs(&self, refs: []PublicRef): bool {
    for i in 0..refs.Len() {
        if !self.PinPublicCell(refs[i].Index()) {
            self.UnpinPublicRefs(refs[..i])
            return false
        }
    }
    return true
}

/// Unpins every `PublicRef` in `refs` once removed from waiting queues or dropped (`SZ8`, `A27`).
export AgentInboxBank.UnpinPublicRefs(&self, refs: []PublicRef) {
    for pr in refs {
        self.UnpinPublicCell(pr.Index())
    }
}

/// Unpins every `PublicRef` carried by `rec` after receiver consumption or teardown drain (`SZ8`, `A27`).
export AgentInboxBank.UnpinRecordPublicRefs(&self, rec: &InboxRecord) {
    self.UnpinPublicRefs(rec.PublicRefs())
}

/// Marks all in-flight `PublicRef`s held in cluster inboxes or waiting calls during `PublicGC` (`SZ8`, `A27`).
export AgentInboxBank.MarkInFlightPublic(&self, pgc: &halo.PublicGC, c: &cage.Cage, bt: &trusted.BlockTable, cycle: u32) {
    pins := self.pub_pins.Items()
    for i in 0..pins.Len() {
        // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
        v := pins[i].Load(atomic.Acquire)
        if (v >> 32) > 0 {
            idx := Trunc[u32](v & 0xFFFF_FFFF)
            if idx != 0 {
                _ = pgc.MarkPublicRef(c, bt, idx, cycle)
            }
        }
    }
}

/// Preflight check for `agent.post`: verifies target liveness under `users` and returns remaining `queueLimit` room
/// BEFORE serialization detaches transfer `ArrayBuffer`s (`04 6`).
export AgentInboxBank.PreflightPost(&self, reg: &AgentRegistry, target: AgentId): (status: InboxPushStatus, remaining: u64) {
    slot := reg.LookupLive(target) else {
        return (status: InboxPushStatus.Closed, remaining: 0)
    }
    inbox := self.InboxAt(target.slot) else {
        return (status: InboxPushStatus.Closed, remaining: 0)
    }
    count := slot.TryAcquireUser(target.signifier) else {
        return (status: InboxPushStatus.Closed, remaining: 0)
    }
    defer count.Release()
    if !inbox.IsReadyFor(target.signifier) {
        return (status: InboxPushStatus.Closed, remaining: 0)
    }
    lim := inbox.QueueLimit()
    // acquire; pairs with AcqRel CAS/SatSubU64 on in_queued_bytes
    cur := inbox.in_queued_bytes.Load(atomic.Acquire)
    if lim == 0 || cur >= lim {
        return (status: InboxPushStatus.WouldBlock, remaining: 0)
    }
    return (status: InboxPushStatus.Ok, remaining: lim -% cur)
}

/// Checks whether slot `slot_idx` currently carries `AgentRecordPoisonMagic`.
export AgentInboxBank.IsPoisoned(&self, slot_idx: u32): bool {
    if Cast[int](slot_idx) >= self.cap {
        return false
    }
    // acquire; pairs with Release stores in PoisonSlot and PrepareOccupant
    return self.poison_magic.Items()[Cast[int](slot_idx)].Load(atomic.Acquire) == AgentRecordPoisonMagic
}

AgentInboxBank.NextDelay(&self, stress: u32) {
    if (stress & StressAgentsA24) == 0 {
        return
    }
    // relaxed; PRNG seed diversity for stress delay injection
    s := self.delay_seed.FetchAdd(0x9E37_79B9_7F4A_7C15, atomic.Relaxed)
    _ = A24DelayStep(stress, s)
}

/// Pushes `rec` into `target`'s inbox under the `users` guard, charging `rec.accounted_bytes` to
/// `rec.sender` (if nonzero) and checking `target`'s `queueLimit`, then issuing `WakePark` (`NotifyOne`).
/// If `notify_room` is true and `WouldBlock`, registers `rec.sender` for a `"room"` signal.
/// Always consumes `rec` (releasing it back to `self.heap.Alloc()` on failure).
export AgentInboxBank.PushRecord(
    &self,
    reg: &AgentRegistry,
    target: AgentId,
    rec: InboxRecord,
    notify_room: bool,
): InboxPushStatus {
    alloc := self.heap.Alloc()
    slot := reg.LookupLive(target) else {
        rec.Free(alloc)
        return InboxPushStatus.Closed
    }
    inbox := self.InboxAt(target.slot) else {
        rec.Free(alloc)
        return InboxPushStatus.Closed
    }

    // acquire; pairs with SetA24Stress release store
    stress := self.a24_stress.Load(atomic.Acquire)
    self.NextDelay(stress)

    count := slot.TryAcquireUser(target.signifier) else {
        rec.Free(alloc)
        return InboxPushStatus.Closed
    }
    defer count.Release()

    // Reject pushes arriving after slot Claim but before `PrepareOccupant` cleared poison and bound limits (`A24`).
    if !inbox.IsReadyFor(target.signifier) {
        rec.Free(alloc)
        return InboxPushStatus.Closed
    }

    // Under A24 UserCount, verify the target slot's record is not poisoned, and inject optional stress delay.
    if self.IsPoisoned(target.slot) {
        // acq_rel; pairs with Acquire loads in PoisonReads
        _ = self.poison_reads.FetchAdd(1, atomic.AcqRel)
    }
    self.NextDelay(stress)

    msg_bytes := rec.accounted_bytes
    sender_id := rec.sender
    var charged_sender := false

    if msg_bytes == 0 && rec.kind == InboxRecordKind.HostPost {
        lim := inbox.QueueLimit()
        // acquire; pairs with AcqRel CAS/SatSubU64 on in_queued_bytes
        cur := inbox.in_queued_bytes.Load(atomic.Acquire)
        if lim == 0 || cur >= lim {
            rec.Free(alloc)
            return InboxPushStatus.WouldBlock
        }
    } else if msg_bytes > 0 {
        if sender_id.signifier != 0 {
            if sa := self.AccountAt(sender_id.slot) {
                if !sa.TryChargeOutbound(sender_id.signifier, msg_bytes) {
                    rec.Free(alloc)
                    return InboxPushStatus.OutOfMemory
                }
                charged_sender = true
            }
        }
        // Reserve target `in_queued_bytes` against `queue_limit`.
        var reserved := false
        for {
            lim := inbox.QueueLimit()
            // acquire; pairs with AcqRel CAS/SatSubU64 on in_queued_bytes
            cur := inbox.in_queued_bytes.Load(atomic.Acquire)
            if cur > lim || msg_bytes > (lim -% cur) {
                if notify_room && sender_id.signifier != 0 {
                    if inbox.TryRegisterRoomWaiterOrShouldRetry(sender_id, msg_bytes, lim) {
                        continue
                    }
                }
                if charged_sender {
                    if sa := self.AccountAt(sender_id.slot) {
                        sa.ReleaseOutbound(sender_id.signifier, msg_bytes)
                    }
                }
                rec.Free(alloc)
                return InboxPushStatus.WouldBlock
            }
            next := cur +% msg_bytes
            // acq_rel; pairs with Move/Drain SatSubU64 and concurrent Push CAS
            cas := inbox.in_queued_bytes.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
            if cas.ok {
                reserved = true
                break
            }
        }
        _ = reserved
        self.accounting.AddInbox(msg_bytes)
    }

    // [B-2]: a record whose refs the pin table cannot all root is refused, never queued with an unrooted
    // `PublicRef`; `OutOfMemory`, not `WouldBlock`, since a full pin table sends no `"room"` signal to wait for.
    if !self.PinPublicRefs(rec.PublicRefs()) {
        if msg_bytes > 0 {
            _ = SatSubU64(&inbox.in_queued_bytes, msg_bytes)
            self.accounting.DropInbox(msg_bytes)
            if charged_sender {
                if sa := self.AccountAt(sender_id.slot) {
                    sa.ReleaseOutbound(sender_id.signifier, msg_bytes)
                }
            }
        }
        rec.Free(alloc)
        return InboxPushStatus.OutOfMemory
    }

    // acq_rel; pairs with Pop/Drain SatSubU64 and PendingCount Acquire loads
    _ = inbox.pending_count.FetchAdd(1, atomic.AcqRel)
    self.NextDelay(stress)

    env := InboxEnvelope(rec: rec, loop_fn: none, loop_arg: 0)
    inbox.queue.Push(env) else {
        _ = SatSubU64(&inbox.pending_count, 1)
        if msg_bytes > 0 {
            _ = SatSubU64(&inbox.in_queued_bytes, msg_bytes)
            self.accounting.DropInbox(msg_bytes)
            if charged_sender {
                if sa := self.AccountAt(sender_id.slot) {
                    sa.ReleaseOutbound(sender_id.signifier, msg_bytes)
                }
            }
        }
        self.UnpinRecordPublicRefs(&env.rec)
        env.Free(alloc)
        return InboxPushStatus.OutOfMemory
    }
    slot.WakePark()
    return InboxPushStatus.Ok
}

/// Pops one `InboxEnvelope` from `target_id`'s inbox, transferring accounting from sender to receiver
/// and issuing 0-byte `RoomAvailable` notifications if queued bytes dropped to or below half `queueLimit` (`04 12.2`).
export AgentInboxBank.PopToReceiver(&self, reg: &AgentRegistry, target_id: AgentId): PopRecordResult from self {
    inbox := self.InboxAt(target_id.slot) else {
        return PopRecordResult.Empty
    }
    match inbox.queue.Pop() {
        .Item(val: env) {
            InboxEnvelope(rec, loop_fn, loop_arg) := env
            _ = SatSubU64(&inbox.pending_count, 1)
            b := rec.accounted_bytes
            if b > 0 {
                prev := SatSubU64(&inbox.in_queued_bytes, b)
                new_q := if prev > b { prev -% b } else { 0 }
                if rec.sender.signifier != 0 {
                    if sa := self.AccountAt(rec.sender.slot) {
                        sa.ReleaseOutbound(rec.sender.signifier, b)
                    }
                }
                if ra := self.AccountAt(target_id.slot) {
                    ra.AddInbound(b)
                }
                self.accounting.MoveToTask(b)
                lim := inbox.QueueLimit()
                half := lim >> 1
                if new_q <= half {
                    var waiters := inbox.DrainRoomWaiters()
                    w_items := waiters.Items()
                    for i in 0..w_items.Len() {
                        sig_rec := InboxRecord.RoomSignal(self.heap, target_id)
                        _ = self.PushRecord(reg, w_items[i], sig_rec, false)
                    }
                    waiters.Free(self.heap.Alloc())
                }
            }
            return PopRecordResult.Item(env: InboxEnvelope(rec: rec, loop_fn: loop_fn, loop_arg: loop_arg))
        }
        .InProgress {
            return PopRecordResult.InProgress
        }
        .Empty {
            return PopRecordResult.Empty
        }
    }
}

/// Releases receiver inbound accounting & cluster task accounting once a moved record finishes or is dropped.
export AgentInboxBank.CompleteConsumed(&self, receiver_slot: u32, accounted_bytes: u64) {
    if accounted_bytes == 0 {
        return
    }
    if ra := self.AccountAt(receiver_slot) {
        ra.ReleaseInbound(accounted_bytes)
    }
    self.accounting.CompleteTask(accounted_bytes)
}

/// Teardown drain: after `slot.CloseUsers()` has drained all active users, drains all unmoved inbox records,
/// replies with `AgentTerminatedError` to any pending `Call` records when `reg_opt` is `some(reg)`, releases
/// sender/cluster byte accounting, and resets slot inbox state.
export AgentInboxBank.DrainOnTeardownWithCalls(&self, reg_opt: ?&AgentRegistry, self_id: AgentId) {
    slot_idx := self_id.slot
    inbox := self.InboxAt(slot_idx) else {
        return
    }
    inbox.ClearReadySig()
    alloc := self.heap.Alloc()
    var drained: u64 = 0
    for {
        match inbox.queue.Pop() {
            .Item(val: env) {
                InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
                _ = SatSubU64(&inbox.pending_count, 1)
                if rec.kind == InboxRecordKind.Call && rec.sender.signifier != 0 {
                    if reg := reg_opt {
                        if rep := InboxRecord.TryCallTerminatedReply(self.heap, self_id, rec.call_id) {
                            _ = self.PushRecord(reg, rec.sender, rep, false)
                        }
                    }
                }
                b := rec.accounted_bytes
                if b > 0 {
                    _ = SatSubU64(&inbox.in_queued_bytes, b)
                    if rec.sender.signifier != 0 {
                        if sa := self.AccountAt(rec.sender.slot) {
                            sa.ReleaseOutbound(rec.sender.signifier, b)
                        }
                    }
                    self.accounting.DropInbox(b)
                }
                self.UnpinRecordPublicRefs(&rec)
                rec.Free(alloc)
                drained += 1
            }
            .InProgress {
                atomic.Pause()
            }
            .Empty {
                break
            }
        }
    }
    // 04 17 step 6: wake any `agent.call` senders waiting on `queueLimit` room so they observe `Closed` and reject.
    var waiters := inbox.DrainRoomWaiters()
    if reg := reg_opt {
        w_items := waiters.Items()
        for wi in 0..w_items.Len() {
            sig_rec := InboxRecord.RoomSignal(self.heap, self_id)
            _ = self.PushRecord(reg, w_items[wi], sig_rec, false)
        }
    }
    waiters.Free(alloc)
    if drained > 0 {
        // acq_rel; pairs with DrainedCount Acquire loads
        _ = self.drained_count.FetchAdd(drained, atomic.AcqRel)
    }
    inbox.ResetAfterDrain()
    if acct := self.AccountAt(slot_idx) {
        rem_in := acct.InboundBytes()
        if rem_in > 0 {
            acct.ReleaseInbound(rem_in)
            self.accounting.CompleteTask(rem_in)
        }
        acct.ClearOnTeardown()
    }
    // acquire; pairs with SetA24Stress release store
    if (self.a24_stress.Load(atomic.Acquire) & StressAgentsA24) != 0 {
        self.PoisonSlot(slot_idx)
    }
}

/// Drains and frees all unmoved inbox records on teardown without `Call` replies.
export AgentInboxBank.DrainOnTeardown(&self, slot_idx: u32) {
    self.DrainOnTeardownWithCalls(none, NewAgentId(0, slot_idx, 0))
}

/// FIFO queue holding `InboxRecord`s temporarily deferred by a replay `before_deliver` barrier.
/// Allocates zero heap memory until the first deferred record is pushed.
export linear mut view struct DeferredInboxQueue {
    q: mpsc.Queue[InboxRecord]
    len: atomic.Atomic[u32]
}

/// Creates an empty `DeferredInboxQueue` backed by process heap `h`.
export DeferredInboxQueue.New(h: &Heap): OutOfMemory!DeferredInboxQueue {
    q := try mpsc.Queue[InboxRecord].New(h)
    return DeferredInboxQueue(q: q, len: atomic.Atomic[u32].New(0))
}

/// Hard cap on simultaneously deferred replay `InboxRecord`s per agent.
export const MaxDeferredReplayInbox: int = 4096

/// Enqueues a deferred `InboxRecord` at the FIFO tail.
/// Fails with `OutOfMemory` (caller retains `rec`) when `MaxDeferredReplayInbox` is reached or heap OOM occurs.
export DeferredInboxQueue.Push(&self, rec: InboxRecord): OutOfMemory!void {
    if self.Len() >= MaxDeferredReplayInbox {
        fail OutOfMemory
    }
    try self.q.Push(rec)
    // acq_rel; pairs with Len Acquire loads and Pop FetchSub
    _ = self.len.FetchAdd(1, atomic.AcqRel)
}

/// Pops the oldest deferred `InboxRecord` in FIFO order.
export DeferredInboxQueue.Pop(&self): ?InboxRecord {
    match self.q.Pop() {
        .Item(val: rec) {
            // acq_rel; pairs with Len Acquire loads and Push FetchAdd
            _ = self.len.FetchSub(1, atomic.AcqRel)
            return some(rec)
        }
        .InProgress {
            return none
        }
        .Empty {
            return none
        }
    }
}

/// Returns the number of deferred `InboxRecord`s currently queued.
export DeferredInboxQueue.Len(&self): int {
    // acquire; pairs with Push/Pop AcqRel len updates
    return int(self.len.Load(atomic.Acquire))
}

/// Releases an empty `DeferredInboxQueue`. Caller must drain all records first.
export DeferredInboxQueue.CloseEmpty(self) {
    DeferredInboxQueue(q, len: _) := self
    q.Close()
}
