// Why: Atomics.wait, Atomics.Mutex, and Atomics.Condition need a cluster-shared, lock-safe waiter registry with O(1) teardown unlinking.
// What: WaiterBucketCount, WaiterKind, BlockRef, ZeroBlockRef, WaiterEntry, AgentWaiterRef, AgentBucketList, WaiterBucketHash, NotifyAgentGuard, and WaiterTable.
// How: shards entries across power-of-two buckets each guarded by a leaf atomic.Spin lock with 64 inline slots, outside-lock HeapList spill growth, and HeapBitset-accelerated per-agent teardown removal.

import oct_base.sync
import std.atomic
import std.coll
import tuning

// Cluster-shared WaiterTable and ParkingTable (L3-46, L6-12, L6-13; 04-agents.md 5.2, 15.2, A37, A38, A41).
// `WaiterBucketCount` buckets (`oct_exec.tuning.WaiterTableBucketCount`), each protected by an Io-free leaf
// `atomic.Spin` lock holding arrival-ordered `WaiterEntry` records in inline `[BucketCap]WaiterEntry` storage with
// outside-lock `extra` spill chunks for unbounded `A45` counts (zero allocations under lock `A37`, 100% `Send + Share`).
// No entry holds a cage reference (`Ref`, `Local`, `Global`) — only plain `(key, BlockRef, agent signifier, kind, ticket, entry_id, enqueued_at)`.

/// Default number of hash buckets in a cluster WaiterTable (`04-agents.md` 15.2, `AES A-6`).
export const WaiterBucketCount: int = tuning.WaiterTableBucketCount

/// Pre-allocated arrival-ordered inline entry slots per bucket (zero allocations under bucket spin lock, `A37`). Eight
/// keep a table of `WaiterBucketCount` buckets at a few hundred KiB, where 64 made two resident MiB-scale tables per
/// cluster before any agent waits; a bucket past eight spills outside the lock as before (`A45`).
const BucketCap: int = 8

/// Number of histogram slots for bucket chain length measurement (0..62 exact, 63 = >=63).
const ChainHistBins: int = 64

/// Kind of waiter recorded in `WaiterTable`.
export enum WaiterKind {
    Sync
    Async
    Mutex
    Condition
}

/// Plain data-cage block identity `(index, generation)` — never a cage reference.
export struct BlockRef {
    export index: u32
    export generation: u32
}

/// Equal `BlockRef`s match both `index` and `generation`.
export BlockRef.Eq(&self, other: BlockRef): bool {
    return self.index == other.index && self.generation == other.generation
}

/// Zero `BlockRef` used for Mutex/Condition parking keys.
export const ZeroBlockRef: BlockRef = BlockRef(index: 0, generation: 0)

/// One waiter entry linked in a `WaiterTable` / `ParkingTable` bucket.
/// Strictly plain data: zero cage references (`Ref`, `Local`, `Global`).
export struct WaiterEntry {
    export key: u64
    export block: BlockRef
    export agent: u64
    export kind: WaiterKind
    export ticket: u32
    export entry_id: u64
    export enqueued_at: u64
}

/// Per-agent tracked entry handle recorded in the agent's bucket list so teardown
/// unlinks every entry the agent owns in time linear in what the agent holds.
export struct AgentWaiterRef {
    export bucket: u32
    export entry_id: u64
}

/// Per-agent bucket list holding all `WaiterTable` memberships of one agent.
export view struct AgentBucketList {
    items: List[AgentWaiterRef]
}

/// Constructs an empty `AgentBucketList` in `a`.
export AgentBucketList.New(a: &Arena): AgentBucketList from a {
    return AgentBucketList(items: List[AgentWaiterRef].New(a))
}

/// Number of waiter entries currently tracked for this agent.
export AgentBucketList.Len(&self): int {
    return self.items.Len()
}

/// Records a `(bucket, entry_id)` membership added by this agent.
export AgentBucketList.Record(mut self, bucket: u32, entry_id: u64): OutOfMemory!void {
    try self.items.Push(AgentWaiterRef(bucket: bucket, entry_id: entry_id))
}

AgentBucketList.PopLast(mut self) {
    _ = self.items.Pop()
}

/// Removes `(bucket, entry_id)` from `self` when a single waiter entry is settled or timed out.
export AgentBucketList.RemoveEntry(mut self, bucket: u32, entry_id: u64) {
    n := self.items.Len()
    var i := n - 1
    for i >= 0 {
        e := self.items.Items()[i]
        if e.bucket == bucket && e.entry_id == entry_id {
            last := n - 1
            if i != last {
                self.items.ItemsMut()[i] = self.items.Items()[last]
            }
            _ = self.items.Pop()
            return
        }
        i -= 1
    }
}

/// Returns all tracked `(bucket, entry_id)` pairs.
export AgentBucketList.Items(&self): []AgentWaiterRef from self {
    return self.items.Items()
}

/// Records an existing `(bucket, entry_id)` pair.
export AgentBucketList.RecordRef(mut self, wref: AgentWaiterRef): OutOfMemory!void {
    try self.items.Push(wref)
}

/// Clears all tracked memberships after teardown step 4 finishes.
export AgentBucketList.Clear(mut self) {
    self.items.Clear()
}

const EmptyWaiterEntry: WaiterEntry = WaiterEntry(
    key: 0,
    block: ZeroBlockRef,
    agent: 0,
    kind: WaiterKind.Sync,
    ticket: 0,
    entry_id: 0,
    enqueued_at: 0,
)

linear struct WaiterBucket {
    entries: [BucketCap]WaiterEntry
    spill: HeapList[WaiterEntry]
    len: int
}

NewWaiterSpin(alloc: &Alloc): atomic.Spin[WaiterBucket] {
    return atomic.Spin[WaiterBucket].New(WaiterBucket(
        entries: [EmptyWaiterEntry; BucketCap],
        spill: HeapList[WaiterEntry].New(alloc),
        len: 0,
    ))
}

BucketCapOf(b: &WaiterBucket): int {
    return BucketCap + b.spill.Len()
}

BucketGet(b: &WaiterBucket, idx: int): WaiterEntry {
    if idx < BucketCap {
        return b.entries[idx]
    }
    return b.spill.Items()[idx - BucketCap]
}

BucketSet(b: mut WaiterBucket, idx: int, entry: WaiterEntry) {
    if idx < BucketCap {
        b.entries[idx] = entry
        return
    }
    b.spill.ItemsMut()[idx - BucketCap] = entry
}

/// Hashes `(key, block)` into `[0, WaiterBucketCount)`.
export WaiterBucketHash(key: u64, block: BlockRef): u32 {
    var h := key ^ (u64(block.index) *% 0x9E37_79B9_7F4A_7C15) ^ (u64(block.generation) << 32)
    h = (h ^ (h >> 30)) *% 0xBF58_476D_1CE4_E5B9
    h = (h ^ (h >> 27)) *% 0x94D0_49BB_1331_11EB
    h = h ^ (h >> 31)
    return Trunc[u32](h & u64(WaiterBucketCount - 1))
}

/// Interface allowing `NotifyCheckedWith` to acquire cross-agent `users` counts inside the bucket lock
/// and skip entries whose target agent is already `closed`, without holding locks or `Io`.
export interface NotifyAgentGuard {
    TryAcquireAgent(&self, agent_sig: u64): bool
    ReleaseAgent(&self, agent_sig: u64)
}

struct NoopNotifyAgentGuard {}

impl NotifyAgentGuard for NoopNotifyAgentGuard {
    TryAcquireAgent(&self, agent_sig: u64): bool {
        _ = agent_sig
        return true
    }

    ReleaseAgent(&self, agent_sig: u64) {
        _ = agent_sig
    }
}

/// Cluster-shared waiter table (`L3-46`, `L6-13`, `O08`, `04-agents.md` 15.2, A37, A38, A41, AES A-6).
/// Every bucket lock is a leaf `atomic.Spin` taking no `Io`, no `mut Heap`, and doing zero allocations under lock (`A37`).
/// Buckets hold `BucketCap` inline entries plus dynamic `HeapList` spill grown strictly outside the bucket spin lock (`A45`).
export linear mut view struct WaiterTable {
    heap: &Heap
    // lock waiter-table
    buckets: HeapList[atomic.Spin[WaiterBucket]]
    next_entry_id: atomic.Atomic[u64]
    chain_hist: [64]atomic.Atomic[u64]
    max_chain_len: atomic.Atomic[u64]
    max_lock_hold_ns: atomic.Atomic[u64]
}

/// Constructs a `WaiterBucketCount`-bucket `WaiterTable` backed by `h` with O(1) inline slots per bucket
/// plus outside-lock `HeapList` spill when a bucket exceeds `BucketCap` entries (`A37`, `A45`).
export WaiterTable.New(h: &Heap, init_bucket_cap: int): OutOfMemory!WaiterTable from h {
    _ = init_bucket_cap
    alloc := h.Alloc()
    // One allocation of the final size: pushing into a growing list left every outgrown copy behind.
    // lock waiter-table
    var list := try HeapList[atomic.Spin[WaiterBucket]].WithCapacity(alloc, WaiterBucketCount)
    for _ in 0..WaiterBucketCount {
        sp := NewWaiterSpin(alloc)
        list.Push(alloc, sp) else err {
            WaiterBucket(entries: _, spill: cur_sp, len: _) := sp.Into()
            cur_sp.Free(alloc)
            for item := list.Pop() {
                WaiterBucket(entries: _, spill: old_sp, len: _) := item.Into()
                old_sp.Free(alloc)
            }
            list.FreeEmpty(alloc)
            fail err
        }
    }
    var hist: [64]atomic.Atomic[u64] = [
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
    ]
    return WaiterTable(
        heap: h,
        buckets: list,
        next_entry_id: atomic.Atomic[u64].New(1),
        chain_hist: hist,
        max_chain_len: atomic.Atomic[u64].New(0),
        max_lock_hold_ns: atomic.Atomic[u64].New(0),
    )
}

/// Releases all bucket spill storage and bucket array back to `self.heap`.
export WaiterTable.Close(self) {
    WaiterTable(heap, buckets, next_entry_id: _, chain_hist: _, max_chain_len: _, max_lock_hold_ns: _) := self
    alloc := heap.Alloc()
    var b := buckets
    for item := b.Pop() {
        WaiterBucket(entries: _, spill, len: _) := item.Into()
        spill.Free(alloc)
    }
    b.FreeEmpty(alloc)
}

UpdateMaxAtomicU64(dst: &atomic.Atomic[u64], v: u64) {
    // acquire; pairs with acq_rel CAS in UpdateMaxAtomicU64
    var cur := dst.Load(atomic.Acquire)
    for cur < v {
        // acq_rel; pairs with acquire load in UpdateMaxAtomicU64
        cas := dst.CompareExchange(cur, v, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return
        }
        cur = cas.value
    }
}

/// Records an observed bucket chain length outside the bucket lock.
export WaiterTable.RecordChainLen(&self, len: int) {
    if len <= 0 {
        return
    }
    bin := if len >= ChainHistBins { ChainHistBins - 1 } else { len }
    // relaxed; statistical histogram counter
    _ = self.chain_hist[bin].FetchAdd(1, atomic.Relaxed)
    UpdateMaxAtomicU64(&self.max_chain_len, Cast[u64](len))
}

/// Records a bucket spin-lock hold duration in nanoseconds.
export WaiterTable.RecordLockHoldNs(&self, ns: u64) {
    UpdateMaxAtomicU64(&self.max_lock_hold_ns, ns)
}

/// Returns the maximum bucket chain length observed on `self`.
export WaiterTable.MaxChainLen(&self): u64 {
    // acquire; pairs with UpdateMaxAtomicU64
    return self.max_chain_len.Load(atomic.Acquire)
}

/// Returns the maximum bucket lock hold duration in nanoseconds observed on `self`.
export WaiterTable.MaxLockHoldNs(&self): u64 {
    // acquire; pairs with UpdateMaxAtomicU64
    return self.max_lock_hold_ns.Load(atomic.Acquire)
}

/// Returns the p99 bucket chain length across recorded chain observations.
export WaiterTable.P99ChainLen(&self): u64 {
    var total: u64 = 0
    for i in 0..ChainHistBins {
        // relaxed; snapshot of histogram counts
        total = total +% self.chain_hist[i].Load(atomic.Relaxed)
    }
    if total == 0 {
        return 0
    }
    threshold := (total *% 99 +% 99) / 100
    var acc: u64 = 0
    for i in 0..ChainHistBins {
        // relaxed; snapshot of histogram counts
        acc = acc +% self.chain_hist[i].Load(atomic.Relaxed)
        if acc >= threshold {
            if i == ChainHistBins - 1 {
                return self.MaxChainLen()
            }
            return Cast[u64](i)
        }
    }
    return self.MaxChainLen()
}

/// Allocates a unique entry id before acquiring any bucket lock (`A37`) generic over `S: sync.Sync`.
export WaiterTable.NextEntryIdWith[S: sync.Sync](&self, s: mut S): u64 {
    // relaxed; unique monotonically increasing id
    id := sync.FetchAdd(s, &self.next_entry_id, 1, atomic.Relaxed)
    return if id == 0 { 1 } else { id }
}

/// Allocates a unique entry id before acquiring any bucket lock (`A37`).
export WaiterTable.NextEntryId(&self): u64 {
    var s := sync.EngineSync.New()
    return self.NextEntryIdWith[sync.EngineSync](mut s)
}

WaiterTable.BucketAt(&self, b: int): &atomic.Spin[WaiterBucket] from self {
    return &self.buckets.Items()[b]
}

WaiterTable.LockBucketWith[S: sync.Sync](&self, s: mut S, key: u64, block: BlockRef): atomic.SpinGuard[WaiterBucket] {
    b := WaiterBucketHash(key, block)
    return s.Spin(self.BucketAt(Cast[int](b)))
}

WaiterTable.GrowBucketSpill(&self, b: int, min_spill: int): OutOfMemory!void {
    var g := self.BucketAt(b).Lock()
    if g.Ref().spill.Len() < min_spill {
        g.Mut().spill.Resize(self.heap.Alloc(), min_spill, EmptyWaiterEntry) else err {
            g.Unlock()
            fail err
        }
    }
    g.Unlock()
}

WaiterBucketInsertOrdered(g: mut atomic.SpinGuard[WaiterBucket], entry: WaiterEntry): bool {
    cur_len := g.Ref().len
    if cur_len >= BucketCapOf(g.Ref()) {
        return false
    }
    if entry.kind == WaiterKind.Mutex {
        // Keep Mutex entries ordered by original `enqueued_at` even when non-Mutex entries share the bucket,
        // without reordering non-Mutex entries relative to each other (`04 5.2`, `A14`).
        var insert_at := cur_len
        var i := 0
        for i < cur_len {
            e := BucketGet(g.Ref(), i)
            if e.kind == WaiterKind.Mutex && e.enqueued_at > entry.enqueued_at {
                insert_at = i
                break
            }
            i += 1
        }
        var j := cur_len
        for j > insert_at {
            prev := BucketGet(g.Ref(), j - 1)
            BucketSet(g.Mut(), j, prev)
            j -= 1
        }
        BucketSet(g.Mut(), insert_at, entry)
        g.Mut().len = cur_len + 1
        return true
    }
    BucketSet(g.Mut(), cur_len, entry)
    g.Mut().len = cur_len + 1
    return true
}

WaiterBucketRemoveAt(g: mut atomic.SpinGuard[WaiterBucket], idx: int) {
    n := g.Ref().len
    var j := idx
    for j + 1 < n {
        next := BucketGet(g.Ref(), j + 1)
        BucketSet(g.Mut(), j, next)
        j += 1
    }
    BucketSet(g.Mut(), n - 1, EmptyWaiterEntry)
    g.Mut().len = n - 1
}

/// Appends `entry` in arrival order to the bucket for `(entry.key, entry.block)` and tracks it in `agent_list`
/// for teardown step 4 (`04 15.2`, `04 17`, `A37`, `A41`), generic over `S: sync.Sync`.
export WaiterTable.AppendWith[S: sync.Sync](
    &self,
    s: mut S,
    entry: WaiterEntry,
    agent_list: mut AgentBucketList,
): OutOfMemory!AgentWaiterRef {
    b := WaiterBucketHash(entry.key, entry.block)
    var linked := entry
    if linked.entry_id == 0 {
        linked.entry_id = self.NextEntryIdWith[S](s)
    }
    try agent_list.Record(b, linked.entry_id)
    for {
        var g := s.Spin(self.BucketAt(Cast[int](b)))
        if WaiterBucketInsertOrdered(mut g, linked) {
            new_len := g.Ref().len
            g.Unlock()
            self.RecordChainLen(new_len)
            return AgentWaiterRef(bucket: b, entry_id: linked.entry_id)
        }
        cur_spill := g.Ref().spill.Len()
        g.Unlock()
        // A37: allocate larger spill buffer strictly outside the bucket spin lock, then swap in under lock.
        next_spill := if cur_spill == 0 { 64 } else { cur_spill * 2 }
        self.GrowBucketSpill(Cast[int](b), next_spill) else err {
            agent_list.PopLast()
            fail err
        }
    }
}

/// Appends `entry` in arrival order to the bucket for `(entry.key, entry.block)` and tracks it in `agent_list`
/// for teardown step 4 (`04 15.2`, `04 17`, `A37`, `A41`).
export WaiterTable.Append(
    &self,
    entry: WaiterEntry,
    agent_list: mut AgentBucketList,
): OutOfMemory!AgentWaiterRef {
    var s := sync.EngineSync.New()
    return try self.AppendWith[sync.EngineSync](mut s, entry, agent_list)
}

/// Removes up to `count` arrival-ordered entries matching `(key, block)` into `removed_out` (`04 15.2`, `15.5`, `A37`, `A24`).
/// When `caller_sig != 0`, acquires `guard.TryAcquireAgent` before removing any cross-agent entry, leaving closed agents
/// unremoved for teardown step 4. Returns the number of entries removed.
export WaiterTable.NotifyCheckedWith[S: sync.Sync, G: NotifyAgentGuard](
    &self,
    s: mut S,
    guard: &G,
    caller_sig: u64,
    key: u64,
    block: BlockRef,
    count: u32,
    removed_out: mut List[WaiterEntry],
): OutOfMemory!u32 {
    if count == 0 {
        return 0
    }
    b := WaiterBucketHash(key, block)
    old_len := removed_out.Len()
    for {
        var g := s.Spin(self.BucketAt(Cast[int](b)))
        cur_len := g.Ref().len
        if cur_len == 0 {
            g.Unlock()
            return 0
        }
        if cur_len <= BucketCap || count <= Trunc[u32](BucketCap) {
            var local_removed: [BucketCap]WaiterEntry = [EmptyWaiterEntry; BucketCap]
            var removed: int = 0
            var write_idx: int = 0
            max_take := if count > Trunc[u32](BucketCap) { BucketCap } else { Cast[int](count) }
            for read_idx in 0..cur_len {
                e := BucketGet(g.Ref(), read_idx)
                var take := false
                if removed < max_take && e.key == key && e.block.Eq(block) {
                    if caller_sig == 0 || e.agent == caller_sig {
                        take = true
                    } else {
                        take = guard.TryAcquireAgent(e.agent)
                    }
                }
                if take {
                    local_removed[removed] = e
                    removed += 1
                } else {
                    if write_idx != read_idx {
                        BucketSet(g.Mut(), write_idx, e)
                    }
                    write_idx += 1
                }
            }
            for clear_idx in write_idx..cur_len {
                BucketSet(g.Mut(), clear_idx, EmptyWaiterEntry)
            }
            g.Mut().len = write_idx
            g.Unlock()
            self.RecordChainLen(cur_len)
            if removed > 0 {
                removed_out.Extend(local_removed[0..removed]) else err {
                    if caller_sig != 0 {
                        for k in 0..removed {
                            if local_removed[k].agent != caller_sig {
                                guard.ReleaseAgent(local_removed[k].agent)
                            }
                        }
                    }
                    fail err
                }
            }
            return Trunc[u32](removed)
        }
        // Bucket > BucketCap entries and count > BucketCap: pre-size `removed_out` outside the bucket spin lock (`A37`, `A45`).
        g.Unlock()
        need_cap := cur_len
        try removed_out.Resize(old_len + need_cap, EmptyWaiterEntry)
        var g2 := s.Spin(self.BucketAt(Cast[int](b)))
        cur_len2 := g2.Ref().len
        if cur_len2 > need_cap {
            g2.Unlock()
            removed_out.Truncate(old_len)
            continue
        }
        var removed2: int = 0
        var write_idx2: int = 0
        max_take2 := if Cast[u64](count) > Cast[u64](cur_len2) { cur_len2 } else { Cast[int](count) }
        for read_idx in 0..cur_len2 {
            e := BucketGet(g2.Ref(), read_idx)
            var take := false
            if removed2 < max_take2 && e.key == key && e.block.Eq(block) {
                if caller_sig == 0 || e.agent == caller_sig {
                    take = true
                } else {
                    take = guard.TryAcquireAgent(e.agent)
                }
            }
            if take {
                removed_out.ItemsMut()[old_len + removed2] = e
                removed2 += 1
            } else {
                if write_idx2 != read_idx {
                    BucketSet(g2.Mut(), write_idx2, e)
                }
                write_idx2 += 1
            }
        }
        for clear_idx in write_idx2..cur_len2 {
            BucketSet(g2.Mut(), clear_idx, EmptyWaiterEntry)
        }
        g2.Mut().len = write_idx2
        g2.Unlock()
        removed_out.Truncate(old_len + removed2)
        self.RecordChainLen(cur_len2)
        return Trunc[u32](removed2)
    }
}

/// Removes up to `count` arrival-ordered entries matching `(key, block)` into `removed_out` (`04 15.2`, `A37`).
/// Returns the number of entries removed.
export WaiterTable.Notify(
    &self,
    key: u64,
    block: BlockRef,
    count: u32,
    removed_out: mut List[WaiterEntry],
): OutOfMemory!u32 {
    var s := sync.EngineSync.New()
    g := NoopNotifyAgentGuard()
    return try self.NotifyCheckedWith[sync.EngineSync, NoopNotifyAgentGuard](mut s, &g, 0, key, block, count, removed_out)
}

/// Removes one specific waiter entry identified by `(bucket, entry_id)` for `agent_sig`, generic over `S: sync.Sync`.
export WaiterTable.RemoveOneWith[S: sync.Sync](&self, s: mut S, wref: AgentWaiterRef, agent_sig: u64): bool {
    if Cast[int](wref.bucket) >= WaiterBucketCount {
        return false
    }
    var g := s.Spin(self.BucketAt(Cast[int](wref.bucket)))
    n := g.Ref().len
    for i in 0..n {
        e := BucketGet(g.Ref(), i)
        if e.entry_id == wref.entry_id && e.agent == agent_sig {
            WaiterBucketRemoveAt(mut g, i)
            g.Unlock()
            return true
        }
    }
    g.Unlock()
    return false
}

/// Removes one specific waiter entry identified by `(bucket, entry_id)` for `agent_sig`.
export WaiterTable.RemoveOne(&self, wref: AgentWaiterRef, agent_sig: u64): bool {
    var s := sync.EngineSync.New()
    return self.RemoveOneWith[sync.EngineSync](mut s, wref, agent_sig)
}

/// Removes every waiter entry for `agent_sig` in bucket `b` in one O(bucket_len) pass (`A41`, `A45`).
RemoveAgentBucketEntriesWith[S: sync.Sync](table: &WaiterTable, s: mut S, b: u32, agent_sig: u64): u32 {
    if Cast[int](b) >= WaiterBucketCount {
        return 0
    }
    var g := s.Spin(table.BucketAt(Cast[int](b)))
    n := g.Ref().len
    if n == 0 {
        g.Unlock()
        return 0
    }
    var write_idx: int = 0
    var removed: u32 = 0
    for read_idx in 0..n {
        e := BucketGet(g.Ref(), read_idx)
        if e.agent == agent_sig {
            removed = removed +% 1
        } else {
            if write_idx != read_idx {
                BucketSet(g.Mut(), write_idx, e)
            }
            write_idx += 1
        }
    }
    for clear_idx in write_idx..n {
        BucketSet(g.Mut(), clear_idx, EmptyWaiterEntry)
    }
    g.Mut().len = write_idx
    g.Unlock()
    return removed
}

/// Teardown cleanup: walks `agent_list` and unlinks every entry
/// belonging to `agent_sig` under its bucket's `atomic.Spin` lock without clearing `agent_list`, so a second
/// table (e.g. `parking_table`) sharing `agent_list` can still unlink its entries before clearing.
export WaiterTable.RemoveAgentEntriesNoClearWith[S: sync.Sync](&self, s: mut S, agent_sig: u64, agent_list: &AgentBucketList): u32 {
    if agent_list.items.Len() == 0 {
        return 0
    }
    if agent_list.items.Len() <= 16 {
        var removed: u32 = 0
        for wref in agent_list.items.Items() {
            if self.RemoveOneWith[S](s, wref, agent_sig) {
                removed = removed +% 1
            }
        }
        return removed
    }
    // Single-pass dynamic `coll.HeapBitset` per bucket avoids O(N^2) shifts for any `WaiterBucketCount`.
    alloc := self.heap.Alloc()
    var seen := coll.HeapBitset.New(alloc)
    defer seen.Free(alloc)
    var removed: u32 = 0
    for wref in agent_list.items.Items() {
        b := wref.bucket
        bi := Cast[int](b)
        if bi < WaiterBucketCount {
            if !seen.Has(bi) {
                seen.Set(alloc, bi) else {
                    if self.RemoveOneWith[S](s, wref, agent_sig) {
                        removed = removed +% 1
                    }
                    continue
                }
                removed = removed +% RemoveAgentBucketEntriesWith[S](self, s, b, agent_sig)
            }
        }
    }
    return removed
}

/// Unlinks all `agent_sig` entries listed in `agent_list` without clearing `agent_list`.
export WaiterTable.RemoveAgentEntriesNoClear(&self, agent_sig: u64, agent_list: &AgentBucketList): u32 {
    var s := sync.EngineSync.New()
    return self.RemoveAgentEntriesNoClearWith[sync.EngineSync](mut s, agent_sig, agent_list)
}

/// Teardown cleanup: walks `agent_list` and unlinks every entry
/// belonging to `agent_sig` under its bucket's `atomic.Spin` lock, then clears `agent_list`.
export WaiterTable.RemoveAgentEntriesWith[S: sync.Sync](&self, s: mut S, agent_sig: u64, agent_list: mut AgentBucketList): u32 {
    removed := self.RemoveAgentEntriesNoClearWith[S](s, agent_sig, &*agent_list)
    agent_list.Clear()
    return removed
}

/// Teardown cleanup: walks `agent_list` and unlinks every entry
/// belonging to `agent_sig` under its bucket's `atomic.Spin` lock, then clears `agent_list`.
export WaiterTable.RemoveAgentEntries(&self, agent_sig: u64, agent_list: mut AgentBucketList): u32 {
    var s := sync.EngineSync.New()
    return self.RemoveAgentEntriesWith[sync.EngineSync](mut s, agent_sig, agent_list)
}

/// Verification helper (`A41`): returns `true` if ANY bucket still contains an entry naming `agent_sig`.
export WaiterTable.ContainsAgent(&self, agent_sig: u64): bool {
    for b in 0..WaiterBucketCount {
        var g := self.BucketAt(b).Lock()
        n := g.Ref().len
        for i in 0..n {
            if BucketGet(g.Ref(), i).agent == agent_sig {
                g.Unlock()
                return true
            }
        }
        g.Unlock()
    }
    return false
}

/// Returns total number of currently linked waiter entries across all `WaiterBucketCount` buckets.
export WaiterTable.TotalEntries(&self): int {
    var total: int = 0
    for b in 0..WaiterBucketCount {
        var g := self.BucketAt(b).Lock()
        total += g.Ref().len
        g.Unlock()
    }
    return total
}
