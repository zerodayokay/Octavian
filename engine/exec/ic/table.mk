// Why: multi-agent IC sites need lock-free, fixed-capacity per-kind stub tables where readers never observe torn or freed records.
// What: StubTable, AppendError (ChainFull, Megamorphic, BadStub), LoadHead, and StubTable methods (New, Record, RecordAddr, OpByte, Append, Replace, RetiredCount, Release).
// How: tables are committed whole at power-of-two capacity at creation, allocate records and op bytes via atomic bump CAS, publish chains with release/acquire CAS on site heads, and retire replaced records until cluster teardown.

import oct_platform.vm
import std.atomic

/// The chain already holds the limit's number of stubs: the attach function switches the site to megamorphic.
export error ChainFull
/// The site is megamorphic: it probes the shape's tables and never chains again.
export error Megamorphic
/// A stub past limits (32 ops, `MaxStubParams` params) or with a reserved case id; build-time generation checks
/// reject invalid cases so shipped cases never reach this.
export error BadStub

/// What an append can fail with.
export type AppendError = OutOfMemory | ChainFull | Megamorphic | BadStub

/// The no-link value of the retired list.
const NoRetired: u32 = 0xFFFF_FFFF

/// One kind's stub records and op pool, shared by every agent of the cluster through `&`.
export linear struct StubTable {
    kind: u8
    records: vm.TrustedTable[StubRecord]
    ops: vm.TrustedTable[u8]
    /// Links of the retired list, by record index; walked only by `Release` and retired-list drains.
    retired_links: vm.TrustedTable[u32]
    next_record: atomic.Atomic[u32]
    next_op: atomic.Atomic[u32]
    retired_head: atomic.Atomic[u32]
    retired_tally: atomic.Atomic[u32]
}

/// Makes `kind`'s table of `record_cap` records and `op_cap` op bytes, each a power of two, `record_cap` at least 4,
/// committed whole: every slot is the generic record until a stub is written, and slot 1 is the megamorphic record.
export StubTable.New(kind: u8, record_cap: u32, op_cap: u32): vm.Error!StubTable {
    if kind >= Trunc[u8](StubKindCount) || record_cap < 4 {
        fail vm.RangeError
    }
    var records := try vm.TrustedTable[StubRecord].New(record_cap, record_cap, ReservedRecord(kind, CaseGeneric))
    var ops := vm.TrustedTable[u8].New(op_cap, op_cap, 0) else err {
        records.Release()
        fail err
    }
    links := vm.TrustedTable[u32].New(record_cap, record_cap, NoRetired) else err {
        records.Release()
        ops.Release()
        fail err
    }
    _ = records.Set(MegamorphicStub, ReservedRecord(kind, CaseMegamorphic))
    return StubTable(
        kind: kind,
        records: records,
        ops: ops,
        retired_links: links,
        next_record: atomic.Atomic[u32].New(FirstStub),
        next_op: atomic.Atomic[u32].New(0),
        retired_head: atomic.Atomic[u32].New(NoRetired),
        retired_tally: atomic.Atomic[u32].New(0),
    )
}

/// The record `index` names, masked to the table's power-of-two size: whatever `index` is, a record of this
/// table's kind.
export StubTable.Record(&self, index: u32): StubRecord {
    return self.records.Get(index)
}

/// The address of the record `index` masks to: what a template holds in `r10`.
export StubTable.RecordAddr(&self, index: u32): u64 {
    return self.records.EntryAddr(index)
}

/// The op-pool byte at `offset`, masked to the pool's size.
export StubTable.OpByte(&self, offset: u32): u8 {
    return self.ops.Get(offset)
}

/// The head of the chain in `head`, a site's IC entry, read with acquire order.
export LoadHead(head: &atomic.Atomic[u32]): u32 {
    // acquire; pairs with the release in StubTable.Publish and StubTable.Replace
    return head.Load(atomic.Acquire)
}

/// Makes a stub of `case_id` from its op list `op_list` and params and appends it to the chain in `head` by compare-and-swap,
/// unless the chain holds `max_len` stubs (ChainFull) or the site is megamorphic. Returns the stub's index.
/// A stub that lost its race to a full or megamorphic chain was never published and goes on the retired list.
export StubTable.Append(
    &self,
    head: &atomic.Atomic[u32],
    case_id: u16,
    op_count: u8,
    op_list: []u8,
    params: []u64,
    max_len: u32,
): AppendError!u32 {
    if int(op_count) > MaxStubOps || params.Len() > MaxStubParams || case_id >= CaseMegamorphic {
        fail BadStub
    }
    cur := LoadHead(head)
    len := try self.ChainLen(cur, max_len)
    index := try self.AllocRecord()
    ops_at := self.WriteOps(op_list) else {
        self.Retire(index)
        fail OutOfMemory
    }
    var rec := ReservedRecord(self.kind, case_id)
    rec.ops = ops_at
    rec.op_count = op_count
    rec.param_count = Trunc[u8](params.Len())
    for i in 0..params.Len() {
        rec.params[i] = params[i]
    }
    return try self.Publish(head, index, rec, cur, len, max_len)
}

/// The length of the chain with head `cur`, or a failure when it can take no stub: the site is megamorphic, or the
/// chain holds `max_len` stubs.
StubTable.ChainLen(&self, cur: u32, max_len: u32): AppendError!u8 {
    if cur == MegamorphicStub {
        fail Megamorphic
    }
    len := if IsStubIndex(cur) { self.records.Get(cur).chain_len } else { 0 }
    if u32(len) >= max_len {
        fail ChainFull
    }
    return len
}

/// Writes `made` at `index` linked to the head `first` of `first_len` stubs and publishes it by a release compare-and-swap of the head,
/// relinking and retrying while other agents append first.
StubTable.Publish(&self, head: &atomic.Atomic[u32], index: u32, made: StubRecord, first: u32, first_len: u8, max_len: u32): AppendError!u32 {
    var rec := made
    var cur := first
    var len := first_len
    for {
        rec.next = cur
        rec.chain_len = SaturatingInc(len)
        // The record is not yet reachable from any head, so this write races no reader that follows a chain.
        _ = self.records.Set(index, rec)
        // release; pairs with the acquire in LoadHead, so a reader that sees the index sees the record. acquire on
        // failure; pairs with the release of the agent that appended first, whose record ChainLen reads
        res := head.CompareExchange(cur, index, atomic.Release, atomic.Acquire)
        if res.ok {
            return index
        }
        cur = res.value
        len = self.ChainLen(cur, max_len) else err {
            self.Retire(index)
            fail err
        }
    }
}

/// Replaces the chain in `head` by `new_head` if `head` still holds `expected`, and retires every record of the
/// replaced chain (a chain is replaced, never edited in place). `new_head` is `MegamorphicStub`, `GenericStub`
/// or a chain of records made for it, sharing none of the replaced chain's. False when another agent changed the head.
export StubTable.Replace(&self, head: &atomic.Atomic[u32], expected: u32, new_head: u32): bool {
    // release; pairs with the acquire in LoadHead, so a reader that sees new_head sees its records. acquire on
    // failure; pairs with the release of the agent that changed the head first
    res := head.CompareExchange(expected, new_head, atomic.Release, atomic.Acquire)
    if !res.ok {
        return false
    }
    self.RetireChain(expected)
    return true
}

/// Puts every record of the chain from `first` on the retired list. A chain's records were each linked to an
/// earlier-made one, so the walk ends; the bound only keeps a corrupted link from looping.
StubTable.RetireChain(&self, first: u32) {
    var cur := first
    var hops: u32 = 0
    cap := self.records.CommittedLen()
    for IsStubIndex(cur) && hops < cap {
        next := self.records.Get(cur).next
        self.Retire(cur)
        cur = next
        hops += 1
    }
}

/// Pushes record `index` on the retired list. It stays readable, and is never handed out again, until the cluster
/// ends or an epoch drain reclaims it once every agent passes a safepoint.
StubTable.Retire(&self, index: u32) {
    // relaxed; the compare-and-swap below orders the reads of the list's head
    var top := self.retired_head.Load(atomic.Relaxed)
    for {
        _ = self.retired_links.Set(index, top)
        // release; pairs with the acquire of the list's head in retired-list walks.
        // relaxed on failure; pairs with nothing, the loop only retries with the head it read
        res := self.retired_head.CompareExchange(top, index, atomic.Release, atomic.Relaxed)
        if res.ok {
            break
        }
        top = res.value
    }
    // relaxed; pairs with the acquire in StubTable.RetiredCount, a count with no data behind it
    _ = self.retired_tally.FetchAdd(1, atomic.Relaxed)
}

/// The number of retired records, freed at the cluster's end.
export StubTable.RetiredCount(&self): u32 {
    // acquire; pairs with the relaxed FetchAdd in StubTable.Retire (a count, read after the appenders end)
    return self.retired_tally.Load(atomic.Acquire)
}

/// Takes the next unused record index, or fails when the table is full (the attach function then leaves the site
/// generic). Indexes are never reused before the cluster ends.
StubTable.AllocRecord(&self): OutOfMemory!u32 {
    cap := self.records.CommittedLen()
    // relaxed; the index is all a taker reads, and its record is published by the head's release
    var cur := self.next_record.Load(atomic.Relaxed)
    for {
        if cur >= cap {
            fail OutOfMemory
        }
        // relaxed; pairs with the other takers' compare-and-swap, which only hands out distinct indexes
        res := self.next_record.CompareExchange(cur, cur + 1, atomic.Relaxed, atomic.Relaxed)
        if res.ok {
            return cur
        }
        cur = res.value
    }
}

/// Copies `op_list` into the op pool and returns its offset, or none when the pool is full.
StubTable.WriteOps(&self, op_list: []u8): ?u32 {
    cap := self.ops.CommittedLen()
    len := Trunc[u32](op_list.Len())
    if op_list.Len() > int(cap) {
        return none
    }
    // relaxed; as in AllocRecord: the bytes are published by the head's release
    var cur := self.next_op.Load(atomic.Relaxed)
    for {
        if cur > cap - len {
            return none
        }
        // relaxed; pairs with the other takers' compare-and-swap, which only hands out disjoint ranges
        res := self.next_op.CompareExchange(cur, cur + len, atomic.Relaxed, atomic.Relaxed)
        if res.ok {
            break
        }
        cur = res.value
    }
    for i in 0..op_list.Len() {
        _ = self.ops.Set(cur + Trunc[u32](i), op_list[i])
    }
    return some(cur)
}

/// Frees the table at the cluster's end, its retired records with it, and returns how many were retired.
export StubTable.Release(self): u32 {
    // acquire; pairs with the relaxed FetchAdd in StubTable.Retire, after every appender has ended
    retired := self.retired_tally.Load(atomic.Acquire)
    StubTable(kind, records, ops, retired_links, next_record, next_op, retired_head, retired_tally) := self
    _ = kind
    _ = next_record
    _ = next_op
    _ = retired_head
    _ = retired_tally
    records.Release()
    ops.Release()
    retired_links.Release()
    return retired
}

/// `n + 1`, saturating at 255.
SaturatingInc(n: u8): u8 {
    if n == 0xFF {
        return n
    }
    return n + 1
}
