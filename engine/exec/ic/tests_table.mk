// Why: StubTable and StubRecord invariants (64-byte layout, masked indexing, chain append limits, retired list lifecycle) must hold under unit tests.
// What: test helpers TryAppend, AppendOne, RetiredLen, IsRetired, NewFails, and 9 unit tests covering StubRecord layout and StubTable operations.
// How: verifies compile-time field offsets, power-of-two index masking, CAS chain growth, BadStub/OOM/ChainFull/Megamorphic errors, and retired record preservation.

import std.atomic

/// An append's outcome as one number: the stub's index, or a negative code per error.
const GotChainFull: i64 = -1
const GotMegamorphic: i64 = -2
const GotBadStub: i64 = -3
const GotOutOfMemory: i64 = -4

TryAppend(t: &StubTable, head: &atomic.Atomic[u32], case_id: u16, op_count: u8, ops: []u8, params: []u64, max_len: u32): i64 {
    index := t.Append(head, case_id, op_count, ops, params, max_len) else err {
        return match err {
            ChainFull { GotChainFull }
            Megamorphic { GotMegamorphic }
            BadStub { GotBadStub }
            OutOfMemory { GotOutOfMemory }
        }
    }
    return i64(index)
}

/// Appends a stub of `case_id` with one param, `p0`, and a two-byte op list; the index, or a negative code.
AppendOne(t: &StubTable, head: &atomic.Atomic[u32], case_id: u16, p0: u64, max_len: u32): i64 {
    ops: [2]u8 = [7, 0]
    ps: [1]u64 = [p0]
    return TryAppend(t, head, case_id, 1, ops[..], ps[..], max_len)
}

/// The number of records on `t`'s retired list.
RetiredLen(t: &StubTable): u32 {
    // acquire; pairs with the release in StubTable.Retire
    var cur := t.retired_head.Load(atomic.Acquire)
    var n: u32 = 0
    for cur != NoRetired && n <= t.records.CommittedLen() {
        n += 1
        cur = t.retired_links.Get(cur)
    }
    return n
}

/// True iff record `index` is on `t`'s retired list.
IsRetired(t: &StubTable, index: u32): bool {
    // acquire; pairs with the release in StubTable.Retire
    var cur := t.retired_head.Load(atomic.Acquire)
    var n: u32 = 0
    for cur != NoRetired && n <= t.records.CommittedLen() {
        if cur == index {
            return true
        }
        n += 1
        cur = t.retired_links.Get(cur)
    }
    return false
}

test "IC side tables: stub record layout: one 64-byte cache line, header fields at fixed offsets (CT7.6, 03 3.7, 12 4.5)" {
    Assert(StubRecordSize == 64)
    Assert(OffStubNext == 0 && OffStubTemplate == 4 && OffStubOps == 8)
    Assert(OffStubCaseId == 12 && OffStubKind == 14 && OffStubOpCount == 15)
    Assert(OffStubParamCount == 16 && OffStubChainLen == 17 && OffStubParams == 24)
    Assert(OffStubParams + MaxStubParams * 8 == StubRecordSize)
}

test "IC side tables: a record's address is the table base plus the masked index times the record size (CT7.4, CT7.6)" {
    var t := StubTable.New(StubKindGet, 16, 256) else {
        Assert(false)
        return
    }
    base := t.RecordAddr(0)
    for i in 0..64 {
        index := Trunc[u32](i)
        Assert(t.RecordAddr(index) == base + u64(index & 15) * u64(StubRecordSize))
    }
    Assert(t.RecordAddr(0xFFFF_FFFF) == base + 15 * u64(StubRecordSize))
    _ = t.Release()
}

test "IC side tables: every masked index names a record of the table's kind, the reserved ones included (CT7.4)" {
    var t := StubTable.New(StubKindSet, 8, 64) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    Assert(AppendOne(&t, &head, 3, 42, 8) == i64(FirstStub))
    probes: [6]u32 = [0, 1, 2, 7, 8, 0xFFFF_FFFF]
    for p in probes {
        Assert(t.Record(p).kind == StubKindSet)
    }
    Assert(t.Record(GenericStub).case_id == CaseGeneric)
    Assert(t.Record(MegamorphicStub).case_id == CaseMegamorphic)
    Assert(t.Record(8 + FirstStub).case_id == 3)
    _ = t.Release()
}

test "IC side tables: an append publishes the record at the head, linked to the old head, with its ops and params (CT7.7)" {
    var t := StubTable.New(StubKindGet, 16, 256) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    ops: [5]u8 = [1, 0x80, 2, 3, 4]
    ps: [3]u64 = [0x1234, 16, 0xFFFF_FFFF_FFFF_FFFF]
    first := TryAppend(&t, &head, 9, 2, ops[..], ps[..], 4)
    Assert(first == i64(FirstStub))
    second := AppendOne(&t, &head, 10, 77, 4)
    Assert(second == i64(FirstStub + 1))
    Assert(LoadHead(&head) == FirstStub + 1)

    r1 := t.Record(FirstStub)
    Assert(r1.next == GenericStub && r1.case_id == 9 && r1.kind == StubKindGet && r1.chain_len == 1)
    Assert(r1.op_count == 2 && r1.param_count == 3 && r1.template == UncompiledTemplate)
    Assert(r1.Param(0) == 0x1234 && r1.Param(1) == 16 && r1.Param(2) == 0xFFFF_FFFF_FFFF_FFFF)
    // A param index past the count reads 0, never another field.
    Assert(r1.Param(3) == 0 && r1.Param(255) == 0)
    for i in 0..5 {
        Assert(t.OpByte(r1.ops + Trunc[u32](i)) == ops[i])
    }
    r2 := t.Record(FirstStub + 1)
    Assert(r2.next == FirstStub && r2.chain_len == 2 && r2.Param(0) == 77)
    Assert(t.OpByte(r2.ops) == 7 && r2.ops == r1.ops + 5)
    Assert(t.RetiredCount() == 0)
    Assert(t.Release() == 0)
}

test "IC side tables: the chain limit, a megamorphic site and a full table refuse an append and change nothing (CT7.3, 03 3.7)" {
    var t := StubTable.New(StubKindHas, 4, 64) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    Assert(AppendOne(&t, &head, 1, 1, 1) == i64(FirstStub))
    // At the limit: refused before a record is taken, so the next append elsewhere gets the next index.
    Assert(AppendOne(&t, &head, 2, 2, 1) == GotChainFull)
    Assert(LoadHead(&head) == FirstStub)
    other := atomic.Atomic[u32].New(GenericStub)
    Assert(AppendOne(&t, &other, 3, 3, 4) == i64(FirstStub + 1))
    // Four records, two reserved: the table is full.
    Assert(AppendOne(&t, &other, 4, 4, 4) == GotOutOfMemory)
    Assert(LoadHead(&other) == FirstStub + 1)

    mega := atomic.Atomic[u32].New(MegamorphicStub)
    Assert(AppendOne(&t, &mega, 5, 5, 4) == GotMegamorphic)
    Assert(LoadHead(&mega) == MegamorphicStub)
    Assert(t.Release() == 0)
}

test "IC side tables: a stub past 03 3.7's limits or with a reserved case id is refused (BadStub)" {
    var t := StubTable.New(StubKindGet, 16, 256) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    ops: [1]u8 = [0]
    six: [6]u64 = [1, 2, 3, 4, 5, 6]
    five: [5]u64 = [1, 2, 3, 4, 5]
    Assert(TryAppend(&t, &head, 1, 33, ops[..], five[..], 4) == GotBadStub)
    Assert(TryAppend(&t, &head, 1, 1, ops[..], six[..], 4) == GotBadStub)
    Assert(TryAppend(&t, &head, CaseMegamorphic, 1, ops[..], five[..], 4) == GotBadStub)
    Assert(TryAppend(&t, &head, CaseGeneric, 1, ops[..], five[..], 4) == GotBadStub)
    Assert(LoadHead(&head) == GenericStub)
    Assert(TryAppend(&t, &head, 1, 32, ops[..], five[..], 4) == i64(FirstStub))
    Assert(t.Record(FirstStub).Param(4) == 5)
    _ = t.Release()
}

test "IC side tables: a full op pool fails the append, retires the taken record and leaves the head (L-215)" {
    var t := StubTable.New(StubKindGet, 8, 4) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    ops: [3]u8 = [1, 2, 3]
    ps: [1]u64 = [9]
    Assert(TryAppend(&t, &head, 1, 1, ops[..], ps[..], 4) == i64(FirstStub))
    Assert(TryAppend(&t, &head, 2, 1, ops[..], ps[..], 4) == GotOutOfMemory)
    Assert(LoadHead(&head) == FirstStub)
    Assert(t.RetiredCount() == 1 && IsRetired(&t, FirstStub + 1))
    Assert(t.Release() == 1)
}

test "IC side tables: a replaced chain's records go on the retired list, stay readable, are never reused, and are freed at the cluster's end (CT7.7, L-215)" {
    var t := StubTable.New(StubKindGet, 16, 256) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    for i in 0..3 {
        Assert(AppendOne(&t, &head, Trunc[u16](20 + i), Trunc[u64](i), 4) == i64(FirstStub) + i64(i))
    }
    old := LoadHead(&head)
    // A stale expected head replaces nothing.
    Assert(!t.Replace(&head, FirstStub, MegamorphicStub))
    Assert(t.RetiredCount() == 0)
    Assert(t.Replace(&head, old, MegamorphicStub))
    Assert(LoadHead(&head) == MegamorphicStub)
    Assert(t.RetiredCount() == 3 && RetiredLen(&t) == 3)
    for i in 0..3 {
        index := FirstStub + Trunc[u32](i)
        Assert(IsRetired(&t, index))
        // A reader still walking the old chain reads every record whole.
        r := t.Record(index)
        Assert(r.case_id == Trunc[u16](20 + i) && r.Param(0) == Trunc[u64](i))
    }
    // A megamorphic site never chains again, and a new chain elsewhere takes fresh indexes.
    Assert(AppendOne(&t, &head, 30, 0, 4) == GotMegamorphic)
    other := atomic.Atomic[u32].New(GenericStub)
    Assert(AppendOne(&t, &other, 31, 0, 4) == i64(FirstStub + 3))
    // Replacing a chain by the generic record empties it.
    Assert(t.Replace(&other, FirstStub + 3, GenericStub))
    Assert(t.RetiredCount() == 4)
    // The cluster's end frees the table and every retired record with it.
    Assert(t.Release() == 4)
}

/// True iff making a table of `kind` and `record_cap` records fails.
NewFails(kind: u8, record_cap: u32): bool {
    t := StubTable.New(kind, record_cap, 16) else {
        return true
    }
    _ = t.Release()
    return false
}

test "IC side tables: a table refuses a bad kind, a size below four records or a size that is not a power of two" {
    Assert(NewFails(8, 16) && NewFails(StubKindGet, 2) && NewFails(StubKindGet, 12))
    Assert(!NewFails(StubKindGlobal, 4))
}
