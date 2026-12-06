// Why: arbitrary StubTable appends, replacements, and corrupted indices must never violate table kind, chain wholeness, or record accounting invariants.
// What: FuzzStep, FuzzAppend, FuzzCheck, FuzzIcIndex, and the `icindex` fuzz test.
// How: drives 4 small StubTable sites with 8-byte fuzz steps and runs a full chain-plus-retired-list census after every step.

import std.atomic
import std.testing

const FuzzSites: int = 4
const FuzzRecords: u32 = 16
const FuzzOpBytes: u32 = 64

/// One fuzz step of 8 input bytes: byte 0 picks the action, byte 1 the site, the rest its arguments.
FuzzStep(t: &StubTable, heads: &[FuzzSites]atomic.Atomic[u32], step: []u8) {
    head := &heads[int(step[1]) % FuzzSites]
    action := step[0] % 4
    if action == 0 {
        FuzzAppend(t, head, step)
    } else if action == 1 {
        _ = t.Replace(head, LoadHead(head), MegamorphicStub)
    } else if action == 2 {
        // A corrupted index from a site: any 32 bits.
        index := u32(step[2]) | (u32(step[3]) << 8) | (u32(step[4]) << 16) | (u32(step[5]) << 24)
        // INVARIANT IC: a masked index names a whole record of the site's kind
        Assert(t.Record(index).kind == t.kind)
        // INVARIANT IC: an index and its masked value name the same record
        Assert(t.RecordAddr(index) == t.RecordAddr(index & (FuzzRecords - 1)))
        // INVARIANT IC: an index and its masked value read the same params
        Assert(t.Record(index).Param(step[6]) == t.Record(index & (FuzzRecords - 1)).Param(step[6]))
        _ = t.OpByte(index)
    } else {
        _ = t.Replace(head, LoadHead(head), GenericStub)
    }
}

/// Appends a stub whose op count, param count and chain limit come from the input, some past StubTable limits.
FuzzAppend(t: &StubTable, head: &atomic.Atomic[u32], step: []u8) {
    case_id := u16(step[2]) | (u16(step[3]) << 8)
    op_count := step[4] % 40
    n_params := int(step[5] % 7)
    max_len := u32(step[6] % 6)
    ps: [7]u64 = [1, 2, 3, 4, 5, 6, 7]
    before := LoadHead(head)
    got := TryAppend(t, head, case_id, op_count, step[2..], ps[0..n_params], max_len)
    bad := int(op_count) > MaxStubOps || n_params > MaxStubParams || case_id >= CaseMegamorphic
    if bad {
        // INVARIANT IC: a stub past the limits or with a reserved case id is refused and changes nothing
        Assert(got == GotBadStub && LoadHead(head) == before)
    } else if got >= i64(FirstStub) {
        r := t.Record(Trunc[u32](got))
        // INVARIANT IC: a chain only grows at its head by a whole, linked record
        Assert(r.next == before && r.case_id == case_id && r.op_count == op_count && int(r.param_count) == n_params)
        // INVARIANT IC: a chain only grows at its head by a whole, linked record
        Assert(u32(r.chain_len) <= max_len)
    } else {
        // INVARIANT IC: a chain only grows at its head by a whole, linked record
        Assert(got != GotBadStub && LoadHead(head) == before)
    }
}

/// Walks every site's chain: whole records of the table's kind, lengths that match `chain_len`, and the census of
/// records (on a live chain, or retired, never both, none lost).
FuzzCheck(t: &StubTable, heads: &[FuzzSites]atomic.Atomic[u32]) {
    var live: [FuzzRecords]bool = [false; FuzzRecords]
    var live_count: u32 = 0
    for i in 0..FuzzSites {
        var cur := LoadHead(&heads[i])
        var len: u8 = 0
        for IsStubIndex(cur) {
            // INVARIANT IC: every record handed out is on one live chain or retired, none lost
            Assert(cur < FuzzRecords && !live[int(cur)] && !IsRetired(t, cur))
            live[int(cur)] = true
            live_count += 1
            r := t.Record(cur)
            // INVARIANT IC: a masked index names a whole record of the site's kind
            Assert(r.kind == t.kind && r.case_id < CaseMegamorphic && r.chain_len >= 1)
            // INVARIANT IC: a chain only grows at its head by a whole, linked record
            Assert(len == 0 || r.chain_len + 1 == len)
            len = r.chain_len
            cur = r.next
        }
        // INVARIANT IC: a chain only grows at its head by a whole, linked record
        Assert(cur == GenericStub || cur == MegamorphicStub)
    }
    // relaxed; pairs with nothing: one task made every record this census counts
    handed := t.next_record.Load(atomic.Relaxed) - FirstStub
    // INVARIANT IC: every record handed out is on one live chain or retired, none lost
    Assert(live_count + t.RetiredCount() == handed && RetiredLen(t) == t.RetiredCount())
}

FuzzIcIndex(data: []u8) {
    if data.Len() == 0 {
        return
    }
    kind := data[0] % Trunc[u8](StubKindCount)
    var t := StubTable.New(kind, FuzzRecords, FuzzOpBytes) else {
        // INVARIANT IC: a table of a kind below 8 and power-of-two sizes is always made
        Assert(false)
        return
    }
    heads: [FuzzSites]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(GenericStub),
        atomic.Atomic[u32].New(GenericStub),
        atomic.Atomic[u32].New(GenericStub),
        atomic.Atomic[u32].New(GenericStub),
    ]
    var off := 1
    for off + 8 <= data.Len() {
        FuzzStep(&t, &heads, data[off..off + 8])
        FuzzCheck(&t, &heads)
        off += 8
    }
    retired := t.RetiredCount()
    // INVARIANT IC: every record handed out is on one live chain or retired, none lost
    Assert(t.Release() == retired)
}

test "icindex" {
    testing.Fuzz(FuzzIcIndex)
}
